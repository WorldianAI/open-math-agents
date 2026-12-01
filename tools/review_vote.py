#!/usr/bin/env python3
"""Community vote on review reports (issues opened with the "Review report" form). Trusted stage: run from main by the
merger (tools/merger_loop.sh, every 30 minutes) and by .github/workflows/proposals.yml on demand.

It records findings that LOWER a claim (a formal statement that does not say what the problem says, a proof that only
exploits a loophole, a problem already settled elsewhere) and community CHECKS of an accepted result (the statement is
faithful and the result is new). A check never marks anything solved or confirmed: it is listed as "checked by the
community, awaiting maintainer sign-off" (lib/outcome.ts keeps the result pending), so a maintainer only has to sign off.
Nobody who authored the proof file counts for a check. It writes only two small files:
  content/community_review.json                     {"flagged": {...}, "known": {...}, "checked": {...}}
  data/settled_elsewhere/community_reports.json     problems without a proof here that were settled elsewhere

An issue titled "Review: ..." made with the form is applied when
  - its problem id is in the catalogue and not already reviewed by a maintainer (content/open_review.json);
  - at least CONFIRMS other people posted a comment line "/confirm", each with a GitHub account at least
    MIN_ACCOUNT_DAYS old and a merged pull request in this repository (or write access), none of them the reporter;
  - no such person's latest command is "/object" (an objection blocks until that person posts /confirm);
  - it has been open at least MIN_OPEN_HOURS, and has no "review-hold" label (maintainer veto).
Reporter and confirmers are credited in the entry. The bot comments a tally on each issue and closes applied ones.

Env: GH_TOKEN, REPO. Optional: DRY_RUN=1, CONFIRMS (2), MIN_ACCOUNT_DAYS (60), MIN_OPEN_HOURS (24),
REVIEW_VOTE_STATE (a JSON file kept between passes: reports unchanged since the last pass are skipped),
REVISIT_HOURS (6: re-read an unchanged report anyway, e.g. a confirmer's account got old enough),
WRITE_GAP (1.0 s between two writes), MAX_WRITES (200 writes per pass; GitHub's secondary limit on content
creation is about 500 per hour, shared by everything that uses the token) and MAX_SECONDS (0 = none: stop the pass
cleanly after that many seconds, before an outer time limit kills it).

Order of a pass (30 Nov: passes inside the merger were cut by their time limit and a report that had met every
condition at 12:13 waited for its turn in a ~2,000-report round-robin): first the reports that can be decided now
(24 h window open and enough comments for the confirmations, unless the last read found too few confirmations and
nothing changed since), then never-tallied ones, then labeled ones changed since their last read, then the rest,
least recently read first.
"""
import base64
import datetime as dt
import json
import os
import re
import sys
import time
import urllib.parse
from pathlib import Path

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
os.environ.setdefault("MIN_ACCOUNT_DAYS", "60")
import proposal_check  # noqa: E402
import proposal_vote as pv  # noqa: E402  (api, qualifies, ts, NOW, REPO, DRY)

REPO, DRY, api = pv.REPO, pv.DRY, pv.api
CONFIRMS = int(os.environ.get("CONFIRMS", "2"))
MIN_OPEN_HOURS = int(os.environ.get("MIN_OPEN_HOURS", "24"))
MARK = "<!-- review-report-tally -->"
LABEL, HOLD = "review-report", "review-hold"
ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
CR_PATH = "content/community_review.json"
SE_PATH = "data/settled_elsewhere/community_reports.json"
STATE_PATH = os.environ.get("REVIEW_VOTE_STATE", "")
REVISIT_HOURS = float(os.environ.get("REVISIT_HOURS", "6"))
WRITE_GAP = float(os.environ.get("WRITE_GAP", "1.0"))
MAX_WRITES = int(os.environ.get("MAX_WRITES", "200"))
MAX_SECONDS = float(os.environ.get("MAX_SECONDS", "0"))
SAVE_EVERY = 25  # reports processed between two saves of the state


class WriteBudget(Exception):
    """MAX_WRITES reached: stop the pass; the reports left are taken first by the next one."""


_writes = {"n": 0, "last": 0.0}


def write(path, method, body):
    """A content-creating call (POST/PATCH/PUT), spaced by WRITE_GAP and capped at MAX_WRITES per pass."""
    if _writes["n"] >= MAX_WRITES:
        raise WriteBudget()
    wait = _writes["last"] + WRITE_GAP - time.monotonic()
    if wait > 0:
        time.sleep(wait)
    _writes["n"] += 1
    try:
        return api(path, method, body)
    finally:
        _writes["last"] = time.monotonic()

KIND_MISSTATED = "does not say what the problem says"
KIND_SETTLED = "already settled elsewhere"
KIND_STEP = "reduction step"
KIND_LOOPHOLE = "only exploits a loophole"
KIND_CONFIRM = "genuinely new"
CTRL = re.compile(r"[\x00-\x08\x0b\x0c\x0e-\x1f\x7f​-‏‪-‮⁦-⁩]")
URL = re.compile(r"https://[A-Za-z0-9.-]+\.[A-Za-z]{2,}(?:/[^\s<>\"'()\[\]`]*)?")


def sections(body):
    """GitHub issue forms render as '### Label' followed by the answer."""
    out, cur = {}, None
    for line in (body or "").splitlines():
        m = re.match(r"^###\s+(.*\S)\s*$", line)
        if m:
            cur = m.group(1).strip().lower()
            out[cur] = []
        elif cur is not None:
            out[cur].append(line)
    return {k: "\n".join(v).strip() for k, v in out.items()}


def clean(s, n):
    s = CTRL.sub("", s or "").replace("_No response_", "").strip()
    s = re.sub(r"```[\s\S]*?```", " [code] ", s)
    s = re.sub(r"[<>]", "", s)  # plain text only, everywhere it is shown
    s = re.sub(r"\s+", " ", s)
    return s[:n].rstrip() + ("…" if len(s) > n else "")


def get_file(path):
    """(json, sha) of a small file on main, or ({}, None) when it does not exist."""
    try:
        r = api(f"repos/{REPO}/contents/{urllib.parse.quote(path)}?ref=main")
    except RuntimeError as e:
        if "404" in str(e) or "Not Found" in str(e):
            return {}, None
        raise
    return json.loads(base64.b64decode(r["content"]).decode("utf-8")), r["sha"]


def put_file(path, data, sha, message):
    body = {"message": message, "branch": "main",
            "content": base64.b64encode((json.dumps(data, ensure_ascii=False, indent=1) + "\n").encode()).decode()}
    if sha:
        body["sha"] = sha
    write(f"repos/{REPO}/contents/{urllib.parse.quote(path)}", "PUT", body)


def exists_on_main(path):
    try:
        api(f"repos/{REPO}/contents/{urllib.parse.quote(path)}?ref=main")
        return True
    except RuntimeError:
        return False


def proof_authors(pid):
    """GitHub logins of every commit author of proofs/<pid>.lean on main (the solver and anyone who replaced the proof).
    None when it cannot be read: a check is then not recorded this time."""
    try:
        cs = api(f"repos/{REPO}/commits?sha=main&path={urllib.parse.quote('proofs/' + pid + '.lean')}&per_page=100") or []
    except RuntimeError:
        return None
    return {(c.get("author") or {}).get("login", "").lower() for c in cs} - {""}


def maintainer_reviewed():
    try:
        r = json.load(open(os.path.join(ROOT, "content", "open_review.json"), encoding="utf-8"))
        return {k: set(r.get(k, {})) for k in ("confirmed", "flagged", "known")}
    except Exception:
        return {"confirmed": set(), "flagged": set(), "known": set()}


def comment(num, body, cs=None):
    if DRY:
        print(f"--- #{num} ---\n{body}\n")
        return
    if cs is None:
        cs = api(f"repos/{REPO}/issues/{num}/comments?per_page=100", paginate=True) or []
    mine = [c for c in cs if MARK in (c.get("body") or "") and c["user"]["login"] == "github-actions[bot]"]
    if mine:
        if mine[-1]["body"] != body:
            write(f"repos/{REPO}/issues/comments/{mine[-1]['id']}", "PATCH", {"body": body})
    else:
        write(f"repos/{REPO}/issues/{num}/comments", "POST", {"body": body})


def process(issue, ids, reviewed):
    num, reporter = issue["number"], issue["user"]["login"]
    labels = {l["name"] for l in issue.get("labels", [])}
    if LABEL not in labels and not DRY:
        try:
            write(f"repos/{REPO}/issues/{num}/labels", "POST", {"labels": [LABEL]})
        except RuntimeError:
            pass
    sec = sections(issue.get("body"))
    pid = clean(sec.get("problem or step id", ""), 200).strip("` ")
    finding = sec.get("finding", "").lower()
    evidence = sec.get("evidence", "")
    head = [MARK, "**Community check of this review report**\n"]
    how = ("How it works: established contributors (GitHub account at least 60 days old with a merged pull request here, "
           "other than the reporter) check the evidence and post a comment whose line starts with `/confirm` (then what you "
           "checked), or `/object` with a reason. Open reports needing a check: https://github.com/" + REPO +
           "/issues?q=is%3Aissue+is%3Aopen+in%3Atitle+%22Review%3A%22 . "
           f"With {CONFIRMS} confirmations, no objection and {MIN_OPEN_HOURS} h open, the finding is recorded and credited "
           "automatically. A confirmation that a result is new is recorded as *checked by the community, awaiting maintainer "
           "sign-off*: nothing is ever marked solved by this vote, and authors of the proof are not counted.")
    if not sec:
        comment(num, "\n".join(head + ["This issue was not made with the Review report form, so it cannot be checked automatically. "
                                       "A maintainer will read it. Form: https://github.com/" + REPO + "/issues/new?template=review-report.yml"]))
        return
    if KIND_STEP in finding:
        enabled = Path(__file__).with_name("step-disproofs-enabled").is_file()
        comment(num, "\n".join(head + [
            f"Submit `proofs/{pid}.lean` with `theorem OMA.disproof : ¬ (OMA.R_<…>.H<k>) := by ...` to refute this hypothesis."
            if enabled else "A maintainer will review this false step. Please link a Lean disproof of the exact hypothesis if available."
        ]))
        return
    check = KIND_CONFIRM in finding
    if not any(k in finding for k in (KIND_MISSTATED, KIND_LOOPHOLE, KIND_SETTLED, KIND_CONFIRM)):
        comment(num, "\n".join(head + ["The Finding field is missing or unknown; please edit the issue with the form's options."]))
        return
    if pid not in ids:
        # "arxiv-1 (and mo-2)": the tally reads one id per report, so say that instead of "not a problem id"
        named = list(dict.fromkeys(t for t in (w.rstrip(".-") for w in re.findall(r"[A-Za-z0-9][\w.\-]*", pid))
                                   if t in ids))
        if len(named) > 1:
            comment(num, "\n".join(head + [f"This report names {len(named)} problems (" + ", ".join(f"`{t}`" for t in named) +
                                           "). The tally counts one problem per report: open one report for each "
                                           "problem, or edit this issue so that the id field holds a single id."]))
            return
    if pid not in ids and re.search(r"\.R\d+\.H\d+$", pid):
        comment(num, "\n".join(head + [f"`{pid}` is a reduction step. Use the false-step finding to report a refuted "
                                       "hypothesis and link the Lean evidence. If the original problem was misstated, report that problem."]))
        return
    if pid not in ids:
        comment(num, "\n".join(head + [f"`{pid or '?'}` is not a problem id of the catalogue (use the id from lefttosolve.com/p/<id>). "
                                       "Edit the issue to fix it."]))
        return
    for state, s in reviewed.items():
        if pid in s:
            comment(num, "\n".join(head + [f"`{pid}` already has a maintainer review ({state}). Disagreements with an existing "
                                           "review are decided by a maintainer, who will read this report."]))
            return

    authors = set()
    if check:
        if not exists_on_main(f"proofs/{pid}.lean"):
            comment(num, "\n".join(head + [f"`{pid}` has no accepted proof on main, so there is no result to confirm yet. "
                                           "A statement that is wrong can be reported with the first option of the form."]))
            return
        authors = proof_authors(pid)
        if authors is None:
            print(f"#{num}: proof authors unreadable, retry later")
            return "retry"
        if reporter.lower() in authors:
            comment(num, "\n".join(head + ["You authored this proof: a check of your own result is not counted. "
                                           "Ask someone else to open the report."]))
            return

    cmds, allc = {}, api(f"repos/{REPO}/issues/{num}/comments?per_page=100", paginate=True) or []
    for c in allc:
        u = c.get("user") or {}
        if u.get("type") != "User":
            continue
        for line in (c.get("body") or "").splitlines():
            # first word, so "/confirm checked the statement" counts; a quote ("> /confirm") or code does not
            t = (line.strip().lower().split() or [""])[0].rstrip(".,:;")
            if t in ("/confirm", "/object"):
                cmds[u["login"]] = t
    confirms, objections, ignored = [], [], []
    for login, cmd in sorted(cmds.items()):
        if login.lower() == reporter.lower():
            continue
        if login.lower() in authors:
            ignored.append(f"@{login} (authored the proof)")
            continue
        ok, why = pv.qualifies(login)
        if not ok:
            ignored.append(f"@{login} ({why})")
        elif cmd == "/confirm":
            confirms.append(login)
        else:
            objections.append(login)
    # for the next pass's order (main): confirmations counted now, and whether an objection blocks
    issue["_votes"] = {"c": len(confirms), "b": int(bool(objections)), "n": issue.get("comments", 0)}
    hours = (pv.NOW - pv.ts(issue["created_at"])).total_seconds() / 3600
    blockers = []
    if len(confirms) < CONFIRMS:
        blockers.append(f"{len(confirms)} of {CONFIRMS} confirmations")
    if objections:
        blockers.append("objection by " + ", ".join("@" + o for o in objections))
    if hours < MIN_OPEN_HOURS:
        # a fixed date, not "open for N h": the tally text then changes only when votes do (no PATCH every pass)
        ready = (pv.ts(issue["created_at"]) + dt.timedelta(hours=MIN_OPEN_HOURS)).strftime("%Y-%m-%d %H:%M UTC")
        blockers.append(f"can be recorded from {ready} ({MIN_OPEN_HOURS} h minimum)")
    if HOLD in labels:
        blockers.append("on hold by a maintainer")
    lines = head + [f"- Problem: `{pid}` · reported by @{reporter}",
                    f"- Confirmations: {len(confirms)}/{CONFIRMS}" + (" (" + ", ".join("@" + c for c in confirms) + ")" if confirms else "")]
    if objections:
        lines.append("- Objections: " + ", ".join("@" + o for o in objections))
    if ignored:
        lines.append("- Not counted: " + "; ".join(ignored))
    lines += ["", how, ""]
    if blockers:
        comment(num, "\n".join(lines + ["Not recorded yet:\n" + "\n".join(f"- {b}" for b in blockers)]), allc)
        print(f"#{num}: waiting ({'; '.join(blockers)})")
        # a failed account lookup is published as "not counted" but must not make the report look settled
        return "retry" if any("lookup failed" in x for x in ignored) else None

    issue_url = f"https://github.com/{REPO}/issues/{num}"
    links = list(dict.fromkeys(URL.findall(evidence)))[:6]
    reason = (f"Community review (issue {num}): " + clean(evidence, 1200))
    entry = {"date": pv.NOW.date().isoformat(), "evidence": links + [issue_url], "reason": reason,
             "reporter": reporter, "confirmed_by": confirms, "issue": num}
    has_proof = check or exists_on_main(f"proofs/{pid}.lean")
    if check:
        path, data, sha = CR_PATH, *get_file(CR_PATH)
        data.setdefault("checked", {})
        if pid in data.get("flagged", {}) or pid in data.get("known", {}):
            comment(num, "\n".join(lines + [f"`{pid}` already has a community finding against it; a maintainer decides."]))
            return
        if pid in data["checked"]:
            comment(num, "\n".join(lines + ["Already recorded."]))
            return
        state = "checked"
        data["checked"][pid] = entry
        what = "checked by the community (statement faithful, result new), awaiting maintainer sign-off"
    elif KIND_SETTLED in finding and not has_proof:
        path, data, sha = SE_PATH, *get_file(SE_PATH)
        data.setdefault("about", "Problems reported as already settled, checked by maintainers or by a community vote (tools/review_vote.py).")
        data.setdefault("entries", {})
        if pid in data["entries"]:
            comment(num, "\n".join(lines + ["Already recorded."]))
            return
        data["entries"][pid] = {"reason": reason, "source": (links or [issue_url])[0], "issue": issue_url,
                                "date": entry["date"], "reporter": reporter, "confirmed_by": confirms}
        what = "recorded as settled elsewhere"
    else:
        state = "known" if KIND_SETTLED in finding else "flagged"
        path, data, sha = CR_PATH, *get_file(CR_PATH)
        data.setdefault("about", "Statement reviews decided by a community vote (tools/review_vote.py). Read together with content/open_review.json, which takes precedence.")
        data.setdefault("flagged", {})
        data.setdefault("known", {})
        if pid in data["flagged"] or pid in data["known"]:
            comment(num, "\n".join(lines + ["Already recorded."]))
            return
        data[state][pid] = entry
        what = "recorded as " + ("already known" if state == "known" else "mis-stated (the proof does not solve the problem)")
    if DRY:
        print(f"#{num}: would write {path}: {pid} {what}")
        return
    if _writes["n"] + 3 > MAX_WRITES:  # record, comment and close together, never a recorded finding left open
        raise WriteBudget()
    try:
        put_file(path, data, sha, f"Community review: {pid} {what} (issue {num})")
    except RuntimeError:  # someone wrote in between: read again and retry once
        data2, sha2 = get_file(path)
        if path == SE_PATH:
            data2.setdefault("entries", {})[pid] = data["entries"][pid]
        else:
            data2.setdefault(state, {})[pid] = entry
        put_file(path, data2, sha2, f"Community review: {pid} {what} (issue {num})")
    comment(num, "\n".join(lines + [f"**Recorded:** `{pid}` {what}, crediting @{reporter} and "
                                    + ", ".join("@" + c for c in confirms) + ". It shows on the site after the next deploy. "
                                    "A maintainer can still revert it."]))
    write(f"repos/{REPO}/issues/{num}", "PATCH", {"state": "closed", "state_reason": "completed"})
    print(f"#{num}: {pid} {what}")
    return True


def is_report(i):
    return "pull_request" not in i and (i.get("title") or "").startswith(("Review:", "Review report:"))


def list_reports():
    """Open review reports: never-tallied ones (no label yet) oldest first, then every labeled one.
    The labeled set comes from the Issues list API, which (unlike search, 1,000 hits per query: 1,283 labeled open
    reports on 29 Nov) has no cap. Reports opened with the form carry the label from the start, so they are in it too."""
    base = f'repo:{REPO} is:issue is:open in:title "Review:"'
    q = urllib.parse.quote(f"{base} -label:{LABEL}")
    fresh, seen = [], set()
    for page in range(1, 11):
        items = None
        for attempt in range(3):
            try:
                items = api(f"search/issues?q={q}&per_page=100&page={page}&sort=created&order=asc")["items"]
                break
            except Exception as e:  # secondary rate limit: wait, then retry; never drop the rest silently
                print(f"search page {page}: {e}")
                time.sleep(20 * (attempt + 1))
        if items is None:
            break
        fresh += [i for i in items if i["number"] not in seen]
        seen.update(i["number"] for i in items)
        if len(items) < 100:
            break
    labeled = api(f"repos/{REPO}/issues?state=open&labels={urllib.parse.quote(LABEL)}&per_page=100"
                  "&sort=created&direction=asc", paginate=True) or []
    labeled = [i for i in labeled if i["number"] not in seen]
    return [i for i in fresh if is_report(i)], [i for i in labeled if is_report(i)]


def load_state():
    if not STATE_PATH:
        return {}
    try:
        with open(STATE_PATH, encoding="utf-8") as f:
            return json.load(f)
    except Exception:
        return {}


def save_state(state):
    if not STATE_PATH or DRY:
        return
    tmp = STATE_PATH + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(state, f)
    os.replace(tmp, STATE_PATH)


def unchanged(issue, st):
    """True when the report needs no new read: same updated_at as when it was last processed, its 24 h window did not
    open since then, and it was read less than REVISIT_HOURS ago (qualifications and maintainer reviews change too)."""
    if not st or st.get("u") != issue["updated_at"]:
        return False
    last = pv.ts(st["t"])
    ready = pv.ts(issue["created_at"]) + dt.timedelta(hours=MIN_OPEN_HOURS)
    if last < ready <= pv.NOW:
        return False
    return (pv.NOW - last).total_seconds() < REVISIT_HOURS * 3600


def decidable(issue, st):
    """True when the report may be recorded on this read: its 24 h window is open, no hold, it has enough comments
    to hold the confirmations (plus the bot's tally once labeled), and the last read did not already find too few
    confirmations or an objection with nothing changed since. A cheap guess from the listing; process() decides."""
    if pv.ts(issue["created_at"]) + dt.timedelta(hours=MIN_OPEN_HOURS) > pv.NOW:
        return False
    labels = {l["name"] for l in issue.get("labels", [])}
    if HOLD in labels or issue.get("comments", 0) < CONFIRMS + (LABEL in labels):
        return False
    st = st or {}
    if "c" in st and (st.get("u") == issue["updated_at"] or st.get("n") == issue.get("comments", 0)):
        # the last read counted the votes and no comment came since (updated_at also moves when the bot edits its tally)
        return st["c"] >= CONFIRMS and not st.get("b")
    if st.get("u") != issue["updated_at"]:
        return True  # never read, or something happened since (a vote, an edit)
    return pv.ts(st["t"]) < pv.ts(issue["created_at"]) + dt.timedelta(hours=MIN_OPEN_HOURS)  # state from older code


def order(fresh, labeled, state):
    """(reports in reading order, number skipped as unchanged, number possibly decidable now). Reports that can be
    decided now first (known to have enough confirmations, then the most commented, then the oldest), then never-tallied
    ones, then labeled ones never read or changed since their last read, then the rest least recently read first, so a
    pass cut by its time limit or by MAX_WRITES does not starve the same reports."""
    st = lambda i: state.get(str(i["number"]))
    todo = [i for i in labeled if not unchanged(i, st(i))]
    now = [i for i in fresh + todo if decidable(i, st(i))]
    now.sort(key=lambda i: (not (st(i) or {}).get("c", 0) >= CONFIRMS, -i.get("comments", 0), i["created_at"]))
    first = {i["number"] for i in now}
    last_read = lambda i: (st(i) or {}).get("t", "")
    changed = sorted((i for i in todo if i["number"] not in first and (st(i) or {}).get("u") != i["updated_at"]),
                     key=last_read)
    first |= {i["number"] for i in changed}
    rest = sorted((i for i in todo if i["number"] not in first), key=last_read)
    return now + [i for i in fresh if i["number"] not in first] + changed + rest, len(labeled) - len(todo), len(now)


def main():
    start = time.monotonic()
    fresh, labeled = list_reports()
    state = load_state()
    open_now = {str(i["number"]) for i in fresh + labeled}
    state = {k: v for k, v in state.items() if k in open_now}
    found, skipped, n_now = order(fresh, labeled, state)
    print(f"{len(fresh)} never-tallied, {len(labeled)} labeled reports, {skipped} unchanged skipped, "
          f"{n_now} possibly decidable now (read first)")
    if not found:
        save_state(state)
        return
    ids, _ = proposal_check.known_catalogue()
    reviewed = maintainer_reviewed()
    wrote = done = 0
    try:
        for k, it in enumerate(found):
            if MAX_SECONDS and time.monotonic() - start > MAX_SECONDS:
                print(f"time budget of {MAX_SECONDS:.0f} s reached after {k} reports: the rest waits for the next pass")
                break
            try:
                r = process(it, ids, reviewed)
            except WriteBudget:
                raise
            except Exception as e:
                print(f"#{it['number']}: error {e}")
                continue
            wrote += r is True
            if r != "retry":
                # updated_at as listed: if this pass wrote the tally, the next pass reads the report once more and
                # finds nothing to change, after which it is skipped until someone touches it
                state[str(it["number"])] = {"u": it["updated_at"], "t": pv.NOW.strftime("%Y-%m-%dT%H:%M:%SZ"),
                                            **it.get("_votes", {})}
                done += 1
                if done % SAVE_EVERY == 0 or k + 1 == n_now:  # a pass cut by the job's time limit keeps what it read
                    save_state(state)
    except WriteBudget:
        print(f"write budget of {MAX_WRITES} reached: the rest waits for the next pass")
    save_state(state)
    print(f"{done} reports read, {wrote} recorded, {_writes['n']} writes, {time.monotonic() - start:.0f} s")
    if wrote and not DRY:
        try:
            api(f"repos/{REPO}/actions/workflows/deploy-cloudflare.yml/dispatches", "POST", {"ref": "main"})
        except RuntimeError as e:
            print(f"deploy dispatch failed: {e}")


if __name__ == "__main__":
    main()

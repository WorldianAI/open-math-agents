import base64
import datetime as dt
import importlib.util
import json
import os
import re
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

os.environ.setdefault("REPO", "o/r")
TOOLS = Path(__file__).resolve().parents[1] / "tools"
sys.path.insert(0, str(TOOLS))
spec = importlib.util.spec_from_file_location("review_vote", TOOLS / "review_vote.py")
rv = importlib.util.module_from_spec(spec)
spec.loader.exec_module(rv)

NOW = rv.pv.NOW


def iso(t):
    return t.strftime("%Y-%m-%dT%H:%M:%SZ")


def issue(n, *, labeled=True, title=None, updated=None, created=None, pr=False):
    i = {"number": n, "title": title or f"Review: p-{n}", "labels": [{"name": rv.LABEL}] if labeled else [],
         "updated_at": iso(updated or NOW - dt.timedelta(hours=1)),
         "created_at": iso(created or NOW - dt.timedelta(days=3)), "user": {"login": "rep"}, "body": ""}
    if pr:
        i["pull_request"] = {}
    return i


class FakeApi:
    """Answers the two listing calls; records every other call."""

    def __init__(self, fresh, labeled):
        self.fresh, self.labeled, self.calls = fresh, labeled, []

    def __call__(self, path, method="GET", fields=None, paginate=False):
        self.calls.append((method, path, paginate))
        if path.startswith("search/issues"):
            return {"items": self.fresh}
        if path.startswith(f"repos/{rv.REPO}/issues?"):
            return self.labeled
        return None


class Base(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.state = os.path.join(self.tmp.name, "state.json")
        patches = [mock.patch.object(rv, "STATE_PATH", self.state), mock.patch.object(rv, "DRY", False),
                   mock.patch.object(rv, "WRITE_GAP", 0), mock.patch.object(rv.time, "sleep"),
                   mock.patch.object(rv.proposal_check, "known_catalogue", return_value=(set(), None)),
                   mock.patch.object(rv, "maintainer_reviewed", return_value={})]
        for p in patches:
            p.start()
            self.addCleanup(p.stop)
        rv._writes.update(n=0, last=0.0)

    def tearDown(self):
        self.tmp.cleanup()

    def run_main(self, fresh, labeled, process=None):
        fake = FakeApi(fresh, labeled)
        seen = []

        def proc(it, ids, reviewed):
            seen.append(it["number"])
            return process(it) if process else None
        with mock.patch.object(rv, "api", fake), mock.patch.object(rv, "process", proc):
            rv.main()
        return seen, fake

    def saved(self):
        return json.loads(Path(self.state).read_text())

    def put(self, st):
        Path(self.state).write_text(json.dumps(st))


class ListReports(Base):
    def test_labeled_set_comes_from_the_uncapped_issues_list(self):
        labeled = [issue(n) for n in range(1, 1301)] + [issue(5000, pr=True), issue(5001, title="Bug: x")]
        fake = FakeApi([issue(9000, labeled=False)], labeled)
        with mock.patch.object(rv, "api", fake):
            fresh, lab = rv.list_reports()
        self.assertEqual([i["number"] for i in fresh], [9000])
        self.assertEqual(len(lab), 1300)  # past the 1,000 search cap; pull requests and other titles dropped
        lists = [c for c in fake.calls if c[1].startswith(f"repos/{rv.REPO}/issues?")]
        self.assertEqual(len(lists), 1)
        self.assertTrue(lists[0][2], "the issues list must be paginated")
        self.assertIn("labels=review-report", lists[0][1])
        searches = [c for c in fake.calls if c[1].startswith("search/")]
        self.assertTrue(all("-label" in urllib_unquote(c[1]) for c in searches), "search only for never-tallied reports")

    def test_search_error_is_retried_not_dropped(self):
        calls = {"n": 0}

        def flaky(path, method="GET", fields=None, paginate=False):
            if path.startswith("search/"):
                calls["n"] += 1
                if calls["n"] == 1:
                    raise RuntimeError("403 secondary rate limit")
                return {"items": [issue(7, labeled=False)]}
            return []
        with mock.patch.object(rv, "api", flaky), mock.patch.object(rv.time, "sleep"):
            fresh, _ = rv.list_reports()
        self.assertEqual([i["number"] for i in fresh], [7])


def urllib_unquote(s):
    import urllib.parse
    return urllib.parse.unquote(s)


class SkipUnchanged(Base):
    def test_unchanged_reports_are_skipped_on_the_next_pass(self):
        reports = [issue(1), issue(2), issue(3)]
        seen, _ = self.run_main([], reports)
        self.assertEqual(sorted(seen), [1, 2, 3])
        reports[1] = issue(2, updated=NOW - dt.timedelta(minutes=5))  # a new vote
        seen, _ = self.run_main([], reports)
        self.assertEqual(seen, [2])

    def test_report_is_read_again_when_its_24h_window_opens(self):
        created = NOW - dt.timedelta(hours=23)
        r = issue(1, created=created, updated=created)
        self.run_main([], [r])
        st = self.saved()
        self.assertIn("1", st)
        # same report, next pass after the window opened
        st["1"]["t"] = iso(created + dt.timedelta(hours=23, minutes=30))
        self.put(st)
        with mock.patch.object(rv.pv, "NOW", created + dt.timedelta(hours=24, minutes=1)):
            seen, _ = self.run_main([], [r])
        self.assertEqual(seen, [1])

    def test_revisit_after_revisit_hours(self):
        r = issue(1)
        self.run_main([], [r])
        st = self.saved()
        st["1"]["t"] = iso(NOW - dt.timedelta(hours=rv.REVISIT_HOURS + 1))
        self.put(st)
        seen, _ = self.run_main([], [r])
        self.assertEqual(seen, [1])

    def test_retry_and_errors_are_not_remembered(self):
        def p(it):
            if it["number"] == 1:
                return "retry"
            if it["number"] == 2:
                raise RuntimeError("boom")
        self.run_main([], [issue(1), issue(2), issue(3)], p)
        self.assertEqual(set(self.saved()), {"3"})

    def test_closed_reports_leave_the_state(self):
        self.run_main([], [issue(1), issue(2)])
        self.run_main([], [issue(2)])
        self.assertEqual(set(self.saved()), {"2"})

    def test_never_tallied_first_then_least_recently_processed(self):
        st = {"1": {"u": "x", "t": iso(NOW - dt.timedelta(hours=1))}, "2": {"u": "x", "t": iso(NOW - dt.timedelta(hours=3))}}
        self.put(st)
        seen, _ = self.run_main([issue(9, labeled=False)], [issue(1), issue(2), issue(3)])
        self.assertEqual(seen, [9, 3, 2, 1])

    def test_state_is_saved_during_the_pass(self):
        """A pass killed by the job's time limit (no final save) still keeps the reports it read."""
        def p(it):
            if it["number"] == 30:
                raise KeyboardInterrupt  # stands for the runner's cancellation
        with mock.patch.object(rv, "SAVE_EVERY", 10), self.assertRaises(KeyboardInterrupt):
            self.run_main([], [issue(n) for n in range(1, 41)], p)
        self.assertEqual(len(self.saved()), 20)
        seen, _ = self.run_main([], [issue(n) for n in range(1, 41)])
        self.assertEqual(seen, list(range(21, 41)))  # the next pass skips the 20 saved ones

    def test_no_state_file_processes_everything(self):
        with mock.patch.object(rv, "STATE_PATH", ""):
            seen, _ = self.run_main([], [issue(1), issue(2)])
            seen2, _ = self.run_main([], [issue(1), issue(2)])
        self.assertEqual((sorted(seen), sorted(seen2)), ([1, 2], [1, 2]))


class Throttle(Base):
    def test_writes_are_capped_per_pass(self):
        written = []

        def p(it):
            rv.write(f"repos/o/r/issues/{it['number']}/comments", "POST", {"body": "t"})
            written.append(it["number"])
        with mock.patch.object(rv, "MAX_WRITES", 2):
            seen, fake = self.run_main([], [issue(1), issue(2), issue(3), issue(4)], p)
        self.assertEqual(written, [1, 2])
        self.assertEqual(seen, [1, 2, 3])  # the third hit the cap and stopped the pass
        self.assertEqual(set(self.saved()), {"1", "2"})  # 3 and 4 are taken first next time
        self.assertEqual(len([c for c in fake.calls if c[0] == "POST"]), 2)

    def test_writes_are_spaced(self):
        sleeps = []
        with mock.patch.object(rv, "WRITE_GAP", 1.0), mock.patch.object(rv.time, "sleep", sleeps.append), \
                mock.patch.object(rv, "api", lambda *a, **k: None):
            rv.write("a", "POST", {})
            rv.write("b", "POST", {})
        self.assertEqual(len(sleeps), 1)
        self.assertGreater(sleeps[0], 0.5)

    def test_tally_comment_goes_through_the_throttle(self):
        with mock.patch.object(rv, "api", return_value=[]) as api, mock.patch.object(rv, "MAX_WRITES", 0):
            with self.assertRaises(rv.WriteBudget):
                rv.comment(5, "body")
        self.assertFalse([c for c in api.call_args_list if c.args[1:2] == ("POST",)])


def report(n, *, created, updated=None, comments=1, finding="The formal statement does not say what the problem says"):
    """A labeled report made with the form, as the Issues list API returns it."""
    i = issue(n, created=created, updated=updated or created)
    i["comments"] = comments
    i["body"] = f"### Problem or step id\n\np-{n}\n\n### Finding\n\n{finding}\n\n### Evidence\n\nhttps://example.org/{n}\n"
    return i


class GitHub:
    """A mocked API for whole passes through the real process(): listing, comments, contents, writes."""

    def __init__(self, labeled, votes):
        self.labeled, self.votes, self.calls, self.written = labeled, votes, [], []

    def __call__(self, path, method="GET", fields=None, paginate=False):
        self.calls.append((method, path))
        if method == "PUT":
            self.written.append(json.loads(base64.b64decode(fields["content"])))
        if path.startswith("search/issues"):
            return {"items": []}
        if path.startswith(f"repos/{rv.REPO}/issues?"):
            return self.labeled
        m = re.match(rf"repos/{rv.REPO}/issues/(\d+)/comments\?", path)
        if m and method == "GET":
            return [{"id": k, "user": {"login": u, "type": "User"}, "body": "/confirm checked"}
                    for k, u in enumerate(self.votes.get(int(m.group(1)), []))]
        if path.startswith(f"repos/{rv.REPO}/contents/") and method == "GET":
            if "community_review" in path:
                return {"content": base64.b64encode(b"{}").decode(), "sha": "s1"}
            return {"sha": "p"}  # proofs/<id>.lean exists
        return {}

    def recorded(self):
        return [p for m, p in self.calls if m == "PUT" and "community_review" in p]

    def closed(self):
        return [p for m, p in self.calls if m == "PATCH" and re.search(r"/issues/\d+$", p)]


class ReviewForm(unittest.TestCase):
    @unittest.skipUnless(importlib.util.find_spec("yaml"), "PyYAML is needed to parse the issue form")
    def test_finding_choices_are_strings(self):
        import yaml

        template = TOOLS.parent / ".github/ISSUE_TEMPLATE/review-report.yml"
        fields = yaml.safe_load(template.read_text(encoding="utf-8"))["body"]
        options = next(field["attributes"]["options"] for field in fields if field.get("id") == "kind")
        self.assertTrue(all(isinstance(option, str) for option in options))
        self.assertIn("The result is genuinely new: I checked it (confirmation)", options)


class IdField(Base):
    """#110879 put two catalogue ids in the id field and was told it was "not a problem id of the catalogue"."""

    def setUp(self):
        super().setUp()
        for p in [mock.patch.object(rv, "write"), mock.patch.object(rv, "api", return_value=[])]:
            p.start()
            self.addCleanup(p.stop)
        self.said = []
        p = mock.patch.object(rv, "comment", side_effect=lambda num, body, cs=None: self.said.append(body))
        p.start()
        self.addCleanup(p.stop)
        self.ids = {"arxiv-2204.07928", "mo-344361", "Erdos142.erdos_142"}

    def run_with(self, field):
        i = issue(7)
        i["body"] = (f"### Problem or step id\n\n{field}\n\n### Finding\n\nThe problem was already settled elsewhere\n\n"
                     "### Evidence\n\nhttps://example.org/7\n")
        rv.process(i, self.ids, {})
        self.assertEqual(len(self.said), 1)
        return self.said[0]

    def test_several_catalogue_ids_get_the_one_per_report_message(self):
        said = self.run_with("arxiv-2204.07928 (and mo-344361)")
        self.assertIn("names 2 problems (`arxiv-2204.07928`, `mo-344361`)", said)
        self.assertIn("one problem per report", said)
        self.assertNotIn("is not a problem id", said)

    def test_repeated_id_and_trailing_dot_are_one_problem(self):
        said = self.run_with("Erdos142.erdos_142, Erdos142.erdos_142.")
        self.assertIn("is not a problem id", said)

    def test_unknown_id_keeps_the_catalogue_message(self):
        said = self.run_with("arxiv-9999.99999")
        self.assertIn("`arxiv-9999.99999` is not a problem id of the catalogue", said)


class DecidableFirst(Base):
    """30 Nov: #88878 met every condition at 12:13 but waited behind ~2,000 reports in the round-robin, and every pass
    was cut first (time limit, write budget). Reports that can be decided now are read before all others."""

    def setUp(self):
        super().setUp()
        for p in [mock.patch.object(rv.pv, "qualifies", return_value=(True, "contributor")),
                  mock.patch.object(rv.proposal_check, "known_catalogue",
                                    return_value=({f"p-{n}" for n in range(1, 100)}, None))]:
            p.start()
            self.addCleanup(p.stop)
        self.old = NOW - dt.timedelta(hours=30)
        # 40 waiting reports, never read in this run (no state): each pass writes their tally, one write each
        self.waiting = [report(n, created=self.old - dt.timedelta(hours=n)) for n in range(1, 41)]
        # the eligible one: opened 25 h ago, two confirmations, last read before its window opened, so it sorts
        # last by last-read time
        self.ready = report(88, created=NOW - dt.timedelta(hours=25), comments=3)
        self.put({"88": {"u": self.ready["updated_at"], "t": iso(NOW - dt.timedelta(hours=2))}})

    def test_eligible_report_is_recorded_when_the_write_budget_cuts_the_round_robin(self):
        gh = GitHub(self.waiting + [self.ready], {88: ["alice", "bob"]})
        with mock.patch.object(rv, "api", gh), mock.patch.object(rv, "MAX_WRITES", 5):
            rv.main()
        self.assertEqual(len(gh.recorded()), 1)
        self.assertEqual(list(gh.written[0]["flagged"]), ["p-88"])
        self.assertEqual(gh.closed(), [f"repos/{rv.REPO}/issues/88"])
        writes = [c for c in gh.calls if c[0] in ("POST", "PATCH", "PUT") and "/dispatches" not in c[1]]
        self.assertEqual(len(writes), 5)  # record, comment, close, then two tallies before the cap
        self.assertIn("/contents/", writes[0][1])
        self.assertIn(("POST", f"repos/{rv.REPO}/actions/workflows/deploy-cloudflare.yml/dispatches"), gh.calls)

    def test_eligible_report_is_recorded_when_the_time_budget_cuts_the_round_robin(self):
        clock = {"t": 0.0}

        def tick():
            clock["t"] += 10  # every report read costs 10 s
            return clock["t"]
        gh = GitHub(self.waiting + [self.ready], {88: ["alice", "bob"]})
        with mock.patch.object(rv, "api", gh), mock.patch.object(rv, "MAX_SECONDS", 60), \
                mock.patch.object(rv.time, "monotonic", tick):
            rv.main()
        self.assertEqual(len(gh.recorded()), 1)
        self.assertEqual(gh.closed(), [f"repos/{rv.REPO}/issues/88"])
        self.assertLess(len([c for c in gh.calls if c[0] == "POST"]), 40, "the round-robin was cut")
        self.assertTrue(self.saved(), "a cut pass still saves what it read")

    def test_first_pass_of_a_run_without_state(self):
        """A new merger run has no state: ready reports with enough comments still come first."""
        Path(self.state).unlink()
        seen, _ = self.run_main([], self.waiting + [self.ready])
        self.assertEqual(seen[0], 88)

    def test_waiting_reports_not_decidable(self):
        for i in (report(5, created=NOW - dt.timedelta(hours=23), comments=5),   # window not open yet
                  report(6, created=self.old, comments=2)):                       # tally + one vote at most
            self.assertFalse(rv.decidable(i, None), i["number"])
        held = report(7, created=self.old, comments=4)
        held["labels"].append({"name": rv.HOLD})
        self.assertFalse(rv.decidable(held, None))
        self.assertTrue(rv.decidable(report(8, created=self.old, comments=3), None))

    def test_vote_count_is_remembered(self):
        """After a read, the counted confirmations decide: one vote short stays in the round-robin until a comment
        comes; enough votes before the window opened puts the report first once it opens."""
        early = report(9, created=NOW - dt.timedelta(hours=20), comments=3)
        short = report(10, created=self.old, comments=3)
        gh = GitHub([early, short], {9: ["alice", "bob"], 10: ["alice"]})
        with mock.patch.object(rv, "api", gh):
            rv.main()
        st = self.saved()
        self.assertEqual((st["9"]["c"], st["10"]["c"]), (2, 1))
        self.assertFalse(rv.decidable(short, st["10"]))
        short2 = dict(short, comments=4, updated_at=iso(NOW))
        self.assertTrue(rv.decidable(short2, st["10"]), "a new comment: read it first")
        with mock.patch.object(rv.pv, "NOW", NOW + dt.timedelta(hours=5)):
            # the bot's own tally edit moved updated_at, but no new comment: the remembered count decides
            self.assertTrue(rv.decidable(dict(early, updated_at=iso(NOW)), st["9"]))
            self.assertFalse(rv.decidable(dict(short, updated_at=iso(NOW)), st["10"]))

    def test_order_groups(self):
        st = {"1": {"u": "old", "t": iso(NOW - dt.timedelta(hours=1))},           # changed since its last read
              "2": {"u": self.waiting[1]["updated_at"], "t": iso(NOW - dt.timedelta(hours=7))}}  # unchanged, revisit
        lab = [self.waiting[0], self.waiting[1], self.waiting[2], self.ready]
        fresh = [dict(report(50, created=NOW - dt.timedelta(hours=2)), labels=[])]
        found, skipped, n_now = rv.order(fresh, lab, {**st, "88": {"u": self.ready["updated_at"],
                                                                   "t": iso(NOW - dt.timedelta(hours=2))}})
        self.assertEqual([i["number"] for i in found], [88, 50, 3, 1, 2])
        self.assertEqual((skipped, n_now), (0, 1))


if __name__ == "__main__":
    unittest.main()

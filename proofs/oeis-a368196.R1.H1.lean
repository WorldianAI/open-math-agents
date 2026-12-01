import OMAReductions.R_oeis_a368196_R1

/-!
# Step H1 of the reduction oeis-a368196.R1: every start 4 ≤ n ≤ 100 reaches 2

We replace `f` by a computable map `g` with the same values: primality by trial division up to
the square root (`Nat.prime_def_le_sqrt`), `primeCounting` by a running count, and `prevPrime`
by a downward search (it is the greatest element of the bounded set of smaller primes). Then the
kernel checks that `g^[30] n = 2` for `4 ≤ n ≤ 100`: every trajectory reaches the fixed point 2
within 30 steps (the largest value met is 4421).
-/

namespace OMA.A368196Step

open OMA.S_oeis_a368196

/-- `nd n d fuel`: no divisor `m` of `n` with `d ≤ m` and `m * m ≤ n` (checked while fuel lasts). -/
def nd (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, fuel + 1 => if n < d * d then true else (n % d != 0 && nd n (d + 1) fuel)

lemma nd_spec (n : ℕ) : ∀ fuel d, 1 ≤ d → n < d + fuel →
    (nd n d fuel = true ↔ ∀ m, d ≤ m → m * m ≤ n → ¬ m ∣ n) := by
  intro fuel
  induction fuel with
  | zero =>
    intro d hd hn
    simp only [nd, true_iff]
    intro m hm hmm
    have : d * d ≤ m * m := Nat.mul_le_mul hm hm
    nlinarith
  | succ k ih =>
    intro d hd hn
    simp only [nd]
    split_ifs with h
    · simp only [true_iff]
      intro m hm hmm
      have : d * d ≤ m * m := Nat.mul_le_mul hm hm
      omega
    · rw [Bool.and_eq_true, bne_iff_ne, ne_eq, ih (d + 1) (by omega) (by omega)]
      constructor
      · rintro ⟨h1, h2⟩ m hm hmm hdvd
        rcases Nat.eq_or_lt_of_le hm with rfl | hlt
        · exact h1 (Nat.mod_eq_zero_of_dvd hdvd)
        · exact h2 m hlt hmm hdvd
      · intro hall
        refine ⟨fun h0 => hall d le_rfl (by omega) (Nat.dvd_of_mod_eq_zero h0), ?_⟩
        intro m hm hmm
        exact hall m (by omega) hmm

/-- Primality by trial division. -/
def pb (n : ℕ) : Bool := decide (2 ≤ n) && nd n 2 n

lemma pb_iff (n : ℕ) : pb n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt, pb, Bool.and_eq_true, decide_eq_true_iff]
  by_cases h2 : 2 ≤ n
  · rw [nd_spec n n 2 (by norm_num) (by omega)]
    constructor
    · rintro ⟨-, h⟩
      refine ⟨h2, fun m hm hms => h m hm ?_⟩
      exact Nat.le_sqrt.mp hms
    · rintro ⟨-, h⟩
      exact ⟨h2, fun m hm hmm => h m hm (Nat.le_sqrt.mpr hmm)⟩
  · constructor
    · rintro ⟨h, -⟩; exact absurd h h2
    · rintro ⟨h, -⟩; exact absurd h h2

/-- Running prime count: `pc n` is the number of primes `≤ n`. -/
def pc : ℕ → ℕ
  | 0 => 0
  | n + 1 => pc n + if pb (n + 1) then 1 else 0

lemma pc_count (n : ℕ) : pc n = Nat.count Nat.Prime (n + 1) := by
  induction n with
  | zero => simp [pc, Nat.count_succ, Nat.not_prime_zero]
  | succ n ih =>
    rw [pc, ih, Nat.count_succ Nat.Prime (n + 1)]
    congr 1
    by_cases h : (n + 1).Prime
    · rw [if_pos ((pb_iff _).mpr h), if_pos h]
    · rw [if_neg (fun hb => h ((pb_iff _).mp hb)), if_neg h]

lemma pc_eq (n : ℕ) : pc n = Nat.primeCounting n := by
  rw [pc_count]; rfl

/-- The greatest prime `< x` (or `0` if none). -/
def pv : ℕ → ℕ
  | 0 => 0
  | n + 1 => if pb n then n else pv n

lemma pv_greatest (x : ℕ) (hx : 3 ≤ x) : IsGreatest {p : ℕ | p.Prime ∧ p < x} (pv x) := by
  induction x with
  | zero => omega
  | succ n ih =>
    simp only [pv]
    split_ifs with h
    · refine ⟨⟨(pb_iff n).mp h, by omega⟩, fun p hp => by have := hp.2; omega⟩
    · have hn : ¬ n.Prime := fun hp => by rw [← pb_iff] at hp; simp [hp] at h
      have h3 : 3 ≤ n := by
        rcases (show n = 2 ∨ 3 ≤ n by omega) with rfl | h3
        · exact absurd Nat.prime_two hn
        · exact h3
      obtain ⟨hmem, hub⟩ := ih h3
      refine ⟨⟨hmem.1, by have := hmem.2; omega⟩, fun p hp => ?_⟩
      rcases Nat.lt_or_ge p n with hlt | hge
      · exact hub ⟨hp.1, hlt⟩
      · have : p = n := by have := hp.2; omega
        exact absurd (this ▸ hp.1) hn

lemma prevPrime_eq (x : ℕ) (hx : 3 ≤ x) : prevPrime x = pv x := by
  unfold prevPrime
  exact (pv_greatest x hx).csSup_eq

/-- The computable map. -/
def g (x : ℕ) : ℕ := if x = 2 then 2 else if pb x then x - pv x else x + pc x

lemma f_eq_g : f = g := by
  funext x
  unfold f g
  by_cases h2 : x = 2
  · simp [h2]
  · by_cases hp : x.Prime
    · have h3 : 3 ≤ x := by have := hp.two_le; omega
      simp [h2, hp, (pb_iff x).mpr hp, prevPrime_eq x h3]
    · have : pb x = false := by
        cases hb : pb x
        · rfl
        · exact absurd ((pb_iff _).mp hb) hp
      simp [h2, hp, this, pc_eq]

set_option maxRecDepth 100000 in
lemma check : ∀ n < 101, 4 ≤ n → g^[30] n = 2 := by decide +kernel

theorem h1 : OMA.R_oeis_a368196_R1.H1 := by
  intro n hn h4
  exact ⟨30, by rw [f_eq_g]; exact check n (by omega) h4⟩

end OMA.A368196Step

theorem OMA.solution : OMA.R_oeis_a368196_R1.H1 := OMA.A368196Step.h1

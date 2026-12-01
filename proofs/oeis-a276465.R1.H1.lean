import OMAReductions.R_oeis_a276465_R1

/-!
# Step H1 of the reduction oeis-a276465.R1: no `n ≤ 100` has an integral sum

For a divisor `d ≤ 100`, `0.d = d / 10 ^ k` with `k = 1, 2, 3` for one, two and three decimal
digits (`Nat.digits_len` and `Nat.log_eq_of_pow_le_of_lt_pow`). With this explicit form the kernel
checks that `Sum_{d | n} 0.d` has denominator different from 1 for every `1 ≤ n ≤ 100`, so it is
not an integer; and `n = 16450` is impossible for `n ≤ 100`.
-/

namespace OMA.A276465Step

open OMA.S_oeis_a276465

/-- `0.d` for `1 ≤ d ≤ 100`. -/
def fr (d : ℕ) : ℚ := (d : ℚ) / 10 ^ (if d < 10 then 1 else if d < 100 then 2 else 3)

lemma frac_eq (d : ℕ) (h1 : 1 ≤ d) (h2 : d ≤ 100) : frac d = fr d := by
  unfold frac fr
  rw [Nat.digits_len 10 d (by norm_num) (by omega)]
  split_ifs with ha hb
  · rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 0) (by simpa using h1) (by simpa using ha)]
  · rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 1) (by simpa using (show 10 ≤ d by omega))
      (by simpa using hb)]
  · rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 2) (by norm_num; omega) (by norm_num; omega)]

/-- The sum with the explicit `0.d`. -/
def S' (n : ℕ) : ℚ := ∑ d ∈ n.divisors, fr d

lemma S_eq (n : ℕ) (hn : n ≤ 100) : S n = S' n := by
  unfold S S'
  refine Finset.sum_congr rfl fun d hd => frac_eq d (Nat.pos_of_mem_divisors hd) ?_
  exact le_trans (Nat.divisor_le hd) hn

set_option maxRecDepth 100000 in
lemma den_ne : ∀ n < 101, 0 < n → (S' n).den ≠ 1 := by decide +kernel

theorem h1 : OMA.R_oeis_a276465_R1.H1 := by
  intro n hn hpos
  constructor
  · rintro ⟨z, hz⟩
    exfalso
    rw [S_eq n hn] at hz
    apply den_ne n (by omega) hpos
    rw [hz]
    simp
  · intro h
    omega

end OMA.A276465Step

theorem OMA.solution : OMA.R_oeis_a276465_R1.H1 := OMA.A276465Step.h1

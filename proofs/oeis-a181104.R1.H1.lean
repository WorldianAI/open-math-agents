import OMAReductions.R_oeis_a181104_R1

/-!
Finite range of Lehmer's conjecture: `tau n ≠ 0` for `1 ≤ n ≤ 1000`.

Let `F = ∏_{k=1}^{1000} (1 - X^k)^24`; for `n ≤ 1000` the coefficient of `X^(n-1)` in `F` is
`tau n`.  Kronecker substitution: with `B = 2^1100`, the value `F(B)` modulo `B^1000` is computed
in the kernel with GMP-accelerated `Nat` operations.  A majorant argument at `x = 1/2` gives
`|F.coeff i| ≤ 2^(i+48) < B/2` for `i < 1000`, so after adding the offset `∑ (B/2) B^i` the base-`B`
digits are exactly `F.coeff i + B/2`, and the kernel checks that none of them equals `B/2`.
-/

namespace OMA.A181104Step

open Polynomial Finset

/-! ### The computation

All definitions and correctness lemmas are generic in the digit width `w`, the number of
coefficients `L` and the total number of bits `T`; the numbers are inserted only in the final
kernel check. -/

/-- Mask for reduction modulo `2^T`. -/
def mask (T : ℕ) : ℕ := 2 ^ T - 1

/-- Force a natural number to a literal before passing it on. -/
def force {α : Type} (v : ℕ) (f : ℕ → α) : α :=
  match v with
  | 0 => f 0
  | m + 1 => f (m + 1)

theorem force_eq {α : Type} (v : ℕ) (f : ℕ → α) : force v f = f v := by
  cases v <;> rfl

/-- Multiply by `1 - (2^w)^k` modulo `2^T`. -/
def step (w T v k : ℕ) : ℕ := (v + (2 ^ T - ((v <<< (w * k)) &&& mask T))) &&& mask T

def loop (w T : ℕ) : ℕ → ℕ → ℕ
  | 0, v => v
  | n + 1, v => force (step w T v (n + 1)) (loop w T n)

def mulm (T a b : ℕ) : ℕ := (a * b) &&& mask T

def pow24 (T q : ℕ) : ℕ :=
  force (mulm T q q) fun q2 =>
  force (mulm T q2 q2) fun q4 =>
  force (mulm T q4 q4) fun q8 =>
  force (mulm T q8 q8) fun q16 =>
  mulm T q16 q8

/-- The offset `∑_{i<n} 2^(w-1) 2^(w i)`. -/
def offs (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => force (offs w n) fun s => s + 1 <<< (w * n + (w - 1))

def U (w L T : ℕ) : ℕ := force (pow24 T (loop w T L 1)) fun v => (v + offs w L) &&& mask T

def checkAll (w u : ℕ) : ℕ → Bool
  | 0 => true
  | m + 1 =>
    !(Nat.beq ((u >>> (w * m)) &&& (2 ^ w - 1)) (2 ^ (w - 1))) && checkAll w u m

def check (w L T : ℕ) : Bool := force (U w L T) fun u => checkAll w u L

set_option maxRecDepth 100000 in
theorem check_true : check 1100 1000 1100000 = true := by decide +kernel

/-! ### Correctness of the computation -/

theorem and_mask (T x : ℕ) : x &&& mask T = x % 2 ^ T := Nat.and_two_pow_sub_one_eq_mod x T

theorem cast_mod (T x : ℕ) : ((x % 2 ^ T : ℕ) : ZMod (2 ^ T)) = (x : ZMod (2 ^ T)) :=
  ZMod.natCast_mod x (2 ^ T)

theorem cast_step (w T v k : ℕ) :
    (step w T v k : ZMod (2 ^ T)) = (v : ZMod (2 ^ T)) * (1 - ((2 : ZMod (2 ^ T)) ^ w) ^ k) := by
  have h : (v <<< (w * k)) % 2 ^ T ≤ 2 ^ T := (Nat.mod_lt _ (Nat.two_pow_pos T)).le
  unfold step
  rw [and_mask, and_mask, cast_mod, Nat.cast_add, Nat.cast_sub h, cast_mod, ZMod.natCast_self,
    Nat.shiftLeft_eq, ← pow_mul]
  push_cast
  ring

theorem cast_loop (w T n v : ℕ) :
    (loop w T n v : ZMod (2 ^ T)) =
      (v : ZMod (2 ^ T)) * ∏ k ∈ Icc 1 n, (1 - ((2 : ZMod (2 ^ T)) ^ w) ^ k) := by
  induction n generalizing v with
  | zero => simp [loop]
  | succ n ih =>
    rw [loop, force_eq, ih, cast_step, prod_Icc_succ_top (Nat.le_add_left 1 n)]
    ring

theorem cast_mulm (T a b : ℕ) : (mulm T a b : ZMod (2 ^ T)) = (a : ZMod (2 ^ T)) * b := by
  unfold mulm
  rw [and_mask, cast_mod, Nat.cast_mul]

theorem cast_pow24 (T q : ℕ) : (pow24 T q : ZMod (2 ^ T)) = (q : ZMod (2 ^ T)) ^ 24 := by
  unfold pow24
  simp only [force_eq, cast_mulm]
  ring

/-- The truncated product. -/
noncomputable def F (n : ℕ) : ℤ[X] := ∏ k ∈ Icc 1 n, (1 - X ^ k) ^ 24

theorem cast_value (w T n : ℕ) :
    (pow24 T (loop w T n 1) : ZMod (2 ^ T))
      = (((F n).eval ((2 : ℤ) ^ w) : ℤ) : ZMod (2 ^ T)) := by
  rw [cast_pow24, cast_loop, Nat.cast_one, one_mul, ← prod_pow, F, eval_prod, Int.cast_prod]
  refine prod_congr rfl fun k _ => ?_
  simp only [eval_pow, eval_sub, eval_one, eval_X, Int.cast_pow, Int.cast_sub, Int.cast_one,
    Int.cast_ofNat]

/-! ### Coefficient bound -/

def Maj (p q : ℤ[X]) : Prop := ∀ i, |p.coeff i| ≤ q.coeff i

theorem Maj.one : Maj 1 1 := by
  intro i
  rw [coeff_one]
  split <;> simp

theorem Maj.mul {p q r s : ℤ[X]} (h₁ : Maj p q) (h₂ : Maj r s) : Maj (p * r) (q * s) := by
  intro i
  rw [coeff_mul, coeff_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [abs_mul]
  exact mul_le_mul (h₁ _) (h₂ _) (abs_nonneg _) ((abs_nonneg _).trans (h₁ _))

theorem Maj.pow {p q : ℤ[X]} (h : Maj p q) (n : ℕ) : Maj (p ^ n) (q ^ n) := by
  induction n with
  | zero => simpa using Maj.one
  | succ n ih => simpa [pow_succ] using ih.mul h

theorem Maj.prod {s : Finset ℕ} {p q : ℕ → ℤ[X]} (h : ∀ k ∈ s, Maj (p k) (q k)) :
    Maj (∏ k ∈ s, p k) (∏ k ∈ s, q k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Maj.one
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact (h a (mem_insert_self _ _)).mul (ih fun k hk => h k (mem_insert_of_mem hk))

theorem Maj.base (k : ℕ) : Maj (1 - X ^ k) (1 + X ^ k) := by
  intro i
  rw [coeff_sub, coeff_add]
  refine (abs_sub _ _).trans (add_le_add (Maj.one i) ?_)
  rw [coeff_X_pow]
  split <;> simp

noncomputable def G (n : ℕ) : ℤ[X] := ∏ k ∈ Icc 1 n, (1 + X ^ k) ^ 24

theorem maj_F (n : ℕ) : Maj (F n) (G n) := Maj.prod fun k _ => (Maj.base k).pow 24

theorem sum_half (n : ℕ) : ∑ k ∈ Icc 1 n, (1 / 2 : ℝ) ^ k = 1 - (1 / 2) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (Nat.le_add_left 1 n), ih, pow_succ]
    ring

theorem eval_G_le (n : ℕ) : ((G n).map (Int.castRingHom ℝ)).eval (1 / 2) ≤ 2 ^ 48 := by
  have h1 : ((G n).map (Int.castRingHom ℝ)).eval (1 / 2)
      = (∏ k ∈ Icc 1 n, (1 + (1 / 2 : ℝ) ^ k)) ^ 24 := by
    rw [G, Polynomial.map_prod, eval_prod, ← prod_pow]
    refine prod_congr rfl fun k _ => ?_
    simp
  have h2 : ∏ k ∈ Icc 1 n, (1 + (1 / 2 : ℝ) ^ k) ≤ 4 := by
    calc ∏ k ∈ Icc 1 n, (1 + (1 / 2 : ℝ) ^ k)
        ≤ ∏ k ∈ Icc 1 n, Real.exp ((1 / 2 : ℝ) ^ k) := by
          refine prod_le_prod (fun k _ => by positivity) fun k _ => ?_
          rw [add_comm]
          exact Real.add_one_le_exp _
      _ = Real.exp (∑ k ∈ Icc 1 n, (1 / 2 : ℝ) ^ k) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp 1 := by
          rw [Real.exp_le_exp, sum_half]
          have : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
          linarith
      _ ≤ 4 := by
          have := Real.exp_one_lt_d9
          linarith
  rw [h1]
  calc (∏ k ∈ Icc 1 n, (1 + (1 / 2 : ℝ) ^ k)) ^ 24 ≤ 4 ^ 24 :=
        pow_le_pow_left₀ (prod_nonneg fun k _ => by positivity) h2 24
    _ = 2 ^ 48 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]

theorem coeff_bound (n i : ℕ) : |(F n).coeff i| ≤ 2 ^ (i + 48) := by
  refine (maj_F n i).trans ?_
  have hnn : ∀ j, 0 ≤ (G n).coeff j := fun j => (abs_nonneg _).trans (maj_F n j)
  have h : ((G n).coeff i : ℝ) * (1 / 2) ^ i ≤ ((G n).map (Int.castRingHom ℝ)).eval (1 / 2) := by
    rw [eval_eq_sum_range' (n := (G n).natDegree + i + 1)
      (Nat.lt_succ_of_le (natDegree_map_le.trans (Nat.le_add_right _ _)))]
    have := single_le_sum (s := range ((G n).natDegree + i + 1))
      (f := fun j => ((G n).map (Int.castRingHom ℝ)).coeff j * (1 / 2 : ℝ) ^ j)
      (fun j _ => by
        rw [coeff_map]
        exact mul_nonneg (Int.cast_nonneg (hnn j)) (by positivity))
      (mem_range.2 (show i < (G n).natDegree + i + 1 by omega))
    simpa [coeff_map] using this
  have h' := h.trans (eval_G_le n)
  rw [div_pow, one_pow, mul_one_div, div_le_iff₀ (by positivity), ← pow_add, add_comm 48] at h'
  exact_mod_cast h'

/-! ### Reading off the digits -/

/-- Base `2^w` number with digits `d 0, …, d (n-1)`. -/
def num (w : ℕ) (d : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ range n, d i * (2 ^ w) ^ i

theorem num_lt (w : ℕ) (d : ℕ → ℕ) (n : ℕ) (h : ∀ i < n, d i < 2 ^ w) :
    num w d n < (2 ^ w) ^ n := by
  induction n with
  | zero => simp [num]
  | succ n ih =>
    have h1 := ih fun i hi => h i (by omega)
    have h2 : d n + 1 ≤ 2 ^ w := h n (by omega)
    unfold num at *
    rw [sum_range_succ]
    calc _ < (2 ^ w) ^ n + d n * (2 ^ w) ^ n := Nat.add_lt_add_right h1 _
      _ = (d n + 1) * (2 ^ w) ^ n := by ring
      _ ≤ 2 ^ w * (2 ^ w) ^ n := Nat.mul_le_mul_right _ h2
      _ = (2 ^ w) ^ (n + 1) := by rw [pow_succ']

theorem num_digit (w : ℕ) (d : ℕ → ℕ) (n m : ℕ) (hm : m < n) (h : ∀ i < n, d i < 2 ^ w) :
    num w d n / (2 ^ w) ^ m % 2 ^ w = d m := by
  obtain ⟨r, rfl⟩ : ∃ r, n = m + (r + 1) := ⟨n - m - 1, by omega⟩
  have hsplit : num w d (m + (r + 1)) =
      num w d m + (2 ^ w) ^ m * (d m + 2 ^ w * num w (fun i => d (m + 1 + i)) r) := by
    unfold num
    rw [sum_range_add, sum_range_succ']
    have : ∑ k ∈ range r, d (m + (k + 1)) * (2 ^ w) ^ (m + (k + 1))
        = (2 ^ w) ^ m * (2 ^ w * ∑ i ∈ range r, d (m + 1 + i) * (2 ^ w) ^ i) := by
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [show m + (k + 1) = m + 1 + k by omega, pow_add, pow_succ]
      ring
    rw [this, add_zero]
    ring
  have hlt := num_lt w d m fun i hi => h i (by omega)
  have hpos : 0 < (2 ^ w) ^ m := pow_pos (Nat.two_pow_pos w) m
  rw [hsplit, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlt, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h m (by omega))]

theorem offs_eq (w n : ℕ) : offs w n = num w (fun _ => 2 ^ (w - 1)) n := by
  induction n with
  | zero => simp [offs, num]
  | succ n ih =>
    rw [offs, force_eq, ih, num, num, sum_range_succ, Nat.one_shiftLeft, pow_add, pow_mul,
      mul_comm ((2 ^ w) ^ n)]

/-- The shifted digits. -/
noncomputable def dig (w L i : ℕ) : ℕ := ((F L).coeff i + 2 ^ (w - 1)).toNat

theorem dig_spec (w L i : ℕ) (hw : L + 49 ≤ w) (hi : i < L) :
    (dig w L i : ℤ) = (F L).coeff i + 2 ^ (w - 1) ∧ dig w L i < 2 ^ w := by
  have hb := coeff_bound L i
  have h1 : (2 : ℤ) ^ (i + 48) < 2 ^ (w - 1) :=
    pow_lt_pow_right₀ (by norm_num) (by omega)
  have h2 : (2 : ℤ) ^ w = 2 ^ (w - 1) + 2 ^ (w - 1) := by
    rw [← two_mul, ← pow_succ', Nat.sub_add_cancel (show 1 ≤ w by omega)]
  have h3 := abs_lt.1 (lt_of_le_of_lt hb h1)
  have h4 : (dig w L i : ℤ) = (F L).coeff i + 2 ^ (w - 1) :=
    Int.toNat_of_nonneg (by linarith [h3.1])
  refine ⟨h4, ?_⟩
  have : (dig w L i : ℤ) < 2 ^ w := by
    rw [h4, h2]
    linarith [h3.2]
  exact_mod_cast this

theorem zmod_B_L (w L T : ℕ) (hT : w * L = T) : ((2 : ZMod (2 ^ T)) ^ w) ^ L = 0 := by
  rw [← pow_mul, hT]
  exact_mod_cast ZMod.natCast_self (2 ^ T)

theorem eval_zmod (w L T : ℕ) (hT : w * L = T) (p : ℤ[X]) :
    ((p.eval ((2 : ℤ) ^ w) : ℤ) : ZMod (2 ^ T))
      = ∑ i ∈ range L, (p.coeff i : ZMod (2 ^ T)) * ((2 : ZMod (2 ^ T)) ^ w) ^ i := by
  rw [eval_eq_sum_range' (n := L + (p.natDegree + 1)) (by omega), sum_range_add, Int.cast_add,
    Int.cast_sum, Int.cast_sum]
  have : ∑ x ∈ range (p.natDegree + 1),
      ((p.coeff (L + x) * ((2 : ℤ) ^ w) ^ (L + x) : ℤ) : ZMod (2 ^ T)) = 0 := by
    refine sum_eq_zero fun x _ => ?_
    rw [Int.cast_mul, Int.cast_pow, Int.cast_pow, Int.cast_ofNat, pow_add _ L, zmod_B_L w L T hT,
      zero_mul, mul_zero]
  rw [this, add_zero]
  refine sum_congr rfl fun x _ => ?_
  rw [Int.cast_mul, Int.cast_pow, Int.cast_pow, Int.cast_ofNat]

theorem U_eq (w L T : ℕ) (hT : w * L = T) (hw : L + 49 ≤ w) :
    U w L T = num w (dig w L) L := by
  have hlt : num w (dig w L) L < 2 ^ T := by
    rw [← hT, pow_mul]
    exact num_lt _ _ _ fun i hi => (dig_spec w L i hw hi).2
  have hU : U w L T = (pow24 T (loop w T L 1) + offs w L) % 2 ^ T := by
    unfold U
    rw [force_eq, and_mask]
  have hc : (U w L T : ZMod (2 ^ T)) = (num w (dig w L) L : ZMod (2 ^ T)) := by
    rw [hU, cast_mod, Nat.cast_add, cast_value, eval_zmod w L T hT, offs_eq, num, num,
      Nat.cast_sum, Nat.cast_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have h := congrArg (fun z : ℤ => (z : ZMod (2 ^ T))) (dig_spec w L i hw (mem_range.1 hi)).1
    simp only [Int.cast_natCast, Int.cast_add, Int.cast_pow, Int.cast_ofNat] at h
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [h]
    ring
  rw [ZMod.natCast_eq_natCast_iff] at hc
  have hUlt : U w L T < 2 ^ T := by
    rw [hU]
    exact Nat.mod_lt _ (Nat.two_pow_pos T)
  exact Nat.ModEq.eq_of_lt_of_lt hc hUlt hlt

theorem checkAll_spec (w u n : ℕ) (h : checkAll w u n = true) :
    ∀ m < n, (u >>> (w * m)) &&& (2 ^ w - 1) ≠ 2 ^ (w - 1) := by
  induction n with
  | zero => intro m hm; omega
  | succ n ih =>
    rw [checkAll, Bool.and_eq_true] at h
    intro m hm
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
    · exact ih h.2 m hm
    · intro e
      have h1 := h.1
      rw [e, Nat.beq_refl] at h1
      exact Bool.false_ne_true h1

theorem coeff_ne (w L T : ℕ) (hT : w * L = T) (hw : L + 49 ≤ w) (hc : check w L T = true)
    (m : ℕ) (hm : m < L) : (F L).coeff m ≠ 0 := by
  intro h0
  unfold check at hc
  rw [force_eq] at hc
  apply checkAll_spec w (U w L T) L hc m hm
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, pow_mul, U_eq w L T hT hw,
    num_digit w (dig w L) L m hm fun i hi => (dig_spec w L i hw hi).2]
  have := (dig_spec w L m hw hm).1
  rw [h0, zero_add] at this
  exact_mod_cast this

/-! ### Stability of low coefficients -/

theorem X_pow_dvd_tail (n d : ℕ) :
    (X : ℤ[X]) ^ (n + 1) ∣ (∏ k ∈ Ico (n + 1) (n + 1 + d), (1 - X ^ k) ^ 24) - 1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show n + 1 + (d + 1) = (n + 1 + d) + 1 by omega,
      prod_Ico_succ_top (Nat.le_add_right _ _)]
    have h1 : (X : ℤ[X]) ^ (n + 1) ∣ (1 - X ^ (n + 1 + d)) ^ 24 - 1 := by
      have h2 : (1 - X ^ (n + 1 + d) : ℤ[X]) - 1 ∣ (1 - X ^ (n + 1 + d)) ^ 24 - 1 ^ 24 :=
        sub_dvd_pow_sub_pow _ _ 24
      rw [one_pow] at h2
      refine dvd_trans ?_ h2
      rw [sub_sub_cancel_left, dvd_neg]
      exact pow_dvd_pow X (Nat.le_add_right _ _)
    have := dvd_add (dvd_mul_of_dvd_left ih ((1 - X ^ (n + 1 + d) : ℤ[X]) ^ 24)) h1
    convert this using 1
    ring

theorem coeff_stable (n N i : ℕ) (hn : n ≤ N) (hi : i ≤ n) : (F N).coeff i = (F n).coeff i := by
  have hsplit : F N = F n * ∏ k ∈ Ico (n + 1) (n + 1 + (N - n)), (1 - X ^ k) ^ 24 := by
    unfold F
    rw [show n + 1 + (N - n) = N + 1 by omega, ← Ico_add_one_right_eq_Icc,
      ← Ico_add_one_right_eq_Icc, prod_Ico_consecutive _ (by omega) (by omega)]
  have hd : (X : ℤ[X]) ^ (n + 1) ∣ F N - F n := by
    rw [hsplit, ← mul_sub_one]
    exact dvd_mul_of_dvd_right (X_pow_dvd_tail n (N - n)) _
  have := X_pow_dvd_iff.1 hd i (by omega)
  rw [coeff_sub, sub_eq_zero] at this
  exact this

end OMA.A181104Step

theorem OMA.solution : OMA.R_oeis_a181104_R1.H1 := by
  intro n h1 h2
  have h := OMA.A181104Step.coeff_ne 1100 1000 1100000 (by norm_num) (by norm_num)
    OMA.A181104Step.check_true (n - 1) (by omega)
  rw [OMA.A181104Step.coeff_stable n 1000 (n - 1) h2 (by omega)] at h
  exact h

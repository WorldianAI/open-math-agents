import OMAReductions.R_oeis_a233390_R1
import Mathlib

/-!
# oeis-a233390.R1.H1: for every `1 < n ≤ 1000` some `2^k - 1 + q(n-k)` is prime

The values `q(0), …, q(1000)` are tied to `Nat.Partition.distincts` through the generating
function `∏ (1 + X^(i+1))`: that product is evaluated at `X = 2^132` (modulo `2^(132*1001)`)
by shifts and additions, and the digits are compared with a literal table; the bound
`q(s) < 2^132` for `s ≤ 1000` rules out carries. For every `n` the data gives a witness `k`
and a Lucas (Pratt-style) primality certificate for `2^k - 1 + q(n-k)`.
A certificate `.mk n a small big` is checked by `lucas_primality` with base `a`, using the
prime divisors of `n - 1` (small ones by trial division, big ones by nested certificates);
`a = 0` means that `n` itself is checked by trial division.
All finite checks are done by `decide +kernel`.
-/

namespace OMA.A233390Step

open OMA.S_oeis_a233390
open Polynomial

/-- Trial division from `d` up to the square root: no divisor found. -/
def noDiv (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if n < d * d then true else if n % d = 0 then false else noDiv n f (d + 1)

lemma noDiv_sound (n : ℕ) : ∀ f d, noDiv n f d = true →
    ∀ m, d ≤ m → m * m ≤ n → ¬ m ∣ n := by
  intro f
  induction f with
  | zero => intro d h; simp [noDiv] at h
  | succ f ih =>
    intro d h m hdm hm hdvd
    rw [noDiv] at h
    split at h
    · rename_i hlt
      have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · split at h
      · simp at h
      · rename_i hmod
        rcases Nat.eq_or_lt_of_le hdm with rfl | hlt
        · exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
        · exact ih (d + 1) h m hlt hm hdvd

def isPrimeB (n : ℕ) : Bool := decide (2 ≤ n) && noDiv n n 2

lemma isPrimeB_sound {n : ℕ} (h : isPrimeB n = true) : n.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [Nat.prime_def_le_sqrt]
  exact ⟨h.1, fun m h2 hs => noDiv_sound n n 2 h.2 m h2 (Nat.le_sqrt.mp hs)⟩

/-- Modular exponentiation by repeated squaring, with fuel. -/
def powMod (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % m
  | f + 1, b, e =>
    if e = 0 then 1 % m
    else if e % 2 = 0 then powMod m f (b * b % m) (e / 2)
    else b * powMod m f (b * b % m) (e / 2) % m

lemma powMod_lt (m : ℕ) (hm : 0 < m) : ∀ f b e, powMod m f b e < m := by
  intro f
  induction f with
  | zero => intro b e; exact Nat.mod_lt _ hm
  | succ f ih =>
    intro b e
    rw [powMod]
    split
    · exact Nat.mod_lt _ hm
    · split
      · exact ih _ _
      · exact Nat.mod_lt _ hm

def powOne (m a e : ℕ) : Bool := Nat.beq (powMod m 256 a e) 1

lemma powMod_cast (m : ℕ) : ∀ f b e, e < 2 ^ f → (powMod m f b e : ZMod m) = (b : ZMod m) ^ e := by
  intro f
  induction f with
  | zero =>
    intro b e he
    have : e = 0 := by simpa using he
    subst this
    simp [powMod, ZMod.natCast_mod]
  | succ f ih =>
    intro b e he
    have h2 : e / 2 < 2 ^ f := by rw [pow_succ] at he; omega
    rw [powMod]
    split
    · rename_i h0; subst h0; simp [ZMod.natCast_mod]
    · split
      · rename_i hm
        rw [ih _ _ h2, ZMod.natCast_mod, Nat.cast_mul, ← pow_two, ← pow_mul]
        congr 1; omega
      · rename_i hm
        rw [ZMod.natCast_mod, Nat.cast_mul, ih _ _ h2, ZMod.natCast_mod, Nat.cast_mul,
          ← pow_two, ← pow_mul, ← pow_succ']
        congr 1; omega

/-- Remove all factors `q` from `m` (with fuel). -/
def strip (q : ℕ) : ℕ → ℕ → ℕ
  | 0, m => m
  | f + 1, m => if m % q = 0 then strip q f (m / q) else m

def stripAll : List ℕ → ℕ → ℕ
  | [], m => m
  | q :: t, m => stripAll t (strip q 256 m)

lemma prime_dvd_strip {r q : ℕ} (hr : r.Prime) (hq : q.Prime) :
    ∀ f m, r ∣ m → r = q ∨ r ∣ strip q f m := by
  intro f
  induction f with
  | zero => intro m h; exact Or.inr h
  | succ f ih =>
    intro m h
    rw [strip]
    split
    · rename_i hm
      have e : q * (m / q) = m := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hm)
      rw [← e] at h
      rcases (Nat.Prime.dvd_mul hr).mp h with h | h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr hq).mp h)
      · exact ih _ h
    · exact Or.inr h

lemma prime_dvd_stripAll {r : ℕ} (hr : r.Prime) : ∀ (L : List ℕ), (∀ q ∈ L, q.Prime) →
    ∀ m, r ∣ m → r ∈ L ∨ r ∣ stripAll L m := by
  intro L
  induction L with
  | nil => intro _ m h; exact Or.inr h
  | cons q t ih =>
    intro hL m h
    rcases prime_dvd_strip hr (hL q (by simp)) 256 m h with h1 | h1
    · exact Or.inl (by simp [h1])
    · rcases ih (fun x hx => hL x (by simp [hx])) _ h1 with h2 | h2
      · exact Or.inl (by simp [h2])
      · exact Or.inr h2

/-- Lucas test for `n` with base `a` and the list `L` of primes dividing `n - 1`. -/
def lucasB (n a : ℕ) (L : List ℕ) : Bool :=
  decide (2 ≤ n) && decide (n - 1 < 2 ^ 256) && powOne n a (n - 1) &&
    Nat.beq (stripAll L (n - 1)) 1 && L.all (fun q => !powOne n a ((n - 1) / q))

lemma lucasB_sound {n a : ℕ} {L : List ℕ} (hL : ∀ q ∈ L, q.Prime) (h : lucasB n a L = true) :
    n.Prime := by
  simp only [lucasB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h2, h256⟩, h1⟩, hs⟩, hall⟩ := h
  have : Fact (1 < n) := ⟨h2⟩
  have key : ∀ e, e < 2 ^ 256 → (powOne n a e = true ↔ (a : ZMod n) ^ e = 1) := by
    intro e he
    rw [← powMod_cast n 256 a e he]
    unfold powOne
    constructor
    · intro h
      rw [Nat.eq_of_beq_eq_true h, Nat.cast_one]
    · intro h
      have hlt : powMod n 256 a e < n := powMod_lt n (by omega) 256 a e
      have := congrArg ZMod.val h
      rw [ZMod.val_natCast, ZMod.val_one, Nat.mod_eq_of_lt hlt] at this
      rw [this]; rfl
  refine lucas_primality n (a : ZMod n) ((key _ h256).mp h1) ?_
  intro r hr hdvd hcon
  rcases prime_dvd_stripAll hr L hL _ hdvd with hm | hm
  · have := List.all_eq_true.mp hall r hm
    rw [(key _ (lt_of_le_of_lt (Nat.div_le_self _ _) h256)).mpr hcon] at this
    simp at this
  · rw [Nat.eq_of_beq_eq_true hs] at hm
    exact hr.not_dvd_one hm

inductive Cert : Type
  | mk (n a : ℕ) (small : List ℕ) (big : List Cert)

def Cert.val : Cert → ℕ
  | .mk n _ _ _ => n

mutual
def Cert.check : Cert → Bool
  | .mk n a s b =>
    if a = 0 then isPrimeB n
    else s.all isPrimeB && Cert.checkList b && lucasB n a (s ++ b.map Cert.val)
def Cert.checkList : List Cert → Bool
  | [] => true
  | c :: t => Cert.check c && Cert.checkList t
end

mutual
theorem Cert.sound : ∀ c : Cert, c.check = true → c.val.Prime
  | .mk n a s b, h => by
    rw [Cert.check] at h
    show n.Prime
    split at h
    · exact isPrimeB_sound h
    · simp only [Bool.and_eq_true] at h
      obtain ⟨⟨hs, hb⟩, hl⟩ := h
      refine lucasB_sound ?_ hl
      intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact isPrimeB_sound (List.all_eq_true.mp hs q hq)
      · exact Cert.soundList b hb q hq
theorem Cert.soundList : ∀ l : List Cert, Cert.checkList l = true →
    ∀ q ∈ l.map Cert.val, q.Prime
  | [], _ => by simp
  | c :: t, h => by
    rw [Cert.checkList, Bool.and_eq_true] at h
    intro q hq
    rw [List.map_cons, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact Cert.sound c h.1
    · exact Cert.soundList t h.2 q hq
end

def isCert (c : Cert) (m : ℕ) : Bool := Nat.beq c.val m && c.check

lemma isCert_sound {c : Cert} {m : ℕ} (h : isCert c m = true) : m.Prime := by
  rw [isCert, Bool.and_eq_true] at h
  rw [← Nat.eq_of_beq_eq_true h.1]
  exact c.sound h.2

/-- The truncated generating function of partitions into distinct parts. -/
noncomputable def P (N : ℕ) : ℕ[X] := ∏ i ∈ Finset.range N, (1 + X ^ (i + 1))

/-- One factor `1 + X^(i+1)` at `X = 2^132`, keeping the digits `0, …, 1000`. -/
def stepT (i t : ℕ) : ℕ := (t + t <<< (132 * (i + 1))) % 2 ^ (132 * 1001)

/-- Apply `f` factors, forcing each intermediate value. -/
def table : ℕ → ℕ → ℕ → ℕ
  | 0, _, t => t
  | f + 1, i, t =>
    match stepT i t with
    | 0 => table f (i + 1) 0
    | s + 1 => table f (i + 1) (s + 1)

lemma table_succ (f i t : ℕ) : table (f + 1) i t = table f (i + 1) (stepT i t) := by
  rw [table]
  cases stepT i t <;> rfl

lemma stepT_eval (i : ℕ) :
    stepT i ((P i).eval (2 ^ 132) % 2 ^ (132 * 1001))
      = (P (i + 1)).eval (2 ^ 132) % 2 ^ (132 * 1001) := by
  have h : (P (i + 1)).eval (2 ^ 132)
      = (P i).eval (2 ^ 132) + (P i).eval (2 ^ 132) * 2 ^ (132 * (i + 1)) := by
    rw [P, Finset.prod_range_succ, ← P, eval_mul, eval_add, eval_one, eval_pow, eval_X,
      ← pow_mul, mul_add, mul_one]
  rw [h, stepT, Nat.shiftLeft_eq]
  generalize (P i).eval (2 ^ 132) = e
  generalize 2 ^ (132 * (i + 1)) = c
  generalize 2 ^ (132 * 1001) = M
  rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mul_mod, ← Nat.add_mod]

lemma table_eval : ∀ f i, table f i ((P i).eval (2 ^ 132) % 2 ^ (132 * 1001))
    = (P (i + f)).eval (2 ^ 132) % 2 ^ (132 * 1001) := by
  intro f
  induction f with
  | zero => intro i; rfl
  | succ f ih =>
    intro i
    rw [table_succ, stepT_eval, ih, Nat.add_right_comm, Nat.add_assoc]

lemma table_zero (w : ℕ) (hw : 0 < w) (e : w = 132 * 1001) :
    (P 0).eval (2 ^ 132) % 2 ^ (132 * 1001) = 1 := by
  rw [P, Finset.prod_range_zero, eval_one, ← e]
  exact Nat.mod_eq_of_lt (Nat.one_lt_two_pow hw.ne')

lemma table_all (N : ℕ) : table N 0 1 = (P N).eval (2 ^ 132) % 2 ^ (132 * 1001) := by
  have := table_eval N 0
  rw [table_zero _ (by norm_num) rfl, Nat.zero_add] at this
  exact this

/-- Digits of `p(b)` in base `b` are the coefficients, as long as the lower ones are `< b`. -/
lemma eval_digit (b : ℕ) (hb : 0 < b) : ∀ (s : ℕ) (p : ℕ[X]), (∀ t ≤ s, p.coeff t < b) →
    p.eval b / b ^ s % b = p.coeff s := by
  have key : ∀ p : ℕ[X], p.eval b = b * p.divX.eval b + p.coeff 0 := by
    intro p
    conv_lhs => rw [← X_mul_divX_add p]
    rw [eval_add, eval_mul, eval_X, eval_C]
  intro s
  induction s with
  | zero =>
    intro p h
    rw [pow_zero, Nat.div_one, key, Nat.mul_add_mod, Nat.mod_eq_of_lt (h 0 le_rfl)]
  | succ s ih =>
    intro p h
    have h1 : p.eval b / b = p.divX.eval b := by
      rw [key, Nat.mul_add_div hb, Nat.div_eq_of_lt (h 0 (Nat.zero_le _)), add_zero]
    rw [pow_succ', ← Nat.div_div_eq_div_mul, h1, ih p.divX, coeff_divX]
    intro t ht
    rw [coeff_divX]
    exact h (t + 1) (by omega)

lemma coeff_P_lt (N s : ℕ) (hs : s ≤ 1000) : (P N).coeff s < 2 ^ 132 := by
  set x : ℝ := 15 / 16 with hx
  have hx0 : 0 ≤ x := by norm_num [hx]
  have h1 : ((P N).coeff s : ℝ) * x ^ s ≤ ∏ i ∈ Finset.range N, (1 + x ^ (i + 1)) := by
    have e : ∏ i ∈ Finset.range N, (1 + x ^ (i + 1))
        = ((P N).map (Nat.castRingHom ℝ)).eval x := by
      simp [P, Polynomial.map_prod, eval_prod]
    have key : ∀ Q : ℝ[X], (∀ i, 0 ≤ Q.coeff i) → Q.coeff s * x ^ s ≤ Q.eval x := by
      intro Q hQ
      rw [eval_eq_sum_range' (n := max (Q.natDegree + 1) (s + 1)) (by omega)]
      exact Finset.single_le_sum (f := fun i => Q.coeff i * x ^ i)
        (fun i _ => mul_nonneg (hQ i) (pow_nonneg hx0 _))
        (Finset.mem_range.mpr (by omega))
    have c : ∀ i, ((P N).map (Nat.castRingHom ℝ)).coeff i = ((P N).coeff i : ℝ) := by
      intro i; rw [coeff_map, eq_natCast]
    rw [e, ← c s]
    exact key _ (fun i => by rw [c]; exact Nat.cast_nonneg _)
  have h2 : ∏ i ∈ Finset.range N, (1 + x ^ (i + 1)) ≤ Real.exp 15 := by
    have a : ∏ i ∈ Finset.range N, (1 + x ^ (i + 1))
        ≤ ∏ i ∈ Finset.range N, Real.exp (x ^ (i + 1)) := by
      refine Finset.prod_le_prod (fun i _ => by positivity) (fun i _ => ?_)
      rw [add_comm]; exact Real.add_one_le_exp _
    refine a.trans ?_
    rw [← Real.exp_sum, Real.exp_le_exp]
    have g : ∀ n, ∑ i ∈ Finset.range n, x ^ (i + 1) = 15 - 15 * x ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ, hx]; ring
    rw [g]
    have := pow_nonneg hx0 N
    linarith
  have h3 : (1 : ℝ) ≤ x ^ s * Real.exp 67 := by
    have a : (1 : ℝ) ≤ x * Real.exp (1 / 15) := by
      have := Real.add_one_le_exp (1 / 15 : ℝ)
      calc (1 : ℝ) = x * (1 / 15 + 1) := by norm_num [hx]
        _ ≤ x * Real.exp (1 / 15) := mul_le_mul_of_nonneg_left this hx0
    have b : (1 : ℝ) ≤ (x * Real.exp (1 / 15)) ^ s := one_le_pow₀ a
    rw [mul_pow, ← Real.exp_nat_mul] at b
    refine b.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg hx0 _))
    have : (s : ℝ) ≤ 1000 := by exact_mod_cast hs
    linarith
  have h4 : ((P N).coeff s : ℝ) ≤ Real.exp 82 := by
    calc ((P N).coeff s : ℝ) = ((P N).coeff s : ℝ) * 1 := (mul_one _).symm
      _ ≤ ((P N).coeff s : ℝ) * (x ^ s * Real.exp 67) :=
        mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
      _ = ((P N).coeff s : ℝ) * x ^ s * Real.exp 67 := by ring
      _ ≤ Real.exp 15 * Real.exp 67 :=
        mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_pos _).le
      _ = Real.exp 82 := by rw [← Real.exp_add]; norm_num
  have h5 : Real.exp 82 < 2 ^ 132 := by
    have a : Real.exp 82 = Real.exp 1 ^ 82 := by
      rw [← Real.exp_nat_mul]; norm_num
    have b : Real.exp 1 ^ 82 ≤ 3 ^ 82 :=
      pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le 82
    rw [a]
    exact lt_of_le_of_lt b (by norm_num)
  exact_mod_cast lt_of_le_of_lt h4 h5

open scoped PowerSeries.WithPiTopology in
lemma card_distincts_eq (N m : ℕ) (hm : m ≤ N) :
    (Nat.Partition.distincts m).card = (P N).coeff m := by
  have h := (Nat.Partition.hasProd_powerSeriesMk_card_countRestricted ℕ (m := 2)
    (by norm_num)).tendsto_prod_nat
  rw [PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto] at h
  have h := h m
  have e : ∀ M, PowerSeries.coeff m (∏ i ∈ Finset.range M,
      ∑ j ∈ Finset.range 2, (PowerSeries.X : PowerSeries ℕ) ^ ((i + 1) * j)) = (P M).coeff m := by
    intro M
    have : ∏ i ∈ Finset.range M,
        ∑ j ∈ Finset.range 2, (PowerSeries.X : PowerSeries ℕ) ^ ((i + 1) * j)
          = ((P M : ℕ[X]) : PowerSeries ℕ) := by
      rw [P, ← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      simp [Finset.sum_range_succ]
    rw [this, Polynomial.coeff_coe]
  simp only [e, PowerSeries.coeff_mk, Nat.cast_id] at h
  have stable : ∀ M, N ≤ M → (P M).coeff m = (P N).coeff m := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => rfl
    | succ M hM ih =>
      rw [P, Finset.prod_range_succ, ← P, mul_add, mul_one, coeff_add, coeff_mul_X_pow',
        if_neg (by omega), add_zero, ih]
  have h' : Filter.Tendsto (fun _ : ℕ => (P N).coeff m) Filter.atTop
      (nhds (Nat.Partition.countRestricted m 2).card) :=
    h.congr' (Filter.eventually_atTop.mpr ⟨N, stable⟩)
  rw [← Nat.Partition.countRestricted_two]
  exact tendsto_nhds_unique h' tendsto_const_nhds

def encode (L : List ℕ) : ℕ := L.foldr (fun v a => v + a <<< 132) 0

lemma encode_digit : ∀ (L : List ℕ), (∀ v ∈ L, v < 2 ^ 132) → ∀ s,
    encode L / 2 ^ (132 * s) % 2 ^ 132 = L.getD s 0 := by
  intro L
  induction L with
  | nil =>
    intro _ s
    rw [show encode [] = 0 from rfl, Nat.zero_div, Nat.zero_mod]
    rfl
  | cons v t ih =>
    intro h s
    have hv : v < 2 ^ 132 := h v (by simp)
    have e : encode (v :: t) = v + 2 ^ 132 * encode t := by
      rw [show encode (v :: t) = v + encode t <<< 132 from rfl, Nat.shiftLeft_eq, Nat.mul_comm]
    cases s with
    | zero =>
      rw [Nat.mul_zero, pow_zero, Nat.div_one, e, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hv]
      rfl
    | succ s =>
      have d : encode (v :: t) / 2 ^ 132 = encode t := by
        rw [e, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hv, Nat.zero_add]
      rw [Nat.mul_succ, Nat.add_comm, pow_add, ← Nat.div_div_eq_div_mul, d,
        ih (fun x hx => h x (by simp [hx]))]
      rfl

/-- The mod by `2^(132*1001)` does not change the digits `0, …, 1000`. -/
lemma mod_digit (a s w n : ℕ) (hs : s < n) :
    a % 2 ^ (w * n) / 2 ^ (w * s) % 2 ^ w = a / 2 ^ (w * s) % 2 ^ w := by
  have h : w * s + w ≤ w * n := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hs
  have e : 2 ^ (w * n) = 2 ^ (w * s) * 2 ^ (w * n - w * s) := by
    rw [← pow_add]; congr 1; omega
  rw [e, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd]
  exact pow_dvd_pow 2 (by omega)

/-- `q(0), …, q(1000)`. -/
def V : List ℕ := [
  1, 1, 1, 2, 2, 3, 4, 5, 6, 8, 10, 12, 15, 18, 22, 27, 32, 38, 46, 54, 64, 76, 89, 104, 122,
  142, 165, 192, 222, 256, 296, 340, 390, 448, 512, 585, 668, 760, 864, 982, 1113, 1260, 1426,
  1610, 1816, 2048, 2304, 2590, 2910, 3264, 3658, 4097, 4582, 5120, 5718, 6378, 7108, 7917, 8808,
  9792, 10880, 12076, 13394, 14848, 16444, 18200, 20132, 22250, 24576, 27130, 29927, 32992,
  36352, 40026, 44046, 48446, 53250, 58499, 64234, 70488, 77312, 84756, 92864, 101698, 111322,
  121792, 133184, 145578, 159046, 173682, 189586, 206848, 225585, 245920, 267968, 291874, 317788,
  345856, 376256, 409174, 444793, 483330, 525016, 570078, 618784, 671418, 728260, 789640, 855906,
  927406, 1004544, 1087744, 1177438, 1274118, 1378304, 1490528, 1611388, 1741521, 1881578,
  2032290, 2194432, 2368800, 2556284, 2757826, 2974400, 3207086, 3457027, 3725410, 4013544,
  4322816, 4654670, 5010688, 5392550, 5802008, 6240974, 6711480, 7215644, 7755776, 8334326,
  8953856, 9617150, 10327156, 11086968, 11899934, 12769602, 13699699, 14694244, 15757502,
  16893952, 18108418, 19406016, 20792120, 22272512, 23853318, 25540982, 27342421, 29264960,
  31316314, 33504746, 35839008, 38328320, 40982540, 43812110, 46828032, 50042056, 53466624,
  57114844, 61000704, 65139008, 69545358, 74236384, 79229676, 84543782, 90198446, 96214550,
  102614114, 109420549, 116658616, 124354422, 132535702, 141231780, 150473568, 160293888,
  170727424, 181810744, 193582642, 206084096, 219358315, 233451098, 248410816, 264288462,
  281138048, 299016608, 317984256, 338104630, 359444904, 382075868, 406072422, 431513602,
  458482688, 487067746, 517361670, 549462336, 583473184, 619503296, 657667584, 698087424,
  740890786, 786212446, 834194700, 884987529, 938748852, 995645336, 1055852590, 1119555488,
  1186949056, 1258238720, 1333640710, 1413383026, 1497705768, 1586861606, 1681116852, 1780751883,
  1886061684, 1997357056, 2114965120, 2239229960, 2370513986, 2509198528, 2655684608, 2810394454,
  2973772212, 3146284870, 3328423936, 3520706304, 3723675326, 3937902688, 4163989458, 4402567324,
  4654300706, 4919887992, 5200062976, 5495597248, 5807301632, 6136027874, 6482671322, 6848172604,
  7233519619, 7639750522, 8067955712, 8519280128, 8994926602, 9496158208, 10024300890,
  10580747264, 11166959338, 11784471548, 12434895064, 13119920928, 13841323582, 14600965705,
  15400801856, 16242882560, 17129359744, 18062490974, 19044644146, 20078303620, 21166075136,
  22310691192, 23515017984, 24782061070, 26114971540, 27517053882, 28991772486, 30542758738,
  32173819904, 33888946600, 35692320960, 37588326642, 39581557440, 41676826624, 43879178240,
  46193897032, 48626519094, 51182844672, 53868949522, 56691197084, 59656252987, 62771098024,
  66043042088, 69479740554, 73089209120, 76879839744, 80860419136, 85040145750, 89428647940,
  94036004868, 98872765938, 103949971456, 109279176298, 114872472064, 120742510607, 126902530816,
  133366383848, 140148559930, 147264218618, 154729217536, 162560142890, 170774343642,
  179389964242, 188425979304, 197902232212, 207839472390, 218259394656, 229184682870,
  240639052286, 252647294208, 265235325352, 278430235904, 292260340224, 306755232574,
  321945841664, 337864488192, 354544947722, 372022512608, 390334057172, 409518108690,
  429614917632, 450666531450, 472716874732, 495811828759, 519999315040, 545329385792,
  571854313990, 599628687918, 628709513216, 659156314788, 691031243770, 724399192576,
  759327910200, 795888123110, 834153664940, 874201606890, 916112394270, 959969992704,
  1005862035461, 1053879977632, 1104119260918, 1156679479970, 1211664556454, 1269182924648,
  1329347719190, 1392276971520, 1458093818816, 1526926715868, 1598909656578, 1674182409148,
  1752890755072, 1835186738752, 1921228932216, 2011182704478, 2105220502772, 2203522150410,
  2306275150210, 2413675001278, 2525925533946, 2643239251488, 2765837686784, 2893951778822,
  3027822257408, 3167700044480, 3313846677248, 3466534741118, 3626048321048, 3792683476992,
  3966748730794, 4148565573659, 4338469000206, 4536808055808, 4743946406976, 4960262940968,
  5186152380864, 5422025926436, 5668311927092, 5925456572864, 6193924614094, 6474200116480,
  6766787237064, 7072211032064, 7391018303854, 7723778471936, 8071084479444, 8433553742947,
  8811829129614, 9206579974150, 9618503143424, 10048324132444, 10496798204736, 10964711585280,
  11452882689344, 11962163400706, 12493440408000, 13047636581998, 13625712407808, 14228667481438,
  14857542052794, 15513418629884, 16197423654282, 16910729229128, 17654554915430, 18430169607104,
  19238893465516, 20082099930208, 20961217816576, 21877733480960, 22833193070488, 23829204869148,
  24867441720078, 25949643542056, 27077619952640, 28253252977152, 29478499862528, 30755396009352,
  32086058000384, 33472686745954, 34917570760097, 36423089545254, 37991717107136, 39626025614146,
  41328689179000, 43102487785006, 44950311372460, 46875164062334, 48880168540672, 50968570620480,
  53143743957460, 55409194944512, 57768567802880, 60225649845546, 62784376939520, 65448839185792,
  68223286792200, 71112136167457, 74119976256080, 77251575089318, 80511886581728, 83906057594564,
  87439435240798, 91117574462854, 94946245905984, 98931444061528, 103079395713070,
  107396568710144, 111889681043072, 116565710254336, 121431903212544, 126495786222432,
  131765175508648, 137248188100782, 142953253093376, 148889123320640, 155064887475476,
  161489982646592, 168174207315550, 175127734845952, 182361127438194, 189885350594524,
  197711788129024, 205852257695744, 214319026883034, 223124829910884, 232282884904960,
  241806911798586, 251711150901902, 262010382112696, 272719944823232, 283855758565430,
  295434344369603, 307472846894368, 319989057373738, 333001437357056, 346529143303468,
  360592052080640, 375210787343946, 390406746862530, 406202130845496, 422619971245764,
  439684162112802, 457419491051264, 475851671764998, 495007377762304, 514914277284172,
  535601069436938, 557097521610170, 579434508247040, 602644050950309, 626759360010788,
  651814877431176, 677846321430326, 704890732521792, 732986521245024, 762173517537344,
  792493021847638, 823987858076150, 856702428332358, 890682769618944, 925976612533600,
  962633441984512, 1000704560035328, 1040243150979584, 1081304348644370, 1123945306048160,
  1168225267521350, 1214205643293832, 1261950086684682, 1311524574011392, 1362997487228740,
  1416439699443142, 1471924663429482, 1529528503167446, 1589330108554312, 1651411233432320,
  1715856596955136, 1782753988462274, 1852194376012286, 1924272018606886, 1999084582288680,
  2076733260276736, 2157322897180672, 2240962117491470, 2327763458527114, 2417843507884236,
  2511323045610351, 2608327191289920, 2708985556107624, 2813432400120490, 2921806794949600,
  3034252791967794, 3150919596233664, 3271961746402048, 3397539300701248, 3527818029248524,
  3662969612954798, 3803171849124234, 3948608864043776, 4099471332835560, 4255956706695932,
  4418269447841280, 4586621272457656, 4761231401798354, 4942326821776384, 5130142551375961,
  5324921920049402, 5526916854475456, 5736388175033294, 5953605902182496, 6178849573157632,
  6412408569364172, 6654582454692416, 6905681325194186, 7166026170543674, 7435949247529300,
  7715794466060288, 8005917788147074, 8306687640136410, 8618485338726400, 8941705531262976,
  9276756650635608, 9624061385342750, 9984057165275480, 10357196663576906, 10743948315198452,
  11144796852752066, 11560243860059904, 11990808344078336, 12437027325849664, 12899456450932840,
  13378670620050080, 13875264640662318, 14389853899979968, 14923075060210662, 15475586776823052,
  16048070440393280, 16641230942906536, 17255797469365504, 17892524315337728, 18552191731392520,
  19235606795358220, 19943604313103648, 20677047748880384, 21436830186242063, 22223875320324628,
  23039138482617536, 23883607699335168, 24758304784261244, 25664286467296970, 26602645559925188,
  27574512158560256, 28581054887124232, 29623482180174912, 30703043607660730, 31821031242764410,
  32978781074283858, 34177674464740864, 35419139655812608, 36704653322667584, 38035742178524764,
  39413984631175424, 40841012493194682, 42318512747302912, 43848229368772905, 45431965206770144,
  47071583926240448, 48769012012411666, 50526240839972434, 52345328808710100, 54228403547862276,
  56177664191435968, 58195383726460416, 60283911416633536, 62445675303823360, 64683184789593504,
  66999033299436018, 69395901032399360, 71876557798503424, 74443865946867656, 77100783387488398,
  79850366709300780, 82695774397715674, 85640270154839880, 88687226325279894, 91840127431009792,
  95102573818807520, 98478285423449690, 101971105650462730, 105585005382256254,
  109324087111147520, 113192589203419858, 117194890298591726, 121335513847754770,
  125619132795498490, 130050574409982720, 134634825265397248, 139377036381734912,
  144282528526859520, 149356797685522944, 154605520700705120, 160034561092715412,
  165649975061163336, 171458017675660736, 177465149261191114, 183678041983751325,
  190103586642659098, 196748899676004248, 203621330385392608, 210728468386953976,
  218078151295684608, 225678472649866304, 233537790083162880, 241664733752111550,
  250068215026397200, 258757435450198016, 267741895983024278, 277031406528143070,
  286636095757627718, 296566421243219584, 306833179901865984, 317447518765789464,
  328420946087110306, 339765342786728358, 351492974258206912, 363616502537591540,
  376148998849787577, 389103956543205484, 402495304424600520, 416337420505729280,
  430645146174587072, 445433800804233382, 460719196811917166, 476517655182415360,
  492846021469767168, 509721682291305440, 527162582329148598, 545187241854615562,
  563814774790762406, 583064907329563392, 602957997120594432, 623515053047830240,
  644757755612557334, 666708477940781056, 689390307433275250, 712827068077888960,
  737043343444141824, 762064500379931334, 787916713431721746, 814626990010044184,
  842223196321956864, 870734084093744242, 900189318107640608, 930619504576216576,
  962056220379782044, 994532043192721630, 1028080582524565920, 1062736511703408640,
  1098535600829904960, 1135514750730008498, 1173712027936514172, 1213166700730163200,
  1253919276271030014, 1296011538852931584, 1339486589314355090, 1384388885639414580,
  1430764284784482304, 1478660085766970048, 1528125074052808586, 1579209567281427499,
  1631965462367952768, 1686446284022472878, 1742707234728607232, 1800805246224619946,
  1860799032530519872, 1922749144567113036, 1986718026414081536, 2052770073254433792,
  2120971691055349926, 2191391358036657966, 2264099687978533120, 2339169495422851818,
  2416675862823958500, 2496696209705056142, 2579310363879439352, 2664600634797244428,
  2752651889078946330, 2843551628300021780, 2937390069092795784, 3034260225632153600,
  3134257994575189124, 3237482242526609435, 3344034896102501494, 3454021034668672126,
  3567548985831680614, 3684730423761609196, 3805680470429448896, 3930517799844061184,
  4059364745374757400, 4192347410249609126, 4329595781321881860, 4471243846198231222,
  4617429713826630848, 4768295738644494630, 4923988648388880384, 5084659675675275560,
  5250464693454186558, 5421564354456374560, 5598124234742500050, 5780314981475902398,
  5968312465039083520, 6162297935619707410, 6362458184395157504, 6568985709446779998,
  6782078886540527872, 7001942144914244608, 7228786148214174518, 7462827980729244054,
  7704291339075503680, 7953406729485749760, 8210411670865707652, 8475550903782345984,
  8749076605552831010, 9031248611609428978, 9322334643320220726, 9622610542448775692,
  9932360512443196568, 10251877366749901978, 10581462784351175488, 10921427572733267968,
  11272091938497237400, 11633785765828776960, 12006848903051575296, 12391631457494629928,
  12788494098908438540, 13197808371673868288, 13619957016053893959, 14055334298743378466,
  14504346352981572616, 14967411528498953760, 15444960751575533888, 15937437895497941056,
  16445300161710121118, 16969018471958594188, 17509077871744090112, 18065977945399587372,
  18640233243121488514, 19232373720292328568, 19842945189442326528, 20472509785204469270,
  21121646442630320388, 21790951389243426816, 22481038651215306112, 23192540574062407000,
  23926108358272941056, 24682412610281394566, 25462143909222909774, 26266013389911124610,
  27094753342492844032, 27949117829248335651, 28829883319018418200, 29737849339750236888,
  30673839149670160384, 31638700427605669254, 32633305982989846610, 33658554486099838720,
  34715371219095227290, 35804708848435100160, 36927548219271677272, 38084899172434148232,
  39277801384630429508, 40507325232515026318, 41774572681288312388, 43080678198507903008,
  44426809693814783642, 45814169485295430240, 47243995293217932480, 48717561261903748022,
  50236179010516854718, 51801198713570368742, 53414010211976077760, 55076044155484162048,
  56788773177380333568, 58553713102334907284, 60372424188321958720, 62246512403548480780,
  64177630739362781184, 66167480560136966222, 68217812991142070080, 70330430345465913382,
  72507187591051510980, 74749993858959671642, 77060813993993324886, 79441670148851154112,
  81894643423006213370, 84421875547541659360, 87025570617208259448, 89707996870998899650,
  92471488522574534656, 95318447641911228416, 98251346089571174528, 101272727505042773236,
  104385209350632943302, 107591485012430987264, 110894325959908708352, 114296583965762716160,
  117801193387644125199, 121411173513469673536, 125129630972052918072, 128959762210836804066,
  132904856042561450240, 136968296262749272064, 141153564339935858166, 145464242180631569964,
  149904014971051051906, 154476674097698088756, 159186120148954115072, 164036365999875151520,
  169031539982456470528, 174175889143689803072, 179473782593798967772, 184929714947098946238,
  190548309857993940320, 196334323654695984198, 202292649073309805056, 208428319095005537792,
  214746510889072288890, 221252549864715044864, 227951913834539154112, 234850237292743767414,
  241953315811120943689, 249267110556045123600, 256797752929721054144, 264551549339039858718,
  272534986095487680226, 280754734449641432204, 289217655763874584718, 297930806826997905474,
  306901445314657443886, 316137035399407747392, 325645253514488126844, 335433994275434973760,
  345511376563766727650, 355885749777096359936, 366565700250139849984, 377560057851201255424,
  388877902758842327112, 400528572423567315090, 412521668719474946048, 424867065290966672074,
  437574915099732795392, 450655658177369330930, 464120029589126114344, 477979067614429745662,
  492244122149966911170, 506926863341272619400, 522039290448922361710, 537593740955580698210,
  553602899920329986496, 570079809586869714240, 587037879252342841892, 604490895403729929376,
  622453032128931789312, 640938861809840788774, 659963366104899437838, 679541947228839136972,
  699690439537485806528, 720425121425732873728, 741762727546991701362, 763720461362638982518,
  786316008030210794556, 809567547639319166144, 833493768804493257344, 858113882624395098112,
  883447637017103810560, 909515331441406613044, 936337832014301763250, 963936587035181776118,
  992333642927429160960, 1021551660608444235569, 1051613932299408446200, 1082544398786371565568,
  1114367667144560473278, 1147109028938113381600, 1180794478907750962944, 1215450734159228878080,
  1251105253865746348958, 1287786259497817415734, 1325522755594470078524, 1364344551089994484950,
  1404282281210819616484, 1445367429957483933184, 1487632353187049193472, 1531110302311693280552,
  1575835448629633392352, 1621842908304944646196, 1669168768013256249344, 1717850111270754672832,
  1767925045464369189888, 1819432729601465049152, 1872413402797851023360, 1926908413523388672000,
  1982960249624975888832, 2040612569147195553350, 2099910231971438004433, 2160899332294829327200,
  2223627231970855235620, 2288142594734128375808, 2354495421332311095576, 2422737085588806034050,
  2492920371420428137984, 2565099510834879982920, 2639330222933498316202, 2715669753945387483554,
  2794176918319711061374, 2874912140903608250624, 2957937500233899330304, 3043316772971451122764,
  3131115479507821559040, 3221400930774553942016, 3314242276286253036964, 3409710553449380120290,
  3507878738169513461128, 3608821796790641279424, 3712616739400920349720, 3819342674540204977856,
  3929080865345535132928, 4041914787171704356882, 4157930186724966539284, 4277215142748892965176,
  4399860128302393541590, 4525958074670926499072, 4655604436952946600398, 4788897261364720340170,
  4925937254307724324352, 5066827853243947716352, 5211675299425579704384, 5360588712526733770910,
  5513680167226050146304, 5671064771790265593856, 5832860748710099869700, 5999189517441089061374,
  6170175779303338018816, 6345947604595520352920, 6526636521979833420402, 6712377610196059013120,
  6903309592164339957404, 7099574931537767204250, 7301319931767424124434, 7508694837744105125888,
  7721853940082523419680, 7940955682115491800174, 8166162769667249899264, 8397642283676830881826,
  8635565795744155161506]

def tableOK : Bool :=
  Nat.beq (encode V) (table 1000 0 1) && V.all (fun v => Nat.blt v (2 ^ 132))

set_option maxRecDepth 100000 in
lemma tableOK_true : tableOK = true := by decide +kernel

lemma q_eq (m : ℕ) (hm : m ≤ 1000) : q m = V.getD m 0 := by
  have h := tableOK_true
  rw [tableOK, Bool.and_eq_true] at h
  have h1 := Nat.eq_of_beq_eq_true h.1
  have h2 : ∀ v ∈ V, v < 2 ^ 132 := by
    intro v hv
    have := List.all_eq_true.mp h.2 v hv
    rwa [Nat.blt_eq] at this
  rw [← encode_digit V h2 m, h1, table_all, mod_digit _ _ _ _ (Nat.lt_succ_of_le hm), pow_mul,
    eval_digit _ (Nat.two_pow_pos _) m _ (fun t ht => coeff_P_lt _ t (le_trans ht hm))]
  exact card_distincts_eq _ m hm

def goodB (n : ℕ) (e : ℕ × Cert) : Bool :=
  decide (0 < e.1) && decide (e.1 < n) && isCert e.2 (2 ^ e.1 - 1 + V.getD (n - e.1) 0)

def walk : ℕ → List (ℕ × Cert) → Bool
  | _, [] => true
  | n, e :: t => goodB n e && walk (n + 1) t

lemma goodB_sound {n : ℕ} {e : ℕ × Cert} (hn : n ≤ 1000) (h : goodB n e = true) : 0 < a n := by
  simp only [goodB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  refine Finset.card_pos.mpr ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨h0, h1⟩, ?_⟩⟩
  rw [q_eq _ (by omega)]
  exact isCert_sound h2

lemma walk_sound : ∀ (L : List (ℕ × Cert)) (n : ℕ), walk n L = true → n + L.length ≤ 1001 →
    ∀ m, n ≤ m → m < n + L.length → 0 < a m := by
  intro L
  induction L with
  | nil => intro n _ _ m h1 h2; simp at h2; omega
  | cons e t ih =>
    intro n h hl m h1 h2
    rw [walk, Bool.and_eq_true] at h
    rw [List.length_cons] at hl h2
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · exact goodB_sound (by omega) h.1
    · exact ih (n + 1) h.2 (by omega) m h1 (by omega)

/-- All `1 < m < k` are covered. -/
def UpTo (k : ℕ) : Prop := ∀ m, 1 < m → m < k → 0 < a m

lemma UpTo.step {k k' l : ℕ} {L : List (ℕ × Cert)} (u : UpTo k) (w : walk k L = true)
    (hl : L.length = l) (hk : k + l = k' := by rfl) (hb : k' ≤ 1001 := by norm_num) : UpTo k' := by
  intro m h1 h2
  by_cases h : m < k
  · exact u m h1 h
  · exact walk_sound L k w (by omega) m (by omega) (by omega)

lemma upTo2 : UpTo 2 := fun m h1 h2 => by omega

def D0 : List (ℕ × Cert) := [
  (1,.mk 2 0 [] []),
  (1,.mk 2 0 [] []),
  (1,.mk 3 0 [] []),
  (1,.mk 3 0 [] []),
  (2,.mk 5 0 [] []),
  (1,.mk 5 0 [] []),
  (2,.mk 7 0 [] []),
  (1,.mk 7 0 [] []),
  (4,.mk 19 0 [] []),
  (1,.mk 11 0 [] []),
  (1,.mk 13 0 [] []),
  (3,.mk 17 0 [] []),
  (1,.mk 19 0 [] []),
  (1,.mk 23 0 [] []),
  (5,.mk 43 0 [] []),
  (3,.mk 29 0 [] []),
  (4,.mk 37 0 [] []),
  (2,.mk 41 0 [] []),
  (4,.mk 47 0 [] []),
  (3,.mk 53 0 [] []),
  (3,.mk 61 0 [] []),
  (3,.mk 71 0 [] []),
  (4,.mk 79 0 [] []),
  (2,.mk 107 0 [] []),
  (5,.mk 107 0 [] []),
  (6,.mk 139 0 [] []),
  (4,.mk 137 0 [] []),
  (4,.mk 157 0 [] []),
  (5,.mk 173 0 [] []),
  (3,.mk 229 0 [] []),
  (5,.mk 223 0 [] []),
  (4,.mk 271 0 [] []),
  (4,.mk 311 0 [] []),
  (7,.mk 349 0 [] []),
  (6,.mk 359 0 [] []),
  (5,.mk 421 0 [] []),
  (7,.mk 467 0 [] []),
  (10,.mk 1279 0 [] []),
  (4,.mk 683 0 [] []),
  (16,.mk 65677 0 [] []),
  (12,.mk 4391 0 [] []),
  (6,.mk 823 0 [] []),
  (7,.mk 887 0 [] []),
  (7,.mk 991 0 [] []),
  (7,.mk 1109 0 [] []),
  (8,.mk 1237 0 [] []),
  (6,.mk 1489 0 [] []),
  (7,.mk 1553 0 [] []),
  (6,.mk 1879 0 [] []),
  (6,.mk 2111 0 [] [])]

set_option maxRecDepth 100000 in
lemma w0 : walk 2 D0 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma l0 : D0.length = 50 := by decide +kernel

def D1 : List (ℕ × Cert) := [
  (5,.mk 2621 0 [] []),
  (10,.mk 2633 0 [] []),
  (4,.mk 3673 0 [] []),
  (7,.mk 3037 0 [] []),
  (7,.mk 3391 0 [] []),
  (10,.mk 3613 0 [] []),
  (11,.mk 4637 0 [] []),
  (11,.mk 4957 0 [] []),
  (13,.mk 10781 0 [] []),
  (14,.mk 18973 0 [] []),
  (12,.mk 7753 0 [] []),
  (10,.mk 6143 0 [] []),
  (12,.mk 8677 0 [] []),
  (2,.mk 14851 0 [] []),
  (5,.mk 12107 0 [] []),
  (9,.mk 9319 0 [] []),
  (9,.mk 10303 0 [] []),
  (13,.mk 15299 0 [] []),
  (11,.mk 11839 0 [] []),
  (10,.mk 13099 0 [] []),
  (9,.mk 15359 0 [] []),
  (1,.mk 36353 0 [] []),
  (10,.mk 17467 0 [] []),
  (27,.mk 134220637 2 [2,3,11,19,17839] []),
  (13,.mk 23039 0 [] []),
  (9,.mk 25087 0 [] []),
  (7,.mk 33119 0 [] []),
  (8,.mk 33247 0 [] []),
  (9,.mk 33503 0 [] []),
  (5,.mk 53281 0 [] []),
  (16,.mk 85667 0 [] []),
  (12,.mk 37087 0 [] []),
  (13,.mk 41183 0 [] []),
  (13,.mk 44543 0 [] []),
  (8,.mk 64489 0 [] []),
  (13,.mk 52237 0 [] []),
  (10,.mk 65257 0 [] []),
  (13,.mk 61441 0 [] []),
  (12,.mk 68329 0 [] []),
  (15,.mk 86017 0 [] []),
  (10,.mk 93887 0 [] []),
  (15,.mk 97001 0 [] []),
  (12,.mk 96959 0 [] []),
  (5,.mk 189617 0 [] []),
  (10,.mk 134207 0 [] []),
  (14,.mk 118081 0 [] []),
  (12,.mk 137279 0 [] []),
  (11,.mk 161093 0 [] []),
  (16,.mk 176857 0 [] []),
  (17,.mk 242393 0 [] [])]

set_option maxRecDepth 100000 in
lemma w1 : walk 52 D1 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma l1 : D1.length = 50 := by decide +kernel

def D2 : List (ℕ × Cert) := [
  (13,.mk 181873 0 [] []),
  (12,.mk 210943 0 [] []),
  (3,.mk 483337 0 [] []),
  (9,.mk 318299 0 [] []),
  (16,.mk 255121 0 [] []),
  (14,.mk 262303 0 [] []),
  (15,.mk 278687 0 [] []),
  (7,.mk 525143 0 [] []),
  (15,.mk 324641 0 [] []),
  (23,.mk 8547653 2 [2] [(.mk 2136913 10 [2,3,44519] [])]),
  (19,.mk 770207 0 [] []),
  (17,.mk 448859 0 [] []),
  (10,.mk 619807 0 [] []),
  (16,.mk 474709 0 [] []),
  (12,.mk 622879 0 [] []),
  (9,.mk 856417 0 [] []),
  (5,.mk 1274149 2 [2,3,35393] []),
  (11,.mk 857953 0 [] []),
  (71,.mk 2361183241434822610111 11 [2,3,5] [(.mk 26235369349275806779 2 [2,3,89] [(.mk
    49129905148456567 5 [2,3,7,19,439,71411] [(.mk 1963873 10 [2,3,2273] [])])])]),
  (14,.mk 806023 0 [] []),
  (15,.mk 822407 0 [] []),
  (19,.mk 1143071 13 [2,5,151,757] []),
  (15,.mk 960173 0 [] []),
  (16,.mk 992941 0 [] []),
  (14,.mk 1193821 2 [2,3,5,101,197] []),
  (21,.mk 2825411 2 [2,5,7,181,223] []),
  (12,.mk 1615483 5 [2,3,11,41,199] []),
  (19,.mk 1528831 13 [2,3,5,16987] []),
  (16,.mk 1443839 11 [2,11,65629] []),
  (23,.mk 9244513 5 [2,3,32099] []),
  (18,.mk 1640447 5 [2,820223] []),
  (8,.mk 3207341 2 [2,5,160367] []),
  (12,.mk 2560379 2 [2,743,1723] []),
  (7,.mk 4013671 6 [2,3,5,337,397] []),
  (17,.mk 2163361 11 [2,3,5,4507] []),
  (21,.mk 3708539 2 [2] [(.mk 1854269 2 [2,13,211] [])]),
  (19,.mk 2556577 5 [2,3,11,269] []),
  (19,.mk 2718719 11 [2,43,101,313] []),
  (20,.mk 3243007 3 [2,3,13,13859] []),
  (21,.mk 4291583 5 [2,17,126223] []),
  (18,.mk 3236543 5 [2] [(.mk 1618271 7 [2,5,41,3947] [])]),
  (15,.mk 4046311 6 [2,3,5,44959] []),
  (13,.mk 5018879 13 [2,389,6451] []),
  (4,.mk 10327171 7 [2,3,5,7,49177] []),
  (22,.mk 7168703 5 [2,43,83357] []),
  (18,.mk 4584959 7 [2,7,23,29,491] []),
  (21,.mk 5822561 3 [2,5,151,241] []),
  (8,.mk 10327411 10 [2,3,5,114749] []),
  (23,.mk 12114017 3 [2,83,4561] []),
  (10,.mk 10328179 3 [2,3,7,245909] [])]

set_option maxRecDepth 100000 in
lemma w2 : walk 102 D2 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma l2 : D2.length = 50 := by decide +kernel

def D3 : List (ℕ × Cert) := [
  (11,.mk 10329203 2 [2,13,43,9239] []),
  (70,.mk 1180591620717411405121 14 [2,3,5] [(.mk 1200691 3 [2,3,5,4447] []),(.mk 1024229329817
    5 [2,7,11,23,277,1621] [])]),
  (18,.mk 7477787 2 [2,43,86951] []),
  (14,.mk 10343539 10 [2,3,21283] []),
  (25,.mk 38565119 13 [2,2207,8737] []),
  (6,.mk 20792183 5 [2] [(.mk 10396091 2 [2,5,89,11681] [])]),
  (22,.mk 11409947 2 [2,53,107641] []),
  (20,.mk 10002431 17 [2,5,67,14929] []),
  (19,.mk 10851443 2 [2,7,110729] []),
  (28,.mk 274237463 5 [2] [(.mk 137118731 2 [2,5,7,109,17971] [])]),
  (30,.mk 1079134373 2 [2] [(.mk 269783593 11 [2,3,13,864691] [])]),
  (13,.mk 19414207 5 [2,3,7,154081] []),
  (26,.mk 75443189 2 [2] [(.mk 18860797 2 [2,3,174637] [])]),
  (19,.mk 15218531 2 [2,5] [(.mk 1521853 2 [2,3,31,4091] [])]),
  (8,.mk 33505001 6 [2,5,6701] []),
  (19,.mk 17418239 11 [2,53,73,2251] []),
  (20,.mk 17942527 7 [2,3,7,6781] []),
  (18,.mk 21054263 5 [2,17,43,14401] []),
  (16,.mk 25606517 2 [2,13,37,13309] []),
  (10,.mk 40983563 2 [2,23,883,1009] []),
  (9,.mk 46828543 3 [2,3] [(.mk 7804757 2 [2,59,33071] [])]),
  (3,.mk 74236391 11 [2,5,61,131,929] []),
  (21,.mk 25950469 2 [2,3,37,211,277] []),
  (25,.mk 52960447 5 [2,3,7,11,47,271] []),
  (10,.mk 57115867 2 [2,3,647,14713] []),
  (33,.mk 8602704193 7 [2,3] [(.mk 44805751 3 [2,3,5,11,5431] [])]),
  (24,.mk 42318197 2 [2] [(.mk 10579549 6 [2,3,7,29,43,101] [])]),
  (22,.mk 35510617 10 [2,3,29,5669] []),
  (18,.mk 44074253 2 [2,37,193,1543] []),
  (11,.mk 74238431 7 [2,5,7,151507] []),
  (16,.mk 57180379 2 [2,3,151,63113] []),
  (50,.mk 1125899912644631 11 [2,5] [(.mk 112589991264463 3 [2,3,29,1429,2207,205171] [])]),
  (16,.mk 65204543 5 [2,13,19,6947] []),
  (21,.mk 52139207 5 [2,7,23,161923] []),
  (17,.mk 69676429 2 [2,3] [(.mk 5806369 11 [2,3,20161] [])]),
  (23,.mk 58430663 5 [2,19,593,2593] []),
  (14,.mk 96230933 2 [2,7,29,37,3203] []),
  (94,.mk 19807040628566084398386279457 5 [2,3,37,113,167,33457,505979] [(.mk 5818499177 3 [2,7]
    [(.mk 103901771 6 [2,5,7,31,47881] [])])]),
  (26,.mk 117150919 3 [2,3,2069,9437] []),
  (18,.mk 90460589 2 [2,563,40169] []),
  (22,.mk 78430687 6 [2,3,47,278123] []),
  (15,.mk 124387189 26 [2,3,1699,6101] []),
  (23,.mk 87618283 2 [2,3] [(.mk 14603047 5 [2,3,31,78511] [])]),
  (15,.mk 141264547 2 [2,3,43,547537] []),
  (22,.mk 100408853 2 [2] [(.mk 25102213 6 [2,3] [(.mk 2091851 10 [2,5,17,23,107] [])])]),
  (19,.mk 124878709 6 [2,3,43,80671] []),
  (19,.mk 133059989 2 [2,1933,17209] []),
  (24,.mk 119391329 3 [2,7,71,7507] []),
  (7,.mk 317984383 3 [2,3,439,40241] []),
  (21,.mk 143328931 2 [2,3,5,73,65447] [])]

set_option maxRecDepth 100000 in
lemma w3 : walk 152 D3 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma l3 : D3.length = 50 := by decide +kernel

def D4 : List (ℕ × Cert) := [
  (23,.mk 140924309 2 [2,7,79,63709] []),
  (25,.mk 157908853 2 [2,3,17,28669] []),
  (15,.mk 248443583 5 [2,19] [(.mk 6537989 2 [2] [(.mk 1634497 10 [2,3,8513] [])])]),
  (22,.mk 174921727 3 [2,3,7] [(.mk 4164803 2 [2,173,12037] [])]),
  (20,.mk 207132671 7 [2,5,541,38287] []),
  (18,.mk 248672959 6 [2,3,47,241,3659] []),
  (22,.mk 210278399 7 [2,11,73,11903] []),
  (19,.mk 264812749 10 [2,3,43,513203] []),
  (26,.mk 248919607 3 [2,3,13,67,15877] []),
  (20,.mk 282186623 5 [2,449,314239] []),
  (18,.mk 338366773 2 [2,3,313,30029] []),
  (14,.mk 458499071 7 [2,5,19] [(.mk 2413153 10 [2,3,7,19] [])]),
  (30,.mk 1255552567 3 [2,3,19,23,478853] []),
  (17,.mk 431644673 3 [2,52691] []),
  (19,.mk 406596709 10 [2,3,7,53,4349] []),
  (26,.mk 348246911 11 [2,5,11,23,59,2333] []),
  (23,.mk 367833511 6 [2,3,5,11,371549] []),
  (19,.mk 487592033 3 [2,61,439,569] []),
  (11,.mk 834196747 2 [2,3,37] [(.mk 3757643 2 [2,7,268403] [])]),
  (15,.mk 698120191 12 [2,3,5,29,267479] []),
  (26,.mk 449184731 2 [2,5,31] [(.mk 1448983 6 [2,3,26833] [])]),
  (25,.mk 465068033 3 [2,11,13,397] []),
  (24,.mk 503844961 23 [2,3,5] [(.mk 1049677 2 [2,3,87473] [])]),
  (26,.mk 525591551 19 [2,5,11,17,67,839] []),
  (17,.mk 834325771 2 [2,3,5,2617,10627] []),
  (20,.mk 741939361 13 [2,3,5,19,81353] []),
  (19,.mk 834718987 2 [2,3] [(.mk 15457759 3 [2,3] [(.mk 2576293 2 [2,3,214691] [])])]),
  (31,.mk 2578997249 3 [2,83,3793] []),
  (29,.mk 1054232581 2 [2,3,5,2281,7703] []),
  (4,.mk 2370514001 3 [2,5,17,113,617] []),
  (24,.mk 802989661 2 [2,3,5,11,359,3389] []),
  (26,.mk 807999649 13 [2,3] [(.mk 8416663 3 [2,3,607,2311] [])]),
  (25,.mk 867749131 2 [2,3,5] [(.mk 9641657 3 [2,179,6733] [])]),
  (18,.mk 1333902853 2 [2,3,2803,13219] []),
  (18,.mk 1413645169 11 [2,3,13,223,10159] []),
  (29,.mk 1323083357 2 [2,7,29,1087,1499] []),
  (21,.mk 1335737861 3 [2,5] [(.mk 66786893 2 [2] [(.mk 16696723 2 [2,3,7,397541] [])])]),
  (31,.mk 2933696093 2 [2,23] [(.mk 31888001 3 [2,5,1993] [])]),
  (27,.mk 1190070317 2 [2,251] [(.mk 1185329 3 [2,23,3221] [])]),
  (23,.mk 1421771633 3 [2,29,479,6397] []),
  (9,.mk 3328424447 5 [2,19,151,191,3037] []),
  (26,.mk 1400749573 2 [2,3,263,443837] []),
  (27,.mk 1467858437 2 [2,11,23] [(.mk 1450453 5 [2,3,120871] [])]),
  (27,.mk 1547600753 3 [2] [(.mk 96725047 3 [2,3,11,83,17657] [])]),
  (16,.mk 2810459989 2 [2,3,7,67,166457] []),
  (30,.mk 2407382533 5 [2,3,825577] []),
  (28,.mk 1855297061 2 [2,5,181,283,1811] []),
  (21,.mk 2511295679 7 [2,31] [(.mk 40504769 3 [2,769,823] [])]),
  (27,.mk 2020279411 10 [2,3,5,1733,12953] []),
  (24,.mk 2387291201 6 [2,5,7,43,4957] [])]

set_option maxRecDepth 100000 in
lemma w4 : walk 202 D4 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma l4 : D4.length = 50 := by decide +kernel

def D5 : List (ℕ × Cert) := [
  (22,.mk 2814588757 6 [2,3,7] [(.mk 3723001 29 [2,3,5,17,73] [])]),
  (26,.mk 2437622849 3 [2,131,167,1741] []),
  (22,.mk 3150479173 6 [2,3,359,613,1193] []),
  (20,.mk 3724723901 2 [2,5,19,71,27611] []),
  (28,.mk 2777633983 5 [2,3] [(.mk 154312999 11 [2,3,7,53,181,383] [])]),
  (30,.mk 3444255809 3 [2,7] [(.mk 7688071 19 [2,3,5,13,6571] [])]),
  (27,.mk 3107989939 3 [2,3,239,929,2333] []),
  (30,.mk 3729426431 11 [2,5] [(.mk 372942643 2 [2,3,41] [(.mk 1516027 2 [2,3,17,89,167] [])])]),
  (22,.mk 4406761627 2 [2,3] [(.mk 734460271 3 [2,3,5,179,233,587] [])]),
  (16,.mk 6482736857 3 [2] [(.mk 810342107 2 [2,7,37,223481] [])]),
  (30,.mk 4220026693 2 [2,3,7,19] [(.mk 2644127 5 [2,23,47,1223] [])]),
  (24,.mk 4671077921 3 [2,5] [(.mk 29194237 6 [2,3,17,15901] [])]),
  (26,.mk 4469676187 2 [2,3,191,239,16319] []),
  (20,.mk 6483719897 3 [2,17,1051,45361] []),
  (30,.mk 5011644511 6 [2,3,5,109,193,2647] []),
  (25,.mk 5529151679 7 [2,41,5393,12503] []),
  (27,.mk 5334280703 5 [2,32911,81041] []),
  (35,.mk 37880444671 3 [2,3,5,29,167,260723] []),
  (29,.mk 5736933887 5 [2,9431,304153] []),
  (16,.mk 11167024873 5 [2,3,17,59,523,887] []),
  (26,.mk 6915281467 3 [2,3,151,587,13003] []),
  (21,.mk 9498255359 13 [2,337,1753,8039] []),
  (15,.mk 13841356349 2 [2,10889,317783] []),
  (16,.mk 13841389117 2 [2,3,19] [(.mk 20235949 2 [2,3] [(.mk 1686329 3 [2,7,30113] [])])]),
  (28,.mk 7908185977 5 [2,3,3329,98981] []),
  (29,.mk 8176621433 5 [2,7] [(.mk 146011097 3 [2,7,11,17,73,191] [])]),
  (28,.mk 8787715583 10 [2,17,71,97,37529] []),
  (22,.mk 12439089367 3 [2,3,11,19,359,27631] []),
  (11,.mk 23515020031 3 [2,3,5] [(.mk 783834001 7 [2,3,5,130639] [])]),
  (16,.mk 19044709681 29 [2,3,5,17] [(.mk 4667821 2 [2,3,5,77797] [])]),
  (23,.mk 13849712189 2 [2,13,1867,142657] []),
  (24,.mk 13858100797 2 [2,3,229] [(.mk 5042977 10 [2,3,131,401] [])]),
  (28,.mk 12052907003 2 [2,211,1613,17707] []),
  (18,.mk 21166337279 29 [2,42073,251543] []),
  (27,.mk 13975541309 2 [2,2777] [(.mk 1258151 11 [2,5,25163] [])]),
  (26,.mk 15467910719 7 [2,13,307,1063,1823] []),
  (14,.mk 30542775121 17 [2,3,5,11,13,19,1201] []),
  (17,.mk 27517184953 5 [2,3] [(.mk 1146549373 2 [2,3] [(.mk 95545781 2 [2,5,11,17,59,433]
    [])])]),
  (31,.mk 15988807229 2 [2,41,71] [(.mk 1373137 5 [2,3,28607] [])]),
  (40,.mk 1108506554377 5 [2,3,13,29] [(.mk 122513987 2 [2,7,41,61,3499] [])]),
  (27,.mk 19178861873 3 [2,523] [(.mk 2291929 7 [2,3,29,37,89] [])]),
  (18,.mk 32174082047 5 [2,51383,313081] []),
  (21,.mk 28993869637 2 [2,3,109,203363] []),
  (32,.mk 21424327039 6 [2,3] [(.mk 396746797 2 [2,3,29,39313] [])]),
  (41,.mk 2210190214889 3 [2,571] [(.mk 483841991 17 [2,5,211,229309] [])]),
  (29,.mk 22847562103 3 [2,3,2887] [(.mk 1318991 7 [2,5,131899] [])]),
  (25,.mk 29025326917 2 [2,3,1223,219749] []),
  (34,.mk 36224513329 19 [2,3,31,1531,15901] []),
  (2,.mk 103949971459 2 [2,3] [(.mk 17324995243 3 [2,3] [(.mk 2887499207 5 [2] [(.mk 1443749603
    2 [2,3517,205253] [])])])]),
  (33,.mk 30900625783 6 [2,3,13,173] [(.mk 2289953 3 [2,7,10223] [])])]

set_option maxRecDepth 100000 in
lemma w5 : walk 252 D5 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma l5 : D5.length = 50 := by decide +kernel

def D6 : List (ℕ × Cert) := [
  (31,.mk 28262455187 2 [2,7] [(.mk 2018746799 11 [2] [(.mk 1009373399 11 [2,11] [(.mk 45880609
    7 [2,3,229,2087] [])])])]),
  (29,.mk 31079629649 3 [2,17669,109937] []),
  (24,.mk 41693603839 3 [2,3,19,47] [(.mk 7781561 3 [2,5,227,857] [])]),
  (23,.mk 46202285639 11 [2,47] [(.mk 491513677 5 [2,3] [(.mk 40959473 3 [2,631,4057] [])])]),
  (21,.mk 53871046673 3 [2,179] [(.mk 18809723 2 [2,23,461,887] [])]),
  (29,.mk 38125197553 5 [2,3,13,47,151,8609] []),
  (6,.mk 126902530879 3 [2,3,2549] [(.mk 8297537 3 [2,13,9973] [])]),
  (27,.mk 46328114759 11 [2] [(.mk 23164057379 6 [2,7,11,59] [(.mk 2549423 5 [2,17,167,449]
    [])])]),
  (34,.mk 51068815783 3 [2,3,6079] [(.mk 1400143 6 [2,3,233357] [])]),
  (36,.mk 100893296639 7 [2] [(.mk 50446648319 7 [2,11,4111,557779] [])]),
  (57,.mk 144115199242815209 3 [2,19843] [(.mk 907846591007 5 [2,4129] [(.mk 109935407 7
    [2,7,19,71,5821] [])])]),
  (19,.mk 85040670037 2 [2,3,7,71,181,78779] []),
  (35,.mk 73941295807 5 [2,3,7] [(.mk 586835681 6 [2,5] [(.mk 3667723 2 [2,3,19,32173] [])])]),
  (31,.mk 53330328319 3 [2,3,733] [(.mk 12126041 3 [2,5,303151] [])]),
  (36,.mk 110396303359 11 [2,3,11] [(.mk 1672671263 5 [2] [(.mk 836335631 17 [2,5,13,41,173,907]
    [])])]),
  (21,.mk 94038102019 2 [2,3,7,239] [(.mk 3122737 5 [2,3,67,971] [])]),
  (35,.mk 82986257461 2 [2,3,5,41,103,327517] []),
  (25,.mk 85073700181 6 [2,3,5,7] [(.mk 202556429 2 [2,17] [(.mk 2978771 2 [2,5,139,2143]
    [])])]),
  (34,.mk 73871066267 2 [2] [(.mk 36935533133 3 [2,19] [(.mk 485993857 5 [2,3,19,59,1129]
    [])])]),
  (22,.mk 109283370601 14 [2,3,5] [(.mk 182138951 7 [2,5,7,31,16787] [])]),
  (22,.mk 114876666367 7 [2,3,7,11,12823,19391] []),
  (31,.mk 79027323391 17 [2,3,5,19,43] [(.mk 1074763 12 [2,3,13,1531] [])]),
  (44,.mk 17633862871039 7 [2,3,103,1889] [(.mk 5035073 3 [2,7,11239] [])]),
  (29,.mk 94572875779 2 [2,3,2909] [(.mk 5418407 5 [2,7,83,4663] [])]),
  (31,.mk 91576131587 2 [2,2447] [(.mk 18711919 7 [2,3,373,929] [])]),
  (21,.mk 154731314687 5 [2,13] [(.mk 5951204411 2 [2,5,443] [(.mk 1343387 2 [2,11,227,269]
    [])])]),
  (8,.mk 306755232829 2 [2,3,11,23,1861,54293] []),
  (33,.mk 102625939459 3 [2,3,7,131] [(.mk 6217493 2 [2,103,15091] [])]),
  (21,.mk 179392061393 3 [2,71,1093,144479] []),
  (28,.mk 133634819303 5 [2,35809] [(.mk 1865939 2 [2,932969] [])]),
  (33,.mk 117869110889 3 [2] [(.mk 14733638861 2 [2,5] [(.mk 736681943 5 [2,71] [(.mk 5187901 2
    [2,3,5,17293] [])])])]),
  (30,.mk 134440125671 11 [2,5,37] [(.mk 363351691 2 [2,3,5,13,7963] [])]),
  (34,.mk 132052341247 5 [2,3,7,193] [(.mk 16290691 2 [2,3,5,13,41771] [])]),
  (32,.mk 137661351143 5 [2,7,3461] [(.mk 2841073 10 [2,3,13,29,157] [])]),
  (12,.mk 372022516703 10 [2,19,61] [(.mk 160492889 3 [2] [(.mk 20061611 10 [2,5,337,5953]
    [])])]),
  (25,.mk 207873026821 6 [2,3,5,373,977,3169] []),
  (14,.mk 372022528991 7 [2,5,7] [(.mk 759229651 3 [2,3,5] [(.mk 1687177 5 [2,3,73,107] [])])]),
  (17,.mk 337864619263 3 [2,3] [(.mk 56310769877 2 [2,17,24107,34351] [])]),
  (20,.mk 306756281149 2 [2,3,31,191,797,5417] []),
  (32,.mk 183684931537 19 [2,3,97] [(.mk 39451231 3 [2,3,5,7,13,4817] [])]),
  (15,.mk 429614950399 3 [2,3,227] [(.mk 315429479 7 [2,7,13] [(.mk 1733129 3 [2,216641] [])])]),
  (9,.mk 599628688429 6 [2,3,7,11,193,9803] []),
  (35,.mk 213749702609 3 [2,13,14891,69011] []),
  (23,.mk 337872876799 15 [2,3,31,97,1409,13291] []),
  (26,.mk 306822341437 2 [2,3,13,151] [(.mk 13025231 7 [2,5,17,4507] [])]),
  (26,.mk 322012950527 5 [2,1367,2689,43801] []),
  (24,.mk 372039289823 5 [2] [(.mk 186019644911 7 [2,5,11,41,103,9767] [])]),
  (35,.mk 263544421237 6 [2,3] [(.mk 21962035103 5 [2,7] [(.mk 224102399 22 [2,13,17,97,5227]
    [])])]),
  (37,.mk 355698348127 3 [2,3,11,263] [(.mk 20491897 7 [2,3,23,37123] [])]),
  (30,.mk 323019583487 5 [2,2791] [(.mk 57868073 3 [2,19,31,12281] [])])]

set_option maxRecDepth 100000 in
lemma w6 : walk 302 D6 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma l6 : D6.length = 50 := by decide +kernel

def D7 : List (ℕ × Cert) := [
  (20,.mk 545330434367 5 [2,21673] [(.mk 12580871 14 [2,5] [(.mk 1258087 5 [2,3,307,683] [])])]),
  (27,.mk 409652326417 5 [2,3,109,4139,18917] []),
  (16,.mk 724399258111 3 [2,3,5,11] [(.mk 2195149267 2 [2,3,41,1583,1879] [])]),
  (27,.mk 450800749177 15 [2,3,17,59,61,18059] []),
  (29,.mk 430151788543 3 [2,3,7,19,73,311,23743] []),
  (35,.mk 372224226559 3 [2,3,257,827,291887] []),
  (116,.mk 83076749736557242056487946763118783 3 [2,3,701] [(.mk 93317988371 2
    [2,5,127,241,509,599] []),(.mk 211662957654347622307 3 [2,3,13,107] [(.mk 25361006189114261
    2 [2,5,7,1327,22901] [(.mk 5960917 2 [2,3,13,47,271] [])])])]),
  (38,.mk 596823748607 5 [2] [(.mk 298411874303 5 [2,59] [(.mk 2528914189 2 [2,3,79] [(.mk
    2667631 3 [2,3,5,7,12703] [])])])]),
  (36,.mk 440741989343 5 [2,2551] [(.mk 86386121 7 [2,5,37,58369] [])]),
  (35,.mk 443877847057 5 [2,3,7] [(.mk 440355007 12 [2,3,7,13,41,79,83] [])]),
  (35,.mk 463974655999 7 [2,3,7,89] [(.mk 124123771 2 [2,3,5,19,29,2503] [])]),
  (55,.mk 36028967793307609 22 [2,3,7,205883] [(.mk 1041650557 5 [2,3,673,128981] [])]),
  (33,.mk 528589249631 7 [2,5,13] [(.mk 4066071151 3 [2,3,5,29,239,3911] [])]),
  (27,.mk 724533410303 5 [2,13,157] [(.mk 177494711 7 [2,5] [(.mk 17749471 3 [2,3,5,591649]
    [])])]),
  (35,.mk 554359053407 5 [2] [(.mk 277179526703 5 [2,13,18979,561713] [])]),
  (21,.mk 1053882074783 5 [2] [(.mk 526941037391 13 [2,5,19,43,3499,18433] [])]),
  (35,.mk 606214052357 3 [2,11,15377,895987] []),
  (31,.mk 726546676223 5 [2,569] [(.mk 638441719 6 [2,3] [(.mk 106406953 10 [2,3] [(.mk 4433623
    3 [2,3,738937] [])])])]),
  (24,.mk 1053896754847 5 [2,3,13] [(.mk 13511496857 3 [2,11,13,223,52963] [])]),
  (38,.mk 846732220933 5 [2,3,13] [(.mk 417520819 2 [2,3,11,13,67,269] [])]),
  (15,.mk 1752890787839 7 [2,17] [(.mk 51555611407 3 [2,3,13,23,647,44417] [])]),
  (38,.mk 903587420159 7 [2,29,139] [(.mk 3864821 2 [2,5,173,1117] [])]),
  (34,.mk 813067992293 2 [2] [(.mk 203266998073 5 [2,3,607,172259] [])]),
  (34,.mk 851333534123 2 [2,219017] [(.mk 1943533 5 [2,3,53987] [])]),
  (33,.mk 924702328861 2 [2,3,5,139] [(.mk 110875579 2 [2,3,11,101,16633] [])]),
  (30,.mk 1105193002741 2 [2,3,5,2957] [(.mk 6229247 5 [2,37,84179] [])]),
  (35,.mk 950472132637 2 [2,3,13,23,461,574627] []),
  (35,.mk 994329731071 12 [2,3,5,13,10273,82727] []),
  (23,.mk 1752899143679 13 [2,17,118681,434407] []),
  (10,.mk 3313846678271 17 [2,5] [(.mk 331384667827 2 [2,3,43,89] [(.mk 14431873 5 [2,3,7,13,59]
    [])])]),
  (32,.mk 1273477891943 5 [2,131] [(.mk 4860602641 14 [2,3,5,250031] [])]),
  (16,.mk 2765837752319 11 [2,113] [(.mk 12238220143 3 [2,3,53,3533,3631] [])]),
  (28,.mk 1674450844603 5 [2,3,17,5783] [(.mk 2838697 5 [2,3,7,61,277] [])]),
  (36,.mk 1280384033189 2 [2,13,31,1447,17707] []),
  (23,.mk 2306283538817 3 [2,47,1831,209371] []),
  (21,.mk 2643241348639 15 [2,3,11,17] [(.mk 785276693 2 [2,97,593,3413] [])]),
  (18,.mk 3167700306623 5 [2] [(.mk 1583850153311 41 [2,5] [(.mk 158385015331 2 [2,3,5,37] [(.mk
    142689203 2 [2,19] [(.mk 3754979 2 [2,29,101,641] [])])])])]),
  (36,.mk 1526813295551 11 [2,5,59] [(.mk 517563829 6 [2,3,41,109,3217] [])]),
  (33,.mk 1761480689663 5 [2,47] [(.mk 18739156273 7 [2,3,31,41,409,751] [])]),
  (37,.mk 1664365669339 2 [2,3,41] [(.mk 6765714103 10 [2,3,7,31,173,613] [])]),
  (37,.mk 1736348610049 17 [2,3,13,283,307267] []),
  (30,.mk 2307348892033 15 [2,3] [(.mk 6008721073 7 [2,3,31,601,6719] [])]),
  (44,.mk 18861368969063 5 [2,23,47,4957] [(.mk 1759943 5 [2,17,37,1399] [])]),
  (24,.mk 3313863454463 5 [2,11,269] [(.mk 559963409 3 [2,17,61,33749] [])]),
  (33,.mk 2314865084801 3 [2,5,17] [(.mk 42552667 11 [2,3,13,17,19,563] [])]),
  (35,.mk 2237881888777 5 [2,3,19,30013,163517] []),
  (8,.mk 7723778472191 22 [2,5,11,761] [(.mk 92268289 23 [2,3,7,1907] [])]),
  (30,.mk 3028895999231 7 [2,5,761] [(.mk 398015243 2 [2,67] [(.mk 2970263 5 [2,167,8893]
    [])])]),
  (23,.mk 4338477388813 2 [2,3,7,313] [(.mk 165011311 3 [2,3,5,739,827] [])]),
  (12,.mk 7391018307949 2 [2,3,11] [(.mk 55992562939 2 [2,3,13] [(.mk 239284457 3
    [2,23,61,21319] [])])])]

set_option maxRecDepth 100000 in
lemma w7 : walk 352 D7 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma l7 : D7.length = 50 := by decide +kernel

def D8 : List (ℕ × Cert) := [
  (23,.mk 4743954795583 5 [2,3,17] [(.mk 5167706749 2 [2,3,41,1597,6577] [])]),
  (30,.mk 3627122062871 23 [2,5,139] [(.mk 2609440333 5 [2,3] [(.mk 217453361 6 [2,5,83,32749]
    [])])]),
  (40,.mk 3513186629053 2 [2,3,89,3061] [(.mk 1074649 23 [2,3,44777] [])]),
  (101,.mk 2535301200456458803133554970681 3 [2,5,19,127,225341] [(.mk 116566036983933083699 2
    [2,23,22739] [(.mk 111440445149717 2 [2,271,389] [(.mk 264279791 37 [2,5,17,557,2791]
    [])])])]),
  (34,.mk 3483714610301 2 [2,5,131,457,581909] []),
  (40,.mk 3865349314559 13 [2,59] [(.mk 32757197581 6 [2,3,5,71,854387] [])]),
  (26,.mk 5422093035299 2 [2,345259] [(.mk 7852211 2 [2,5,785221] [])]),
  (23,.mk 6474208505087 5 [2,7] [(.mk 462443464649 6 [2,11,17] [(.mk 309119963 2 [2,89,613,2833]
    [])])]),
  (3,.mk 16197423654289 13 [2,3,23,1049] [(.mk 13986253 5 [2,3,7,55501] [])]),
  (40,.mk 4413358305023 5 [2] [(.mk 2206679152511 7 [2,5,7,17] [(.mk 1854352229 2 [2] [(.mk
    463588057 5 [2,3,313,6857] [])])])]),
  (15,.mk 10496798237503 3 [2,3,53,127] [(.mk 86637269 2 [2,29,746873] [])]),
  (61,.mk 2305844401490665471 3 [2,3,5] [(.mk 25620493349896283 5 [2,17,29,43] [(.mk
    604285422659 2 [2,23,331] [(.mk 39687733 2 [2,3,7,19,307] [])])])]),
  (37,.mk 4475907953677 2 [2,3] [(.mk 124330776491 2 [2,5,47] [(.mk 264533567 5
    [2,11,17,701,1009] [])])]),
  (111,.mk 2596148429267413814265388313169977 5 [2,7] [(.mk 122508894213263 5 [2,59] [(.mk
    1038210967909 2 [2,3] [(.mk 28839193553 3 [2,13,8713,15913] [])])]),(.mk 378419817414009967
    3 [2,3,7,139,191,1931,7927,22171] [])]),
  (11,.mk 14857542054841 7 [2,3,5,297439,416263] []),
  (42,.mk 8364795241897 5 [2,3] [(.mk 116177711693 2 [2,7] [(.mk 592743427 2 [2,3,11,816451]
    [])])]),
  (31,.mk 6768934720711 7 [2,3,5,17,83,131,607,2011] []),
  (6,.mk 20961217816639 3 [2,3,11,281] [(.mk 1130228503 5 [2,3,13] [(.mk 14490109 2 [2,3,402503]
    [])])]),
  (32,.mk 7076505999359 11 [2,83,317,631,213119] []),
  (26,.mk 9618570252287 5 [2,19,41,7393,43951] []),
  (21,.mk 12493442505151 6 [2,3,5] [(.mk 27763205567 5 [2,23911,580553] [])]),
  (28,.mk 9618771578879 7 [2,7,11,29] [(.mk 2153777783 5 [2,13] [(.mk 82837607 5
    [2,19,139,15683] [])])]),
  (31,.mk 8813976613261 2 [2,3,5,7,13] [(.mk 32944519 6 [2,3,19,96329] [])]),
  (40,.mk 7293436241869 2 [2,3,7,223] [(.mk 129785683 3 [2,3,13] [(.mk 1663919 11 [2,59,239]
    [])])]),
  (22,.mk 14228671675741 6 [2,3,5] [(.mk 237144527929 37 [2,3,7,11,937,15217] [])]),
  (18,.mk 17654555177573 2 [2,1907,14009,165211] []),
  (38,.mk 7998656378879 11 [2,11,47] [(.mk 7735644467 2 [2,11,1063,30071] [])]),
  (40,.mk 8490529931629 6 [2,3,9883] [(.mk 71592043 3 [2,3] [(.mk 11932007 5 [2,1061,5623]
    [])])]),
  (29,.mk 12493977278911 6 [2,3,5] [(.mk 416465909297 3 [2,19,29,509,92809] [])]),
  (42,.mk 11789064814957 2 [2,3,11,13,19,67,113,163,293] []),
  (123,.mk 10633823966279326983230456661632720849 3 [2,11] [(.mk
    60419454353859812404718503759276823 5 [2,67,113,622177] [(.mk 763093141 6 [2,3,5,167,76157]
    []),(.mk 8404309829587813 5 [2,3,7] [(.mk 100051307495093 2 [2,61,1759,12907,18061]
    [])])])]),
  (39,.mk 9756335788037 2 [2,37] [(.mk 65921187757 2 [2,3,1451] [(.mk 3785963 2 [2,83,22807]
    [])])]),
  (34,.mk 11979343269889 19 [2,3,137,547,13009] []),
  (33,.mk 13056226516589 2 [2,431] [(.mk 7573217237 2 [2,13] [(.mk 145638793 5 [2,3,13,11969]
    [])])]),
  (31,.mk 14859689536441 11 [2,3,5,7,479] [(.mk 1367827 3 [2,3,277,823] [])]),
  (66,.mk 73786979608684883711 7 [2,5,13,443] [(.mk 1281246390149069 3 [2,7] [(.mk
    45758799648181 2 [2,3,5,19,181] [(.mk 24640453 5 [2,3,23,29759] [])])])]),
  (38,.mk 12237041307649 13 [2,3,761] [(.mk 1308611 2 [2,5,107,1223] [])]),
  (30,.mk 17655628657253 2 [2,409,3391] [(.mk 3182527 5 [2,3,176807] [])]),
  (35,.mk 14891901791161 7 [2,3,5,23,47,61,1109,1697] []),
  (41,.mk 14161186656257 3 [2,373] [(.mk 9268957 2 [2,3,73,3527] [])]),
  (41,.mk 14692463663551 11 [2,3,5,263] [(.mk 372432539 2 [2,641,290509] [])]),
  (58,.mk 288236570076325837 5 [2,3,7,37,10753,52631,54623] []),
  (54,.mk 18022122287953919 7 [2,23] [(.mk 391785267129433 5 [2,3,11,5987] [(.mk 247876249 7
    [2,3,31,317,1051] [])])]),
  (32,.mk 20965512783871 15 [2,3,5,2833] [(.mk 82227371 2 [2,5] [(.mk 8222737 5 [2,3,107,1601]
    [])])]),
  (55,.mk 36036868103443411 3 [2,3,5,7,31,41,71,283,797,8431] []),
  (38,.mk 17929432822373 2 [2,103] [(.mk 43518040831 11 [2,3,5,11,41,53,613] [])]),
  (34,.mk 21894913350143 5 [2,7,23,113,4481,134287] []),
  (45,.mk 49413039570269 2 [2,11,19] [(.mk 59106506663 7 [2,7,283] [(.mk 2131193 3 [2,7,19,2003]
    [])])]),
  (39,.mk 19788649279403 2 [2,17,31,2749] [(.mk 6829687 3 [2,3,53,7159] [])]),
  (29,.mk 30755932880263 5 [2,3,70487] [(.mk 72722471 17 [2,5,67,108541] [])])]

set_option maxRecDepth 100000 in
lemma w8 : walk 402 D8 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma l8 : D8.length = 50 := by decide +kernel

def D9 : List (ℕ × Cert) := [
  (39,.mk 21510973630463 5 [2,318403] [(.mk 33779477 2 [2,17,29221] [])]),
  (35,.mk 25984003280423 5 [2,11,29,47] [(.mk 866537827 3 [2,3,7,11,19,98717] [])]),
  (30,.mk 33473760487777 5 [2,3,7,106219,156319] []),
  (42,.mk 25359264327679 3 [2,3,1523,48497,57223] []),
  (23,.mk 48880176929279 11 [2,13921,29959,58601] []),
  (42,.mk 27231239581591 3 [2,3,5,11,23,79,157,26297] []),
  (25,.mk 48880202095103 5 [2,7] [(.mk 498777572399 7 [2,7] [(.mk 35626969457 3 [2,13,23] [(.mk
    7447109 2 [2,263,7079] [])])])]),
  (37,.mk 30892834962823 3 [2,3,7,23] [(.mk 31980160417 5 [2,3] [(.mk 333126671 11
    [2,5,397,83911] [])])]),
  (52,.mk 4520510356599623 5 [2,7,11,103,3049] [(.mk 93469969 11 [2,3,19,127,269] [])]),
  (38,.mk 32360935907327 5 [2,13,23,28183,147703] []),
  (33,.mk 41337279113591 13 [2,5,29,271,1109,474289] []),
  (13,.mk 98931444069719 7 [2,13,23] [(.mk 165437197441 7 [2,3,5] [(.mk 86165207 5
    [2,29,43,34549] [])])]),
  (20,.mk 77251576137893 2 [2,13,93871] [(.mk 15826051 13 [2,3,5,19,617] [])]),
  (42,.mk 36484104511487 5 [2,73,313] [(.mk 798374207 5 [2,7,23,43,109] [])]),
  (82,.mk 4835703278464442155397567 5 [2] [(.mk 2417851639232221077698783 5 [2,17,22637] [(.mk
    184791903694446187 3 [2,3,84457] [(.mk 121555547461 10 [2,3,5,11689,57773] [])])])]),
  (44,.mk 49678244044799 13 [2,17,37,787] [(.mk 50177713 5 [2,3,13,97,829] [])]),
  (38,.mk 43377365691949 6 [2,3] [(.mk 3614780474329 7 [2,3,19,53,10163,14717] [])]),
  (6,.mk 168174207315613 5 [2,3,54409] [(.mk 85859063 5 [2,19] [(.mk 2259449 3 [2,29,9739]
    [])])]),
  (39,.mk 45500067186347 2 [2,21283] [(.mk 1068929831 7 [2,5,23] [(.mk 4647521 3 [2,5,31,937]
    [])])]),
  (12,.mk 142953253097471 13 [2,5,823] [(.mk 17369775589 2 [2,3,11,281,468289] [])]),
  (36,.mk 55477914421247 5 [2,199] [(.mk 139391744777 3 [2,31,331] [(.mk 1698077 2 [2,424519]
    [])])]),
  (135,.mk 43556142965880123323311949751990730258943 5 [2,13,83] [(.mk
    20183569492993569658624629171450755449 11 [2,3,7] [(.mk 34677119 14 [2,7] [(.mk 2476937 3
    [2,7,11,4021] [])]),(.mk 84518717 2 [2,3469,6091] []),(.mk 4554600384898968073 5 [2,3,61]
    [(.mk 3111065836679623 5 [2,3,92317] [(.mk 5616635861 10 [2,5,11,2837,8999] [])])])])]),
  (28,.mk 83906326030019 2 [2,29,2437] [(.mk 593623633 5 [2,3,7,252391] [])]),
  (35,.mk 65483198924159 7 [2,31] [(.mk 1056180627809 3 [2,17] [(.mk 1941508507 3
    [2,3,7,41,191,5903] [])])]),
  (52,.mk 4537072314116449 11 [2,3,14717] [(.mk 3211331789 2 [2,7,31] [(.mk 3699691 10
    [2,3,5,123323] [])])]),
  (30,.mk 87440508982621 6 [2,3,5,114329] [(.mk 4248971 2 [2,5,11,19,107] [])]),
  (23,.mk 121431911601151 15 [2,3,5] [(.mk 89949564149 2 [2,10711] [(.mk 2099467 2 [2,3,17,2287]
    [])])]),
  (45,.mk 86152942709311 7 [2,3,5,149] [(.mk 19273588973 2 [2,11] [(.mk 438036113 3
    [2,2099,13043] [])])]),
  (26,.mk 116565777363199 3 [2,3,41941] [(.mk 463213313 3 [2,19,95233] [])]),
  (25,.mk 126495819776863 3 [2,3,19,48533] [(.mk 2540339 2 [2,19,66851] [])]),
  (41,.mk 70422310047751 6 [2,3,5,94531,993287] []),
  (45,.mk 95410021934377 5 [2,3] [(.mk 441713064511 6 [2,3,5,1213,449567] [])]),
  (1,.mk 375210787343947 7 [2,3,17,223,947] [(.mk 17418883 2 [2,3,13,223319] [])]),
  (6,.mk 319989057373801 17 [2,3,5] [(.mk 6584136983 5 [2,26683,123377] [])]),
  (34,.mk 107413748579327 5 [2,7] [(.mk 7672410612809 3 [2] [(.mk 959051326601 3
    [2,5,29,199,830923] [])])]),
  (40,.mk 88538946868573 5 [2,3,3187] [(.mk 2315106863 5 [2] [(.mk 1157553431 11
    [2,5,11,23,449,1019] [])])]),
  (37,.mk 103216834666541 2 [2,5,7,71,11353,914647] []),
  (44,.mk 98104072626143 5 [2,11,163,787] [(.mk 34761781 6 [2,3,5,313,617] [])]),
  (42,.mk 95515620973957 5 [2,3,31,199,311,460973] []),
  (43,.mk 99913667485061 3 [2,5,11,13,661] [(.mk 52851511 3 [2,3,5,151,3889] [])]),
  (43,.mk 103742338928191 12 [2,3,5,61,83] [(.mk 683009671 3 [2,3,5,7,31,104917] [])]),
  (22,.mk 232282889099263 5 [2,3,23,61,157] [(.mk 58585129 13 [2,3,7,17,73,281] [])]),
  (44,.mk 116523630105943 5 [2,3,503] [(.mk 38609552719 12 [2,3,11,19] [(.mk 3421013 2
    [2,7,17,7187] [])])]),
  (41,.mk 118764733509887 5 [2,65309] [(.mk 909252427 2 [2,3] [(.mk 151542071 7 [2,5,2897,5231]
    [])])]),
  (44,.mk 124988754754559 11 [2,29,383,499,1013,11131] []),
  (23,.mk 262010390501303 5 [2,23011] [(.mk 5693155241 6 [2,5] [(.mk 142328881 11
    [2,3,5,131,503] [])])]),
  (22,.mk 283855762759733 2 [2,17,2417] [(.mk 1727078797 5 [2,3,19] [(.mk 2524969 7 [2,3,35069]
    [])])]),
  (42,.mk 136163222019751 6 [2,3,5,941,1151,167623] []),
  (35,.mk 182395487176561 51 [2,3,5,7] [(.mk 36189580789 2 [2,3,137,157,577] [])]),
  (38,.mk 168449085222493 2 [2,3,349] [(.mk 40221844609 13 [2,3,11] [(.mk 9522217 7
    [2,3,11,1093] [])])])]

set_option maxRecDepth 100000 in
lemma w9 : walk 452 D9 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma l9 : D9.length = 50 := by decide +kernel

def D10 : List (ℕ × Cert) := [
  (39,.mk 168723963129437 2 [2,11,13,103,223] [(.mk 12842177 3 [2,19,59,179] [])]),
  (28,.mk 272720213258687 5 [2] [(.mk 136360106629343 5 [2,4243] [(.mk 16068831797 2
    [2,5393,744893] [])])]),
  (39,.mk 182910883252081 7 [2,3,5,101,6703] [(.mk 1125739 2 [2,3,6949] [])]),
  (42,.mk 172572253826653 5 [2,3,23,83,1277] [(.mk 1966399 6 [2,3,7,46819] [])]),
  (43,.mk 176970300337757 2 [2,4079] [(.mk 10846426841 3 [2,5] [(.mk 271160671 13
    [2,3,5,11,773,1063] [])])]),
  (40,.mk 198811299756799 3 [2,3,113] [(.mk 32581333949 2 [2] [(.mk 8145333487 3 [2,3] [(.mk
    150839509 2 [2,3,3137,4007] [])])])]),
  (42,.mk 194283397105627 2 [2,3,31,2131,15887,30853] []),
  (39,.mk 223674585724771 3 [2,3,5,29,173,347,563,7607] []),
  (30,.mk 333002511098879 13 [2,61,89] [(.mk 30668862691 2 [2,3,5] [(.mk 340765141 7 [2,3,5]
    [(.mk 5679419 2 [2,29,181,541] [])])])]),
  (27,.mk 390406881080257 5 [2,3,53] [(.mk 38365456081 29 [2,3,5,7,3347,6823] [])]),
  (32,.mk 333005732324351 7 [2,5,59,100183] [(.mk 1126771 2 [2,3,5,23,71] [])]),
  (54,.mk 18157351762575359 11 [2,79,229,1459,10253,33547] []),
  (40,.mk 263109893740471 6 [2,3,5,7,67,653] [(.mk 9545719 3 [2,3,7,13,17483] [])]),
  (43,.mk 250603004820793 15 [2,3,13] [(.mk 803214759041 3 [2,5,151,307,27073] [])]),
  (38,.mk 307747724801311 6 [2,3,5,29] [(.mk 39303668557 11 [2,3,31,53,24611] [])]),
  (43,.mk 270806475134903 5 [2,7,73] [(.mk 264976981541 2 [2,5,197] [(.mk 67253041 13
    [2,3,5,93407] [])])]),
  (35,.mk 375245147082313 10 [2,3,13] [(.mk 133634311639 3 [2,3] [(.mk 22272385273 5
    [2,3,1709,543017] [])])]),
  (41,.mk 309671870149919 7 [2,599] [(.mk 258490709641 13 [2,3,5] [(.mk 718029749 2
    [2,17,621133] [])])]),
  (38,.mk 360866929987583 5 [2,127,929843] [(.mk 1527931 2 [2,3,5,5659] [])]),
  (42,.mk 324387103884841 22 [2,3,5,79,1061] [(.mk 3583417 7 [2,3,149309] [])]),
  (46,.mk 354224502743093 2 [2,17,6271] [(.mk 830678339 2 [2,7,101,587467] [])]),
  (48,.mk 554194921533887 5 [2,644131] [(.mk 430188053 2 [2,7,541,4057] [])]),
  (44,.mk 350593623401471 13 [2,5,159553] [(.mk 219734899 2 [2,3,151,242533] [])]),
  (44,.mk 364121329347883 2 [2,3,17] [(.mk 1189938984797 2 [2,71719] [(.mk 4147921 26
    [2,3,5,7,823] [])])]),
  (34,.mk 535618249306121 26 [2,5,47,197,307,911,5171] []),
  (34,.mk 557114701479353 3 [2,189961] [(.mk 366598079 7 [2,7,11,79,30133] [])]),
  (40,.mk 458519002679039 7 [2,7,33029] [(.mk 991593973 5 [2,3] [(.mk 27544277 2 [2] [(.mk
    6886069 2 [2,3,7,239] [])])])]),
  (15,.mk 1261950086717449 7 [2,3,357377] [(.mk 147131051 2 [2,5,11,267511] [])]),
  (39,.mk 515464033098059 2 [2,11,71,83] [(.mk 3975934723 3 [2,3] [(.mk 662655787 2
    [2,3,13,59,311,463] [])])]),
  (47,.mk 531144235217857 5 [2,3,13,47,2099] [(.mk 2157037 5 [2,3,7,25679] [])]),
  (44,.mk 475011677095679 11 [2,251] [(.mk 946238400589 6 [2,3,13] [(.mk 6065630773 2 [2,3,97]
    [(.mk 5211023 5 [2,397,6563] [])])])]),
  (29,.mk 856702965203269 2 [2,3,131,467] [(.mk 1166973107 2 [2,13,1567,28643] [])]),
  (44,.mk 512599563806719 3 [2,3] [(.mk 2868161 3 [2,5,8963] []),(.mk 29786773 2 [2,3,71,34961]
    [])]),
  (42,.mk 561495568121273 3 [2,109661] [(.mk 640035619 2 [2,3,17] [(.mk 6274859 2 [2,167,18787]
    [])])]),
  (3,.mk 2608327191289927 5 [2,3,83,691,13693,553549] []),
  (99,.mk 633825300114114760974001448233 10 [2,3,29,71,1087,58699,104717] [(.mk 213295667693 2
    [2,109] [(.mk 489210247 3 [2,3,7,53,24419] [])])]),
  (31,.mk 962635589468159 17 [2,37] [(.mk 13008589046867 2 [2,7,19,22291,115469] [])]),
  (23,.mk 1362997495617347 2 [2,54371] [(.mk 12534232363 5 [2,3,17] [(.mk 122884631 11
    [2,5,11,23,48571] [])])]),
  (33,.mk 962642031919103 5 [2] [(.mk 481321015959551 11 [2,5,13] [(.mk 740493870707 2 [2,233]
    [(.mk 1589042641 11 [2,3,5,31,43,4967] [])])])]),
  (27,.mk 1261950220902409 7 [2,3,4451,11083] [(.mk 1065899 2 [2,532949] [])]),
  (44,.mk 695438507474741 2 [2,5,613,991] [(.mk 57239339 2 [2,13,863,2551] [])]),
  (25,.mk 1471924696983913 5 [2,3,17,29,10529] [(.mk 3938393 3 [2,492299] [])]),
  (19,.mk 1924272019131173 2 [2,103,1433,38273,85159] []),
  (42,.mk 828385904587253 2 [2,11,353] [(.mk 53334142711 11 [2,3,5,23,6997,11047] [])]),
  (21,.mk 1924272020704037 2 [2,29,201653] [(.mk 82262857 5 [2,3,13,19,13877] [])]),
  (46,.mk 832542261715007 5 [2,19,137,13841] [(.mk 11554061 2 [2,5,7,82529] [])]),
  (15,.mk 2608327191322687 3 [2,3,929] [(.mk 467945315989 10 [2,3] [(.mk 38995442999 7 [2] [(.mk
    19497721499 2 [2,17,31,4099,4513] [])])])]),
  (46,.mk 894356602253813 2 [2] [(.mk 223589150563453 2 [2,3] [(.mk 4045697 3 [2,31607] []),(.mk
    4605493 5 [2,3,383791] [])])]),
  (5,.mk 4099471332835591 3 [2,3,5,19,23,37,761] [(.mk 3701839 3 [2,3,7,53,1663] [])]),
  (35,.mk 1363031846967107 2 [2,181,3733] [(.mk 1008647561 6 [2,5,41,43,14303] [])])]

set_option maxRecDepth 100000 in
lemma w10 : walk 502 D10 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma l10 : D10.length = 50 := by decide +kernel

def D11 : List (ℕ × Cert) := [
  (32,.mk 1589334403521607 5 [2,3,7,3613] [(.mk 10473649411 3 [2,3,5,7,3739,13339] [])]),
  (30,.mk 1782755062204097 3 [2] [(.mk 27855547846939 2 [2,3,7] [(.mk 73691925521 3
    [2,5,29,4201,7561] [])])]),
  (41,.mk 1216404666549383 5 [2,229,489833] [(.mk 5422063 5 [2,3,903677] [])]),
  (29,.mk 1999085119159591 30 [2,3,5,7,11,911,9439,33547] []),
  (39,.mk 1416989455257029 2 [2,37] [(.mk 9574253076061 2 [2,3,5,61,431,24977] [])]),
  (46,.mk 1194314050225823 5 [2,131,1289] [(.mk 3536424029 2 [2] [(.mk 884106007 3
    [2,3,7,29,725867] [])])]),
  (41,.mk 1418638722698693 2 [2,11,257] [(.mk 11404948409 3 [2,7] [(.mk 203659793 5
    [2,7,41,44351] [])])]),
  (33,.mk 1999093172223271 3 [2,3,5,23,3727] [(.mk 777364229 2 [2,37] [(.mk 5252461 2
    [2,3,5,87541] [])])]),
  (36,.mk 1852263095489021 2 [2,5,23,74047] [(.mk 54379771 10 [2,3,5,17,106627] [])]),
  (39,.mk 1716406352769023 5 [2,172583] [(.mk 4972698217 10 [2,3] [(.mk 7673917 5 [2,3,639493]
    [])])]),
  (49,.mk 1777155596715143 5 [2,7] [(.mk 126939685479653 2 [2] [(.mk 1275283 5 [2,3,70849]
    []),(.mk 24884611 19 [2,3,5,29,28603] [])])]),
  (47,.mk 1503734975584067 2 [2,29,547] [(.mk 47397559591 3 [2,3,5,113] [(.mk 1553509 2
    [2,3,11,3923] [])])]),
  (40,.mk 1853293887640061 2 [2,5] [(.mk 92664694382003 2 [2,31,41] [(.mk 36453459631 3
    [2,3,5,7] [(.mk 173587903 5 [2,3,97,298261] [])])])]),
  (47,.mk 1612662151784809 13 [2,3,59,233] [(.mk 4887921461 2 [2,5,61,83,48271] [])]),
  (49,.mk 1979389652864453 2 [2] [(.mk 494847413216113 15 [2,3,11,41,257,6011,14797] [])]),
  (42,.mk 1928670065117989 2 [2,3] [(.mk 160722505426499 2 [2,97,123731] [(.mk 6695707 3
    [2,3,73,15287] [])])]),
  (48,.mk 1870805085264967 6 [2,3,43,2003] [(.mk 3620161009 7 [2,3] [(.mk 25140007 3 [2,3] [(.mk
    1396667 2 [2,571,1223] [])])])]),
  (19,.mk 4942326822300671 11 [2,5,11,31,101,9133] [(.mk 1571239 3 [2,3,53,61] [])]),
  (39,.mk 2418393263698123 2 [2,3] [(.mk 1983103 3 [2,3,11,30047] []),(.mk 203249929 19 [2,3,7]
    [(.mk 1209821 2 [2,5,241,251] [])])]),
  (43,.mk 2166118990202879 29 [2,3607] [(.mk 300266009177 3 [2,7,31,89] [(.mk 1943419 3
    [2,3,323903] [])])]),
  (50,.mk 2841756503797759 3 [2,3,23893,54949,360749] []),
  (46,.mk 2147102004454399 3 [2,3] [(.mk 13253716076879 11 [2] [(.mk 6626858038439 7
    [2,11,26417] [(.mk 11402537 3 [2,431,3307] [])])])]),
  (47,.mk 2217470748632063 5 [2,7,11,17,31,181,691,218459] []),
  (12,.mk 8005917788151169 7 [2,3] [(.mk 2591971 7 [2,3,5,86399] []),(.mk 8043587 2
    [2,257,15649] [])]),
  (43,.mk 2617123284312127 3 [2,3,79] [(.mk 5521357139899 3 [2,3,135211] [(.mk 6805853 2
    [2,1171,1453] [])])]),
  (39,.mk 3151469352047551 3 [2,3,5,241,34141] [(.mk 2553457 5 [2,3,53197] [])]),
  (35,.mk 3803206208862601 17 [2,3,5,131] [(.mk 16128949147 2 [2,3,349] [(.mk 7702459 2
    [2,3,29,44267] [])])]),
  (43,.mk 2930602887971807 5 [2,19,344719] [(.mk 223721723 5 [2,7] [(.mk 15980123 2
    [2,599,13339] [])])]),
  (41,.mk 3274160769657599 19 [2,197,73433] [(.mk 113165099 2 [2] [(.mk 56582549 2
    [2,11,47,27361] [])])]),
  (46,.mk 2883801144298153 5 [2,3,13,677] [(.mk 13652810023 5 [2,3,389,601,9733] [])]),
  (49,.mk 3171277144711231 6 [2,3,5,32917] [(.mk 3211387373 2 [2,19,251,168347] [])]),
  (34,.mk 4761248581667537 3 [2,7,71] [(.mk 598748564093 2 [2,7,79] [(.mk 270681991 3
    [2,3,5,17,43,12343] [])])]),
  (44,.mk 3415131486745663 6 [2,3,19,23,37] [(.mk 35202460333 2 [2,3,13,73,809,3821] [])]),
  (46,.mk 3342330490579711 7 [2,3,5,7,3217] [(.mk 4947422903 5 [2] [(.mk 2473711451 2 [2,5,7]
    [(.mk 7067747 2 [2,7,293,1723] [])])])]),
  (44,.mk 3680561798999213 2 [2,23,59,557] [(.mk 1217360147 2 [2,23] [(.mk 26464351 6
    [2,3,5,11,43,373] [])])]),
  (31,.mk 6178851720641279 7 [2,7,691] [(.mk 638707020947 2 [2] [(.mk 319353510473 3
    [2,17,3463,39887] [])])]),
  (44,.mk 3966201050088191 13 [2,5] [(.mk 396620105008819 2 [2,3,191453] [(.mk 345271951 12
    [2,3,5,255757] [])])]),
  (40,.mk 4762330913426129 6 [2,7,23,331,1453] [(.mk 3843971 2 [2,5,13,29569] [])]),
  (55,.mk 38842229419084457 3 [2,317] [(.mk 15316336521721 31 [2,3,5,13,2543] [(.mk 1286953 5
    [2,3,53623] [])])]),
  (36,.mk 5953674621659231 11 [2,5,23,41] [(.mk 631354678861 6 [2,3,5,389] [(.mk 27050329 7
    [2,3,61,2053] [])])]),
  (45,.mk 4453453819930111 6 [2,3,5,1259,10253] [(.mk 11500031 11 [2,5,79,14557] [])]),
  (38,.mk 5953880780089439 7 [2,7,37,4159,10939,252641] []),
  (22,.mk 11144796856946369 3 [2,7,11,31] [(.mk 10421775743 5 [2,7,823,904511] [])]),
  (29,.mk 8941706068133887 5 [2,3,28901] [(.mk 51565148081 3 [2,5,23] [(.mk 28024537 5 [2,3]
    [(.mk 1167689 3 [2,227,643] [])])])]),
  (35,.mk 7435983607267667 2 [2,11] [(.mk 337999254875803 2 [2,3,13,757] [(.mk 636037543 3
    [2,3,7,271,887] [])])]),
  (34,.mk 8005934968016257 5 [2,3,692389] [(.mk 3345709 6 [2,3,278809] [])]),
  (48,.mk 5223801798487039 3 [2,3,13,2767] [(.mk 24203765063 5 [2,17,937,759739] [])]),
  (50,.mk 5887131308640977 3 [2,47,295259] [(.mk 26514457 13 [2,3] [(.mk 1104769 11 [2,3,7,137]
    [])])]),
  (42,.mk 6658980501203519 11 [2] [(.mk 3501287 5 [2,17,29,53,67] []),(.mk 950933257 5
    [2,3,7,13,33493] [])]),
  (46,.mk 6023974646360159 11 [2,223] [(.mk 13506669610673 3 [2,7,232597,518473] [])])]

set_option maxRecDepth 100000 in
lemma w11 : walk 552 D11 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma l11 : D11.length = 50 := by decide +kernel

def D12 : List (ℕ × Cert) := [
  (44,.mk 6672174640736831 7 [2,5,19,79] [(.mk 444515299183 5 [2,3,127,3271,59447] [])]),
  (42,.mk 7440347294040403 5 [2,3,7,193] [(.mk 305960494039 3 [2,3,2011] [(.mk 25357243 5 [2,3]
    [(.mk 4226207 5 [2,503,4201] [])])])]),
  (43,.mk 7444745340551507 2 [2,13,163,14281] [(.mk 123007127 10 [2,11] [(.mk 5591233 11
    [2,3,17,571] [])])]),
  (42,.mk 8010315834658177 5 [2,3,13,53] [(.mk 30276048601 11 [2,3,5,7,53,45337] [])]),
  (46,.mk 7236394914721337 5 [2,7,13,79,673] [(.mk 26708573 2 [2,11,139,397] [])]),
  (48,.mk 7187156301904841 3 [2,5] [(.mk 179678907547621 2 [2,3,5,13,3121] [(.mk 73808899 10
    [2,3,43,523,547] [])])]),
  (38,.mk 10357471541483849 3 [2] [(.mk 3385997 2 [2,846499] []),(.mk 382364173 5
    [2,3,199,17791] [])]),
  (23,.mk 18552191739781127 5 [2,7,103,3797,17891,189389] []),
  (223,.mk 13479973333575319897333507543509815336818572211270286247318592361671 3
    [2,3,5,17,17959] [(.mk 23574000624862631875822549 2 [2,3,7,97] [(.mk 4705429 19
    [2,3,7,13,31,139] []),(.mk 204956544738623 5 [2,17] [(.mk 6028133668783 7 [2,3,59,821] [(.mk
    20741323 2 [2,3,7,29,17029] [])])])]),(.mk 62431449147324673269129983997664687 6 [2,3,13]
    [(.mk 266801064732156723372350358964379 2 [2,13] [(.mk 10261579412775258591244244575553 3
    [2,7,11,13] [(.mk 2190720937 5 [2,3,269,339331] []),(.mk 10445159113604627 2 [2,648211]
    [(.mk 8056912883 2 [2,113,499,71443] [])])])])])]),
  (36,.mk 12437096045326399 3 [2,3] [(.mk 690949780295911 11 [2,3,5,53] [(.mk 434559610249 13
    [2,3,2339] [(.mk 7741193 3 [2,233,4153] [])])])]),
  (51,.mk 9687749061214547 2 [2,7,29,389,877] [(.mk 69943547 2 [2,107,211,1549] [])]),
  (50,.mk 9131817694989697 5 [2,3,7] [(.mk 3397253606767 5 [2,3] [(.mk 62912103829 6 [2,3,7]
    [(.mk 748953617 3 [2] [(.mk 46809601 7 [2,3,5,23,53] [])])])])]),
  (46,.mk 9694430129520413 2 [2] [(.mk 2423607532380103 3 [2,3,141041] [(.mk 2863951537 5
    [2,3,23,223,11633] [])])]),
  (49,.mk 9504655484684287 3 [2,3,127,173,1087] [(.mk 66329353 7 [2,3,921241] [])]),
  (42,.mk 11995206390589439 17 [2,53,401] [(.mk 282200310323 5 [2,7,10799] [(.mk 1866577 13
    [2,3,37,1051] [])])]),
  (20,.mk 27574512159608831 7 [2,5,13,41,153523] [(.mk 33698237 3 [2,11,13,58913] [])]),
  (35,.mk 16641265302644903 5 [2,19,67579] [(.mk 6480238451 6 [2,5,7,31,53,59,191] [])]),
  (53,.mk 17948904786003967 6 [2,3] [(.mk 5839147 2 [2,3,324397] []),(.mk 512315263 3 [2,3]
    [(.mk 28461959 7 [2,7,43,47279] [])])]),
  (53,.mk 18283955905376599 7 [2,3,2203,717317] [(.mk 1928383 3 [2,3,321397] [])]),
  (35,.mk 18552226091130887 5 [2,7,11,1723,3331] [(.mk 20990143 6 [2,3,29,79,509] [])]),
  (41,.mk 15477785800078603 3 [2,3,7,11,13,97] [(.mk 26567566111 12 [2,3,5,23,1289,3319] [])]),
  (48,.mk 12718502302560319 11 [2,3,11,17,373,13859,66449] []),
  (52,.mk 15648396480122561 6 [2,5,7,11,31,109,661,284341] []),
  (27,.mk 28581055021341959 11 [2,17] [(.mk 840619265333587 2 [2,3,173] [(.mk 809845149647 5
    [2,13,9391,255137] [])])]),
  (65,.mk 36900924096666632531 6 [2,5,11,2521,18191] [(.mk 7315013593 5 [2,3,29,163,21493] [])]),
  (41,.mk 18554390754648071 13 [2,5,7,18797] [(.mk 14101331333 2 [2,11] [(.mk 320484803 5 [2,11]
    [(.mk 14567491 2 [2,3,5,7,19,1217] [])])])]),
  (29,.mk 29623482717045823 3 [2,3,11,229] [(.mk 653334275441 6 [2,5,7,11,37,283,1447] [])]),
  (43,.mk 18560987824414727 5 [2,199,5867] [(.mk 7948806511 7 [2,3,5] [(.mk 264960217 5
    [2,3,73,50411] [])])]),
  (49,.mk 16038536730244363 2 [2,3] [(.mk 891029818346909 2 [2,53,7927] [(.mk 530209517 2 [2,19]
    [(.mk 6976441 11 [2,3,5,19379] [])])])]),
  (51,.mk 17174874873895909 6 [2,3,13,157,15881] [(.mk 44156179 2 [2,3,11,71,349] [])]),
  (51,.mk 17727386590508299 10 [2,3,11] [(.mk 268596766522853 2 [2,43,457] [(.mk 3417087763 3
    [2,3,11,53,108541] [])])]),
  (27,.mk 38035742312742491 6 [2,5,89] [(.mk 5602561 14 [2,3,5,1459] []),(.mk 7628081 3
    [2,5,97,983] [])]),
  (46,.mk 20013973057281311 11 [2,5,97] [(.mk 2118121 7 [2,3,5,19,929] []),(.mk 9741163 2
    [2,3,239,6793] [])]),
  (27,.mk 40841012627412409 7 [2,3] [(.mk 567236286491839 3 [2,3,52579] [(.mk 1798044487 3
    [2,3,7,29] [(.mk 1476227 2 [2,37,19949] [])])])]),
  (54,.mk 34062468949875263 5 [2,13,163] [(.mk 8037392390249 3 [2,13] [(.mk 77282619137 3
    [2,401,752831] [])])]),
  (48,.mk 20958522725591039 7 [2,7,919] [(.mk 1628985133343 5 [2,7,43,229,239,1009] [])]),
  (42,.mk 26607043606436291 10 [2,5,5669] [(.mk 469342804841 3 [2,5,7,13,71,139697] [])]),
  (41,.mk 28583253910379783 5 [2,191,281] [(.mk 266282106821 2 [2,5,79] [(.mk 168532979 2
    [2,29,439,6619] [])])]),
  (53,.mk 28242806050099211 6 [2,5,349,643] [(.mk 12585528103 3 [2,3,7,23,229,56893] [])]),
  (50,.mk 23349775227167251 2 [2,3,5,45317] [(.mk 229001873 3 [2,11] [(.mk 1301147 2
    [2,7,11,17,71] [])])]),
  (27,.mk 52345328942927827 17 [2,3,13,577] [(.mk 387691485157 2 [2,3,101,107,499,1997] [])]),
  (21,.mk 66999033301533169 13 [2,3,11,3539] [(.mk 35855357029 6 [2,3,251,263,45263] [])]),
  (43,.mk 31829827335786617 3 [2,43,1559,8863] [(.mk 6696517 14 [2,3,67,8329] [])]),
  (42,.mk 34182072511251967 3 [2,3,7,157,47161] [(.mk 36639133 5 [2,3,47,167,389] [])]),
  (34,.mk 47071601106109631 7 [2,5,89,139,1867] [(.mk 203802659 2 [2,331,307859] [])]),
  (46,.mk 31891399986942073 5 [2,3] [(.mk 49215123436639 3 [2,3,23] [(.mk 356631329251 2
    [2,3,5,7] [(.mk 7547753 3 [2,59,15991] [])])])]),
  (27,.mk 64683184923811231 3 [2,3,5,7,6581] [(.mk 46803702523 2 [2,3,89] [(.mk 87647383 3
    [2,3,163,29873] [])])]),
  (40,.mk 42319612258930687 5 [2,3,701,40819] [(.mk 246496099 10 [2,3,103,163,2447] [])]),
  (44,.mk 38053334364569179 2 [2,3] [(.mk 6342222394094863 3 [2,3,11,2251] [(.mk 3880872287 5
    [2,1283] [(.mk 1512421 24 [2,3,5,7,13,277] [])])])]),
  (51,.mk 32954843421345977 3 [2,13] [(.mk 316873494436019 2 [2,13] [(.mk 12187442093693 2
    [2,41,821,2741,33023] [])])])]

set_option maxRecDepth 100000 in
lemma w12 : walk 602 D12 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma l12 : D12.length = 50 := by decide +kernel

def D13 : List (ℕ × Cert) := [
  (40,.mk 47072683437868223 7 [2,59,257,777187] [(.mk 1997231 11 [2,5,29,71,97] [])]),
  (50,.mk 35303574371583487 3 [2,3,4651,127807] [(.mk 9898433 3 [2,211,733] [])]),
  (42,.mk 47075981972751551 14 [2,5,7,13] [(.mk 10346369664341 2 [2,5,31,84011,198637] [])]),
  (47,.mk 40981749981550009 17 [2,3,44129] [(.mk 38695028573 2 [2,233] [(.mk 41518271 13
    [2,5,103,173,233] [])])]),
  (9,.mk 160034561092715923 2 [2,3,211,757] [(.mk 18554176709 2 [2] [(.mk 4638544177 10
    [2,3,7,19,726589] [])])]),
  (51,.mk 40287541992210011 2 [2,5,23] [(.mk 5524777 5 [2,3,76733] []),(.mk 31705031 7
    [2,5,7,673] [])]),
  (54,.mk 53433538165294591 3 [2,3,5,16363] [(.mk 108850329331 2 [2,3,5,71,79,646879] [])]),
  (52,.mk 43917584258545919 11 [2] [(.mk 21958792129272959 7 [2,19,139429] [(.mk 4144496129 3
    [2] [(.mk 8094719 19 [2] [(.mk 4047359 7 [2,7,47,6151] [])])])])]),
  (45,.mk 52380513180798931 3 [2,3,5,5867] [(.mk 99199881031 3 [2,3,5,19,2591,67169] [])]),
  (36,.mk 74443934666344391 7 [2,5,7,1033,2927] [(.mk 351729047 5 [2,2477,70999] [])]),
  (43,.mk 60292707509655743 5 [2,11,63929] [(.mk 42869083109 2 [2,19,263,769,2789] [])]),
  (50,.mk 49894911919254289 7 [2,3,17,233] [(.mk 262428005971 3 [2,3,5,13,37,67,173,523] [])]),
  (51,.mk 51020811826096913 3 [2,19,29,47,12007,353627] []),
  (42,.mk 69400299078910463 5 [2,13,1901] [(.mk 1404125340487 3 [2,3,11,463] [(.mk 45949517 2
    [2,53,216743] [])])]),
  (53,.mk 57776211267152657 3 [2,593,161453] [(.mk 37716229 10 [2,3,11,23,41,101] [])]),
  (39,.mk 82696324153529561 3 [2,5,149] [(.mk 13875222173411 2 [2,5,13,41,15259,170603] [])]),
  (47,.mk 64823922277948831 6 [2,3,5,647,1237] [(.mk 2699852699 2 [2,137,157,62761] [])]),
  (19,.mk 177465149261715401 3 [2,5,191,36847] [(.mk 126080401 14 [2,3,5,29,3623] [])]),
  (55,.mk 88374125827674067 2 [2,3] [(.mk 5511001 14 [2,3,5,11,167] []),(.mk 2672658011 6
    [2,5,11] [(.mk 24296891 2 [2,5,997,2437] [])])]),
  (52,.mk 64787511044004031 3 [2,3,5,347,20249] [(.mk 102450889 11 [2,3,19,74891] [])]),
  (38,.mk 101971380528369673 10 [2,3] [(.mk 4248807522015403 3 [2,3,37] [(.mk 708843430433 3
    [2,23,283,569,5981] [])])]),
  (54,.mk 78298309926115519 6 [2,3,83,911] [(.mk 172585644281 12 [2,5,7] [(.mk 616377301 2
    [2,3,5,7,11,26683] [])])]),
  (34,.mk 125619149975367673 10 [2,3,13,43,83,1801] [(.mk 20879483 2 [2,13,803057] [])]),
  (41,.mk 101973304673718281 3 [2,5,11,4339] [(.mk 53412655133 2 [2,113] [(.mk 118169591 7
    [2,5,7,11,43,83] [])])]),
  (42,.mk 101975503696973833 5 [2,3,127,829] [(.mk 40357696121 15 [2,5,7,23,241,26003] [])]),
  (57,.mk 206560863379679231 13 [2,5,19,10259] [(.mk 293550083 2 [2,7,37,73,1109] [])]),
  (47,.mk 91980864919365119 11 [2,253361] [(.mk 181521356719 15 [2,3,13,37,1873,33581] [])]),
  (55,.mk 107905354817467391 7 [2,5,7559,399937] [(.mk 3569333 2 [2,13,83,827] [])]),
  (51,.mk 87892069968525127 3 [2,3,15263] [(.mk 959750922367 5 [2,3,37] [(.mk 480355817 3 [2,59]
    [(.mk 1017703 3 [2,3,7,41,197] [])])])]),
  (13,.mk 328420946087118497 3 [2,23] [(.mk 2024249 3 [2,401,631] []),(.mk 220439339 2 [2,7]
    [(.mk 2249381 2 [2,5,7,16067] [])])]),
  (28,.mk 203621330653828063 3 [2,3,139,259277] [(.mk 941658059 6 [2,11,1637,2377] [])]),
  (35,.mk 165650009420901703 6 [2,3,19853,21323] [(.mk 65217743 5 [2,23] [(.mk 1417777 10
    [2,3,29537] [])])]),
  (53,.mk 100847326685750783 5 [2] [(.mk 50423663342875391 7 [2,5,67,193] [(.mk 389944036369 7
    [2,3] [(.mk 2707944697 5 [2,3,61,68507] [])])])]),
  (48,.mk 113474064180130513 5 [2,3,10301,30097] [(.mk 7625227 2 [2,3,7,181553] [])]),
  (36,.mk 177465217980667849 13 [2,3,7,11] [(.mk 96030962110751 17 [2,5] [(.mk 384123848443 2
    [2,3,83] [(.mk 771333029 2 [2,113] [(.mk 1706489 3 [2,7,31,983] [])])])])]),
  (53,.mk 110978304905203721 3 [2,5,189041] [(.mk 14676486173 2 [2,17,1423,151673] [])]),
  (54,.mk 119985504159944713 5 [2,3,29,103] [(.mk 1673718114049 13 [2,3,37] [(.mk 58900553 3 [2]
    [(.mk 7362569 3 [2,223,4127] [])])])]),
  (49,.mk 126182082748919801 3 [2,5,23] [(.mk 27430887554113 10 [2,3,7,17029] [(.mk 1198537 5
    [2,3,49939] [])])]),
  (52,.mk 121698489925962221 2 [2,5,23,61,216859] [(.mk 19999543 3 [2,3] [(.mk 3333257 3
    [2,37,11261] [])])]),
  (58,.mk 386708661575161433 3 [2,13,37,173,3121] [(.mk 186126823 5 [2,3,7,6079] [])]),
  (42,.mk 177469547307702217 10 [2,3,7,19,601,245983,376081] []),
  (35,.mk 233537824442901247 5 [2,3,223,239] [(.mk 730303220453 2 [2,13,9689] [(.mk 1449509 2
    [2,362377] [])])]),
  (54,.mk 143633531304980473 5 [2,3,7,373,1171] [(.mk 1957405613 2 [2,19] [(.mk 25755337 10
    [2,3,19,67,281] [])])]),
  (52,.mk 143880636009105407 5 [2] [(.mk 10669003 5 [2,3,163,10909] []),(.mk 6742927901 2
    [2,5,229,277,1063] [])]),
  (55,.mk 166079371428946687 3 [2,3] [(.mk 3720251 2 [2,5,23,647] []),(.mk 7440330031 3
    [2,3,5,7,23,220063] [])]),
  (49,.mk 166212925014584647 3 [2,3,11,161323] [(.mk 5203592899 2 [2,3,7,307,403567] [])]),
  (1,.mk 870734084093744243 2 [2,179] [(.mk 23690461 13 [2,3,5,23,17167] []),(.mk 102666559 3
    [2,3] [(.mk 17111093 2 [2,379,11287] [])])]),
  (38,.mk 258757710328104959 11 [2,17,53,229,809] [(.mk 3384691 7 [2,3,5,257,439] [])]),
  (48,.mk 190385061619369753 5 [2,3,72031] [(.mk 4078856429 2 [2,223] [(.mk 4572709 2
    [2,3,7,54437] [])])]),
  (48,.mk 197030374652714903 5 [2,13,4241,19753] [(.mk 90460399 6 [2,3,7] [(.mk 2153819 2
    [2,31,34739] [])])])]

set_option maxRecDepth 100000 in
lemma w13 : walk 652 D13 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma l13 : D13.length = 50 := by decide +kernel

def D14 : List (ℕ × Cert) := [
  (32,.mk 351492978553174207 5 [2,3,7] [(.mk 929875604638027 2 [2,3] [(.mk 154979267439671 11
    [2,5] [(.mk 15497926743967 5 [2,3,59,1213] [(.mk 36091883 2 [2,1907,9463] [])])])])]),
  (7,.mk 842223196321956991 3 [2,3,5,121507] [(.mk 77016431273 5 [2,11] [(.mk 79562429 3
    [2,11,23,29,2711] [])])]),
  (45,.mk 241699918124200381 6 [2,3,5,13,3797,218887,372839] []),
  (56,.mk 243515611713588671 7 [2,5,31,113] [(.mk 6951630365789 2 [2] [(.mk 1737907591447 6
    [2,3,13] [(.mk 7426955519 7 [2,59] [(.mk 62940301 10 [2,3,5,209801] [])])])])]),
  (38,.mk 328421220965017249 7 [2,3,43] [(.mk 79559404303541 2 [2,5,7] [(.mk 568281459311 11
    [2,5,19,29,83,347,3581] [])])]),
  (47,.mk 250208952514752527 5 [2,19,173,1523] [(.mk 24990401963 2 [2,1117] [(.mk 11186393 3
    [2,7,53,3769] [])])]),
  (18,.mk 689390307433537393 10 [2,3,23,367,1129,1699,2417] []),
  (48,.mk 259038910426908671 11 [2,5,211,580717] [(.mk 211406341 2 [2,3,5,23,307,499] [])]),
  (50,.mk 251194114933239823 3 [2,3,37,1997,4651] [(.mk 121823783 5 [2,19,168731] [])]),
  (51,.mk 252320014840082447 5 [2] [(.mk 126160007420041223 5 [2,103,23201] [(.mk 26396587237 2
    [2,3,151] [(.mk 14567653 2 [2,3,11,36787] [])])])]),
  (33,.mk 476517663772349951 11 [2,5] [(.mk 9530353275446999 7 [2,21611] [(.mk 220497739009 13
    [2,3] [(.mk 287106431 34 [2,5,13,397,5563] [])])])]),
  (47,.mk 306973917390221311 6 [2,3,5,179] [(.mk 57164602865963 2 [2] [(.mk 28582301432981 2
    [2,5,77929] [(.mk 18338681 3 [2,5,37,12391] [])])])]),
  (54,.mk 268082613535879183 13 [2,3] [(.mk 55694267 2 [2] [(.mk 27847133 2 [2,197,35339]
    [])]),(.mk 802244791 3 [2,3,5,17,19,9199] [])]),
  (19,.mk 842223196322481151 6 [2,3,5,17,163] [(.mk 75047399773 2 [2,3,4273] [(.mk 1463597 2
    [2,367,997] [])])]),
  (53,.mk 286038605782884061 2 [2,3,5,44701] [(.mk 35549615567 5 [2] [(.mk 17774807783 5 [2,569]
    [(.mk 15619339 7 [2,3,7,5903] [])])])]),
  (31,.mk 602957999268078079 6 [2,3,19] [(.mk 5289105256737527 5 [2,7] [(.mk 2742227 2 [2] [(.mk
    1371113 3 [2,367,467] [])]),(.mk 137768767 3 [2,3] [(.mk 22961461 6 [2,3,5,37,10343]
    [])])])]),
  (54,.mk 304650494267109701 3 [2,5,1789,559667] [(.mk 3042719 7 [2,7,217337] [])]),
  (2,.mk 1686446284022472881 3 [2,5,187963] [(.mk 112152809597 2 [2,67723,414013] [])]),
  (57,.mk 421146594603998941 2 [2,3,5] [(.mk 7019109910066649 3 [2,179] [(.mk 4901613065689 11
    [2,3,113,743] [(.mk 2432543 5 [2,7,239,727] [])])])]),
  (53,.mk 337428145341851297 3 [2,6199] [(.mk 1701021058547 2 [2,19,117329,381523] [])]),
  (55,.mk 353476315784753431 6 [2,3,5,73] [(.mk 161404710403997 2 [2,41,43,251,1049,86927] [])]),
  (33,.mk 689390316023209841 3 [2,5,13,353] [(.mk 1877833722007 5 [2,3,11,79] [(.mk 120050743 3
    [2,3,7,563,5077] [])])]),
  (45,.mk 476552839554504191 17 [2,5] [(.mk 47655283955450419 2 [2,3,13,47,191,281,827,10847]
    [])]),
  (54,.mk 381630901047073523 2 [2,13,199,269,3191] [(.mk 85928657 3 [2,11,488231] [])]),
  (58,.mk 616651322238822049 23 [2,3,17] [(.mk 1305013 5 [2,3,108751] []),(.mk 289537403 2
    [2,7,11,223,8431] [])]),
  (28,.mk 930619504844652031 12 [2,3,5] [(.mk 31020650161488401 3 [2,5,7,109] [(.mk 2074293883 2
    [2,3] [(.mk 115238549 2 [2,47,612971] [])])])]),
  (51,.mk 447685600617918629 2 [2,7,17,1297,10399] [(.mk 69732401 3 [2,5,174331] [])]),
  (59,.mk 927953726561630399 7 [2,7,25169,118259] [(.mk 22268867 2 [2,71,156823] [])]),
  (18,.mk 1430764284784744447 5 [2,3,127,606659] [(.mk 3095055737 3 [2,163,239,9931] [])]),
  (49,.mk 527725532282569909 6 [2,3,7,47,197] [(.mk 678523254443 2 [2,11,16787,167023] [])]),
  (54,.mk 478733595321399149 2 [2,2791,49811] [(.mk 860892287 5 [2,101] [(.mk 4261843 3
    [2,3,13,467] [])])]),
  (36,.mk 870734152813220977 5 [2,3,7,17,421] [(.mk 3042764377 5 [2,3] [(.mk 126781849 7
    [2,3,21739] [])])]),
  (57,.mk 589548988880089253 2 [2,7,23,887,251567] [(.mk 4102577 3 [2,17,15083] [])]),
  (49,.mk 603520947074015743 3 [2,3,19,331,1733,2063] [(.mk 4473647 5 [2] [(.mk 2236823 5
    [2,7,159773] [])])]),
  (59,.mk 1021894553107656869 2 [2,17,71,331,6047] [(.mk 105747683 2 [2] [(.mk 52873841 3
    [2,5,660923] [])])]),
  (114,.mk 20769187434139310583517886349279743 5 [2,13,137,3863] [(.mk 10523917 2
    [2,3,13,113,199] []),(.mk 143424540834343798121 15 [2,5,7,13,19,14249,89153] [(.mk 1632481
    13 [2,3,5,19,179] [])])]),
  (40,.mk 900190417619268383 5 [2,65719] [(.mk 6848783590889 3 [2,173,347] [(.mk 14260931 6
    [2,5,31,179,257] [])])]),
  (65,.mk 37295983451843703751 12 [2,3,5,137,509,28439] [(.mk 5015083 3 [2,3,835847] [])]),
  (53,.mk 632522252302571231 37 [2,5,419] [(.mk 150959964750017 3 [2,273059] [(.mk 8638241 3
    [2,5,13,4153] [])])]),
  (50,.mk 713952967984731583 3 [2,3] [(.mk 118992161330788597 2 [2,3] [(.mk 13382773 2
    [2,3,13,6599] []),(.mk 740953571 7 [2,5,7] [(.mk 10585051 7 [2,3,5,7,17,593] [])])])]),
  (47,.mk 814767727498399511 7 [2,5,11,31] [(.mk 238934817448211 2 [2,5,13,11657] [(.mk
    157670081 3 [2,5,492719] [])])]),
  (48,.mk 814908464986754839 3 [2,3,7,19,73,337,359,1013,114143] []),
  (53,.mk 721834267332629951 11 [2,5,53,227,284227] [(.mk 4221827 2 [2,7,43,7013] [])]),
  (38,.mk 1213166975608070143 3 [2,3,11] [(.mk 18381317812243487 5 [2,37,197] [(.mk
    1260894348487 3 [2,3,21863] [(.mk 3204029 2 [2,801007] [])])])]),
  (57,.mk 810823666016636927 5 [2,23,383] [(.mk 46022458055207 5 [2,566183] [(.mk 40642741 2
    [2,3,5,43,59,89] [])])]),
  (52,.mk 819130589637414679 3 [2,3,13,31,43,139] [(.mk 37263563 2 [2,7,1171,2273] [])]),
  (17,.mk 2664600634797375499 2 [2,3,7,47,71,53939] [(.mk 7499389 2 [2,3,13,48073] [])]),
  (59,.mk 1265851059736698737 3 [2,7,29,71,463] [(.mk 11855701309 6 [2,3,11,47] [(.mk 1910977 10
    [2,3,37,269] [])])]),
  (52,.mk 904692917735011103 5 [2] [(.mk 3037823 5 [2,73,20807] []),(.mk 148904810737 15
    [2,3,11] [(.mk 282016687 3 [2,3,7,71,94573] [])])]),
  (57,.mk 932031901507577617 5 [2,3,47,53,6197] [(.mk 46587623 5 [2,47,495613] [])])]

set_option maxRecDepth 100000 in
lemma w14 : walk 702 D14 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma l14 : D14.length = 50 := by decide +kernel

def D15 : List (ℕ × Cert) := [
  (30,.mk 1986718027487823359 7 [2,31,73613] [(.mk 435301361893 2 [2,3] [(.mk 12091704497 3
    [2,59] [(.mk 12809009 3 [2,181,4423] [])])])]),
  (49,.mk 1099098550783326271 3 [2,3,5,47,3529,49043] [(.mk 4503901 6 [2,3,5,15013] [])]),
  (55,.mk 966648301595180543 5 [2,13,587,1237,4397] [(.mk 11644769 3 [2,103,3533] [])]),
  (53,.mk 1037087781779306911 11 [2,3,5,2707,5827] [(.mk 2191598473 10 [2,3,7,19,109,6299] [])]),
  (57,.mk 1074734692652072447 5 [2,23] [(.mk 23363797666349401 23 [2,3,5,13,212461] [(.mk
    14098393 5 [2,3,7,11,2543] [])])]),
  (44,.mk 1478677677953014463 7 [2,7,11,17,19] [(.mk 1564576031219 2 [2,113,1223] [(.mk 5660591
    19 [2,5,13,43543] [])])]),
  (57,.mk 1138647231268577501 2 [2,5,41,541] [(.mk 20533740251 6 [2,5,139,590899] [])]),
  (42,.mk 1686450682068983981 2 [2,5,43,102871] [(.mk 19062604283 2 [2,139,277,247547] [])]),
  (39,.mk 1922749694322926923 5 [2,3] [(.mk 35606475820794943 5 [2,3,7,758159] [(.mk 5916401 3
    [2,5,7,2113] [])])]),
  (37,.mk 2120971828494303397 2 [2,3,19,2851,24137] [(.mk 45060737 5 [2,7,50291] [])]),
  (48,.mk 1528406549029519241 3 [2,5,17,757] [(.mk 2969163394649 3 [2,11,109063,309367] [])]),
  (55,.mk 1289948073289993981 6 [2,3,5,23909] [(.mk 299735588479 3 [2,3,317,499,315811] [])]),
  (53,.mk 1393396084894155571 2 [2,3,5] [(.mk 15482178721046173 2 [2,3,134219] [(.mk 9612510599
    19 [2,41] [(.mk 117225739 2 [2,3,7,6329] [])])])]),
  (20,.mk 4192347410250657701 3 [2,5,7,59,71] [(.mk 1429712993299 2 [2,3,441563,539641] [])]),
  (54,.mk 1448778683293964287 3 [2,3,11,2671] [(.mk 8218342258001 3 [2,5,7,397,419,3529] [])]),
  (47,.mk 1860939770018875199 11 [2,113] [(.mk 8234246769995023 3 [2,3,7] [(.mk 28007642074813 2
    [2,3,593] [(.mk 3935868757 5 [2,3,151] [(.mk 2172113 3 [2,135757] [])])])])]),
  (30,.mk 3344034897176243317 2 [2,3,395849] [(.mk 703979484007 3 [2,3,157,10771,69383] [])]),
  (28,.mk 3684730424030044651 2 [2,3,5,577,1301] [(.mk 3635957867 2 [2,73,3313,7517] [])]),
  (71,.mk 2362113860939398823423 5 [2,11,29,41] [(.mk 90301776165586009 11 [2,3,19] [(.mk
    66010070296481 3 [2,5] [(.mk 412562939353 5 [2,3,79,223,229,4261] [])])])]),
  (17,.mk 5598124234742631121 7 [2,3,5,733,486907] [(.mk 65355373 2 [2,3] [(.mk 1815427 2
    [2,3,33619] [])])]),
  (51,.mk 1925000944380798283 22 [2,3,37,1021] [(.mk 2830942025837 2 [2,151,863] [(.mk 5431043 2
    [2] [(.mk 2715521 3 [2,5,4243] [])])])]),
  (27,.mk 4329595781456099587 2 [2,3,73] [(.mk 16547963 2 [2] [(.mk 8273981 2 [2,5,11,13,263]
    [])]),(.mk 597349769 3 [2] [(.mk 74668721 6 [2,5,7,133337] [])])]),
  (53,.mk 1931756343821854027 3 [2,3,389] [(.mk 827659101894539 2 [2] [(.mk 413829550947269 2
    [2,17,103] [(.mk 59084744567 5 [2,97] [(.mk 304560539 2 [2,19,113,3733] [])])])])]),
  (58,.mk 1974676660174184621 2 [2,5,103,107] [(.mk 8958700028011 2 [2,3,5,19,23] [(.mk
    683348591 7 [2,5] [(.mk 68334859 3 [2,3,1229,3089] [])])])]),
  (29,.mk 4471243846735102133 2 [2,6101] [(.mk 183217662954233 3 [2,19,31,379] [(.mk 102594209 3
    [2,179,17911] [])])]),
  (61,.mk 3937808471581646719 6 [2,3,7,28759,55807] [(.mk 58417483 2 [2,3] [(.mk 9736247 5
    [2,13,19,19709] [])])]),
  (57,.mk 2066864332642968907 5 [2,3,23] [(.mk 1664141974752793 5 [2,3,12907,52981,101399] [])]),
  (40,.mk 3454022134180299901 2 [2,3,5,2927] [(.mk 1006651 3 [2,3,5,2237] []),(.mk 3907529 3
    [2,488441] [])]),
  (31,.mk 4768295740791978277 5 [2,3,7,23081,385127] [(.mk 2128649 3 [2,266081] [])]),
  (68,.mk 296626565265119795903 5 [2,7,17,2797,5443,204439,400441] []),
  (60,.mk 3139639531020928511 7 [2,5,31,71,83,19001] [(.mk 90449297 3 [2,7,43,2683] [])]),
  (44,.mk 3454038626854716541 6 [2,3,5,571] [(.mk 33606135696193 5 [2,3,433,4517,89491] [])]),
  (74,.mk 18890805418067895209873 3 [2,13,43,304511] [(.mk 6936105633833 3 [2,157] [(.mk
    5522377097 3 [2,23] [(.mk 30012919 15 [2,3,13,67,5743] [])])])]),
  (51,.mk 2939641868906481031 3 [2,3,5,101] [(.mk 20406229 2 [2,3,19,89501] []),(.mk 47543269 2
    [2,3,911,4349] [])]),
  (48,.mk 3344316371079212149 6 [2,3,17,131,79697] [(.mk 1570232341 6 [2,3,5,89,98017] [])]),
  (40,.mk 4471244945709858997 2 [2,3,67] [(.mk 83003730335447 5 [2,29] [(.mk 1431098798887 3
    [2,3] [(.mk 8833943203 3 [2,3,7,179] [(.mk 1175039 13 [2,587519] [])])])])]),
  (40,.mk 4617430813338258623 5 [2,7,19,373,530531] [(.mk 87720109 2 [2,3,7] [(.mk 1044287 5
    [2,179,2917] [])])]),
  (46,.mk 3930588168588238847 5 [2,13,17,31] [(.mk 286862368164373 2 [2,3,7,11,13,139] [(.mk
    19089781 10 [2,3,5,37,8599] [])])]),
  (52,.mk 3348538495729871989 2 [2,3,19] [(.mk 14686572349692421 6 [2,3,5] [(.mk 2673767 5 [2]
    [(.mk 1336883 2 [2,199,3359] [])]),(.mk 91547321 3 [2,5,19,163,739] [])])]),
  (18,.mk 10251877366750164121 26 [2,3,5,199] [(.mk 47700899715011 2 [2,5,167,1699] [(.mk
    16811897 5 [2,23,91369] [])])]),
  (78,.mk 302232983028731346485129 3 [2,301949] [(.mk 125117562497611909 6 [2,3,7,53,101,281]
    [(.mk 990228509 2 [2] [(.mk 247557127 3 [2,3,107,167,2309] [])])])]),
  (54,.mk 3472035433178154109 6 [2,3,7,19,79] [(.mk 1449340971173 2 [2,29,61,11887,17231] [])]),
  (52,.mk 3810184070056819391 19 [2,5,13,17,227] [(.mk 7595000837317 2 [2,3,3019] [(.mk 7764611
    2 [2,5,7,110923] [])])]),
  (95,.mk 39614081258094225017151757211 2 [2,5] [(.mk 535752177853 2 [2,3,5231] [(.mk 8534891 6
    [2,5,7,13,83,113] [])]),(.mk 7394105501697757 2 [2,3] [(.mk 2562317 2 [2,640579] []),(.mk
    240475889 3 [2,29,277,1871] [])])]),
  (54,.mk 3823694868938930879 11 [2,223] [(.mk 4812851 2 [2,5,7,13751] []),(.mk 1781336443 2
    [2,3] [(.mk 296889407 10 [2,11,37,569,641] [])])]),
  (46,.mk 5084730044419453223 5 [2,17,31,3391,46703] [(.mk 30461741 3 [2,5] [(.mk 1523087 5
    [2,761543] [])])]),
  (57,.mk 3828845611837465067 2 [2,31,179,7001,18919] [(.mk 2604743 5 [2,7,3797] [])]),
  (46,.mk 5421634723200552223 3 [2,3,61] [(.mk 2023811 10 [2,5,202381] []),(.mk 7319462947 2
    [2,3,29,59,712981] [])]),
  (43,.mk 6162306731712729617 3 [2,36713] [(.mk 10490675529977 3 [2,34747] [(.mk 37739501 2
    [2,5,75479] [])])]),
  (23,.mk 12006848903059963903 5 [2,3,251] [(.mk 7972675234435567 3 [2,3] [(.mk 147642133971029
    2 [2] [(.mk 5847103 3 [2,3,324839] []),(.mk 6312619 3 [2,3,13,53,509] [])])])])]

set_option maxRecDepth 100000 in
lemma w15 : walk 752 D15 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma l15 : D15.length = 50 := by decide +kernel

def D16 : List (ℕ × Cert) := [
  (37,.mk 7953406866924703231 13 [2,3,5] [(.mk 265113562230823441 19 [2,3,5,47,3229] [(.mk
    7278716437 2 [2,3,23,977,26993] [])])]),
  (57,.mk 4473710969397737731 3 [2,3,5,13] [(.mk 11471053767686507 2 [2,7,41,53] [(.mk
    377064419423 5 [2,17] [(.mk 11090129983 3 [2,3] [(.mk 1848354997 6 [2,3,67] [(.mk 2298949 2
    [2,3,191579] [])])])])])]),
  (51,.mk 5423816154270059807 5 [2,13,5351,463501] [(.mk 84109681 11 [2,3,5,116819] [])]),
  (62,.mk 8542203818271449087 5 [2,17] [(.mk 251241288772689679 3 [2,3,487,249499] [(.mk
    344621201 6 [2,5,7,11,67,167] [])])]),
  (76,.mk 75560443036278202858487 5 [2] [(.mk 2005037 3 [2,11,45569] []),(.mk 18842655531114439
    3 [2,3,29,43,137] [(.mk 18382468807 3 [2,3,13] [(.mk 26185853 2 [2,7,11,59,131] [])])])]),
  (53,.mk 5607131433997241041 23 [2,3,5,17] [(.mk 14335759 6 [2,3,53,5009] []),(.mk 95864957 3
    [2,11,19,114671] [])]),
  (55,.mk 5457593151475338527 5 [2] [(.mk 1302827 2 [2,7,93059] []),(.mk 2094519514669 2 [2,3,7]
    [(.mk 24934756127 5 [2,7] [(.mk 36348041 6 [2,5,17,53453] [])])])]),
  (40,.mk 9031249711121056753 5 [2,3] [(.mk 1308841 11 [2,3,5,13,839] []),(.mk 143753928589 6
    [2,3] [(.mk 3993164683 2 [2,3,13] [(.mk 51194419 3 [2,3,11,59,13147] [])])])]),
  (46,.mk 7704361707819681343 3 [2,3] [(.mk 1284060284636613557 2 [2,13187] [(.mk 24343298032847
    5 [2,13,79,241] [(.mk 49176989 2 [2,7,17,14759] [])])])]),
  (55,.mk 6004341262058047487 5 [2] [(.mk 3002170631029023743 5 [2,113,652019] [(.mk 20373548693
    2 [2,7,281,369917] [])])]),
  (119,.mk 664613997892457937213968030520103621 6 [2,3,5,7] [(.mk 306981969509 2
    [2,258539,296843] []),(.mk 5154746655731309007829 2 [2,3,89,1747,18061] [(.mk 152968277113 5
    [2,3,7,31,103,191,1493] [])])]),
  (37,.mk 11272092075936190871 7 [2,5,7,53] [(.mk 35156083 2 [2,3,13,450719] []),(.mk 86423159 7
    [2] [(.mk 43211579 2 [2,79,181,1511] [])])]),
  (49,.mk 7953969679439171071 13 [2,3,5,223] [(.mk 1235659 2 [2,3,41,5023] []),(.mk 962186317 6
    [2,3,7,13,863,1021] [])]),
  (40,.mk 10921428672244895743 3 [2,3,7,31,47,653,1483] [(.mk 184296157 6 [2,3,11] [(.mk 1396183
    3 [2,3,47,4951] [])])]),
  (51,.mk 7955658529299435007 5 [2,3,13,367,1601] [(.mk 6429250853 2 [2] [(.mk 1607312713 10
    [2,3,1201,55763] [])])]),
  (15,.mk 25462143909222942541 2 [2,3,5] [(.mk 7204801 11 [2,3,5,19,79] []),(.mk 58900872509 2
    [2,107] [(.mk 137618861 2 [2,5] [(.mk 6880943 5 [2,877,3923] [])])])]),
  (56,.mk 7300843742252102453 2 [2,109,57829] [(.mk 289561542733 6 [2,3,7,11,41] [(.mk 2547791
    11 [2,5,7,17,2141] [])])]),
  (32,.mk 15937437899792908351 3 [2,3,5,11027] [(.mk 3211800912869 2 [2,1093,9689,75821] [])]),
  (55,.mk 7989435526504713727 3 [2,3,101,197,184577] [(.mk 362576509 19 [2,3,7,23,187669] [])]),
  (76,.mk 75562056073324573028261 2 [2,5,83,251] [(.mk 181351836205358261 2 [2,5,13,19,41] [(.mk
    895387756519 6 [2,3,107,1021,455333] [])])]),
  (54,.mk 8767091004062312993 5 [2,7,29] [(.mk 1349613762940627 5 [2,3,103] [(.mk 2183841040357
    5 [2,3,17,19] [(.mk 187808827 3 [2,3,17,263,7001] [])])])]),
  (49,.mk 10582025734304596799 13 [2] [(.mk 1043843 2 [2,71,7351] []),(.mk 5068782247093 2
    [2,3,331] [(.mk 1276128461 2 [2,5,17,1231,3049] [])])]),
  (40,.mk 14504347452493200391 6 [2,3,5,11,47,563,7829] [(.mk 19287637 5 [2,3,709,2267] [])]),
  (55,.mk 9358363440339184693 2 [2,3] [(.mk 17513807 5 [2,41,137,1559] []),(.mk 14842834571 2
    [2,5,103,353,40823] [])]),
  (60,.mk 9363333175472554627 13 [2,3,271,1693,69163] [(.mk 49178939 2 [2,67,367007] [])]),
  (52,.mk 10925931172360638463 3 [2,3,7] [(.mk 37163031198505573 2 [2,3,14621] [(.mk
    211813095311 11 [2,5,811,4441,5881] [])])]),
  (24,.mk 27094753342509621247 3 [2,3,467,1181,14831] [(.mk 20447159 13 [2,17,59,10193] [])]),
  (63,.mk 17433783707720483459 2 [2,277] [(.mk 14470207 5 [2,3,73,33037] []),(.mk 2174739011 2
    [2,5,23,37,255551] [])]),
  (22,.mk 30673839149674354687 3 [2,3,13,3359] [(.mk 2335231 3 [2,3,5,31] []),(.mk 50134153 5
    [2,3,911,2293] [])]),
  (61,.mk 11628177652533914677 6 [2,3,29,9677] [(.mk 42629148151 3 [2,3,5,17,53,315421] [])]),
  (58,.mk 10869693160502887231 3 [2,3,5,13,193,11633] [(.mk 12413768453 2 [2] [(.mk 3103442113 5
    [2,3,3833,4217] [])])]),
  (49,.mk 14504909302934993927 5 [2,197] [(.mk 1233431 11 [2,5,11,11213] []),(.mk 29847223409 3
    [2,17,991,110729] [])]),
  (60,.mk 11734384288958022463 3 [2,3] [(.mk 1955730714826337077 2 [2,3,338197] [(.mk
    481901257459 3 [2,3,3461] [(.mk 7735421 3 [2,5,7,11,5023] [])])])]),
  (43,.mk 18640242039214510721 3 [2,5,251,541] [(.mk 214486808303 5 [2,13,29,71,138157] [])]),
  (10,.mk 53414010211976078783 5 [2,13,601,8719] [(.mk 392049304253 2 [2,19,23,53] [(.mk 4231783
    5 [2,3,235099] [])])]),
  (56,.mk 13269865965711796223 5 [2,107] [(.mk 62008719465942973 2 [2,3,421207] [(.mk 4089353761
    7 [2,3,5,229,12401] [])])]),
  (39,.mk 23192541123818220887 5 [2,61,27793,170293] [(.mk 40165787 2 [2] [(.mk 20082893 2
    [2,43,59,1979] [])])]),
  (3,.mk 72507187591051510987 3 [2,3,13,292573] [(.mk 3177256028719 3 [2,3,17,23] [(.mk
    1354329083 2 [2,19] [(.mk 35640239 13 [2,19,937901] [])])])]),
  (13,.mk 55076044155484170239 7 [2,7,47] [(.mk 83702194765173511 3 [2,3,5,23,1607] [(.mk
    75486949997 2 [2] [(.mk 18871737499 2 [2,3,19,23,104311] [])])])]),
  (54,.mk 15955452294007423039 6 [2,3,179717,304663] [(.mk 48567863 5 [2,7,41,191,443] [])]),
  (55,.mk 15973466692516905023 5 [2,11,37,479,14051] [(.mk 2915627437 2 [2,3] [(.mk 80989651 13
    [2,3,5,7,3673] [])])]),
  (37,.mk 28829883456457371671 19 [2,5,19,1567] [(.mk 96832309328779 2 [2,3,33181] [(.mk
    486384323 2 [2,257,946273] [])])]),
  (35,.mk 31638700461965407621 6 [2,3,5,179,409,65357] [(.mk 110204401 13 [2,3,5,91837] [])]),
  (46,.mk 23192610942806584663 6 [2,3,23] [(.mk 168062398136279599 6
    [2,3,7,2131,7013,8623,31051] [])]),
  (59,.mk 16513898647801364543 5 [2,191,9721,76837] [(.mk 57876853 2 [2,3,11,463,947] [])]),
  (77,.mk 151125049786471967058997 14 [2,3,11,13,13397] [(.mk 6573726269409373 6 [2,3] [(.mk
    547810522450781 2 [2,5] [(.mk 27390526122539 2 [2,109] [(.mk 125644615241 3 [2,5,17] [(.mk
    184771493 2 [2,433,106681] [])])])])])]),
  (61,.mk 18243280904711635007 10 [2,13,1601,28771,90019,169219] []),
  (27,.mk 47243995293352150207 5 [2,3,277,415949] [(.mk 22780028279 7 [2,7,997] [(.mk 1632041 3
    [2,5,40801] [])])]),
  (76,.mk 75568445188698674594623 3 [2,3,23] [(.mk 23808583865374503653 2 [2,227,3677] [(.mk
    7131059924047 3 [2,3,1093,14843,73259] [])])]),
  (53,.mk 22490045850470047103 5 [2,11] [(.mk 1022274811385002141 2 [2,3,5,7,419] [(.mk
    5809039728293 2 [2,19,31,41,103,583859] [])])])]

set_option maxRecDepth 100000 in
lemma w16 : walk 802 D16 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma l16 : D16.length = 50 := by decide +kernel

def D17 : List (ℕ × Cert) := [
  (48,.mk 27095034817469554687 3 [2,3,23,3643,33119] [(.mk 542441597 2 [2,31,1307,3347] [])]),
  (42,.mk 33658558884146349823 5 [2,3,31,71,3571,631453] [(.mk 1130299 2 [2,3,13,43,337] [])]),
  (41,.mk 35804711047458355711 7 [2,3,5,269,11467] [(.mk 386916121759 6 [2,3,31,73] [(.mk
    28495811 2 [2,5,7,407083] [])])]),
  (21,.mk 68217812991144167231 31 [2,5,11,7331] [(.mk 84594453182803 2 [2,3,41,61483] [(.mk
    1864363 2 [2,3,310727] [])])]),
  (47,.mk 31638841165094024581 6 [2,3,5] [(.mk 527314019418233743 3
    [2,3,79,1187,1481,11827,53507] [])]),
  (56,.mk 24754470204319322501 2 [2,5,11,103,317,643,4021,10663] []),
  (59,.mk 23769001326365830487 5 [2,7,103573] [(.mk 16392165999113 3 [2] [(.mk 2049020749889 3
    [2,7,223,1277,16061] [])])]),
  (21,.mk 77060813993995422037 2 [2,3] [(.mk 65491549 2 [2,3,17,321037] []),(.mk 98054399347 2
    [2,3,97789,167119] [])]),
  (61,.mk 25498383583276100951 11 [2,5,29,379,769,43889] [(.mk 1374749 2 [2,343687] [])]),
  (95,.mk 39614081265342580467637682819 2 [2,101] [(.mk 196109313194765249839790509 2 [2,3,89]
    [(.mk 773469181 6 [2,3,5,11,113,3457] []),(.mk 237401769766901 2 [2,5,269,479] [(.mk
    18424519 3 [2,3,7,23,19073] [])])])]),
  (12,.mk 110894325959908712447 5 [2,29,307] [(.mk 1004401 11 [2,3,5,31] []),(.mk 213814829 2
    [2,19] [(.mk 2813353 15 [2,3,117223] [])])]),
  (59,.mk 27671214094796267519 17 [2,23,133499] [(.mk 4506012273467 2 [2,11,17,97,107,367,3163]
    [])]),
  (38,.mk 53414010486853984703 5 [2,7,17] [(.mk 224428615490983129 13 [2,3,2251,26041] [(.mk
    159526867 2 [2,3,67,396833] [])])]),
  (64,.mk 43129156683990946181 2 [2,5] [(.mk 2261197 2 [2,3,7,997] []),(.mk 953679769697 3
    [2,15937] [(.mk 1870019 2 [2,19,49211] [])])]),
  (58,.mk 30962069525821872127 6 [2,3,13,268819] [(.mk 1476642682643 2 [2,73,36793,274889] [])]),
  (37,.mk 60372424325760912191 7 [2,5,7,173,883] [(.mk 5645907636563 2 [2,3457] [(.mk 816590633
    6 [2,11,13,691,1033] [])])]),
  (60,.mk 31826760654277007359 3 [2,3,47,353,26821,65203,182821] []),
  (45,.mk 50236214194888943549 2 [2,23,52861] [(.mk 10329842539229 2 [2] [(.mk 2582460634807 3
    [2,3,13,59] [(.mk 62351167 3 [2,3,137,75853] [])])])]),
  (62,.mk 35285525168097548287 3 [2,3] [(.mk 653435651261065709 3 [2,7,17,168083] [(.mk
    480422303 5 [2] [(.mk 240211151 11 [2,5,191,25153] [])])])]),
  (49,.mk 47244558243171353791 6 [2,3,5,11,29] [(.mk 4936735448607247 3 [2,3,1723] [(.mk
    477532931767 3 [2,3,11] [(.mk 7235347451 6 [2,5] [(.mk 144706949 2 [2,191,189407]
    [])])])])]),
  (28,.mk 92471488522842970111 3 [2,3,5,22549] [(.mk 136697101900813 2 [2,3,3217] [(.mk
    393445417 10 [2,3,7,13,17,10597] [])])]),
  (29,.mk 92471488523111405567 5 [2,317,163171,307267] [(.mk 2909107 3 [2,3,29,5573] [])]),
  (56,.mk 41846630275326240323 2 [2,7,23,8783] [(.mk 14796593318447 5 [2] [(.mk 7398296659223 5
    [2,7,281] [(.mk 1880604133 5 [2,3,11,151,94351] [])])])]),
  (41,.mk 68217815190165325631 7 [2,5,11,47,293,15307] [(.mk 2942046689 3 [2,7] [(.mk 13134137 3
    [2,1201,1367] [])])]),
  (37,.mk 79441670286290107583 7 [2,17,53,433,26881] [(.mk 3787566467 2 [2,127,769,19391] [])]),
  (55,.mk 47280024090236896447 5 [2,3,17659] [(.mk 3046597 2 [2,3,7,36269] []),(.mk 146468867 2
    [2,37,163,12143] [])]),
  (54,.mk 50254193409026336701 2 [2,3,5] [(.mk 167513978030087789 3 [2,11,1367] [(.mk
    2785029893431 3 [2,3,5] [(.mk 92834329781 2 [2,5,37,101] [(.mk 1242097 5 [2,3,113,229]
    [])])])])]),
  (57,.mk 47388110481293788351 6 [2,3,5,2879] [(.mk 1785253 5 [2,3,7,53,401] []),(.mk 6829583 5
    [2,479,7129] [])]),
  (56,.mk 50308236604554782653 5 [2,3,23,47,149,2137] [(.mk 1353314873 3 [2,7,13,79,23531] [])]),
  (77,.mk 151142822205171139682303 5 [2,17] [(.mk 7122413 2 [2,11,161873] []),(.mk
    624139196039531 2 [2,5] [(.mk 62413919603953 10 [2,3,7,25087] [(.mk 7404461 2 [2,5,7,52889]
    [])])])]),
  (43,.mk 79441678944944176319 7 [2] [(.mk 89682557 2 [2,2011,11149] []),(.mk 442904850187 2
    [2,3] [(.mk 73817475031 3 [2,3,5,13,263,239893] [])])]),
  (44,.mk 79441687741037198527 3 [2,3,239,593,100109] [(.mk 311064349 6 [2,3,7,71,7451] [])]),
  (17,.mk 184929714947099077309 2 [2,3,17,151,76801] [(.mk 1532718977 3 [2] [(.mk 11974367 5 [2]
    [(.mk 5987183 5 [2] [(.mk 2993591 17 [2,5,299359] [])])])])]),
  (60,.mk 52954120218177215717 2 [2,7,43,702721] [(.mk 8941127707 2 [2,3,7,157,21523] [])]),
  (74,.mk 18924181302697676082073 7 [2,3,17,59,211] [(.mk 1241941717153547 2 [2,6827] [(.mk
    90958086799 13 [2,3,17,23] [(.mk 38771563 2 [2,3,1013,6379] [])])])]),
  (43,.mk 92471497318667556863 5 [2,193] [(.mk 27043249 22 [2,3,563401] []),(.mk 8858531183 5
    [2,281,503,31337] [])]),
  (1,.mk 335433994275434973761 3 [2,5,11923,16141,23029,236519] []),
  (52,.mk 74754497458587042137 3 [2,53,16487,26959] [(.mk 396666983 5 [2,12739,15569] [])]),
  (59,.mk 62822973155851904267 2 [2,37] [(.mk 848959096700701409 3 [2,43,73] [(.mk 8451727229021
    3 [2,5] [(.mk 422586361451 2 [2,5,11] [(.mk 768338839 3 [2,3] [(.mk 14228497 7 [2,3,98809]
    [])])])])])]),
  (53,.mk 77069821193248065877 2 [2,3] [(.mk 713609455493037647 5 [2,587,1151] [(.mk
    528101225579 2 [2] [(.mk 264050612789 2 [2] [(.mk 66012653197 2 [2,3,7] [(.mk 37422139 2
    [2,3,13,479771] [])])])])])]),
  (53,.mk 79450677348105895103 5 [2,17] [(.mk 2336784627885467503 3 [2,3] [(.mk 29729561 3
    [2,5,7,89,1193] []),(.mk 13100230597 2 [2,3] [(.mk 1091685883 2 [2,3,7,2797,9293] [])])])]),
  (39,.mk 125129631521808731959 7 [2,3,7,643,99859] [(.mk 46399434727 3 [2,3] [(.mk 7733239121 3
    [2,5,4729,20441] [])])]),
  (38,.mk 132904856317439357183 5 [2,3929] [(.mk 1646347 2 [2,3,13,21107] []),(.mk 10273240357 2
    [2,3,139,271,22727] [])]),
  (57,.mk 77204929182069180757 2 [2,3,11,1123,7159] [(.mk 72751001969 3 [2,17,83] [(.mk 3222493
    2 [2,3,7,13,227] [])])]),
  (50,.mk 98252471989478017151 13 [2,5,16547] [(.mk 118755631823869 6 [2,3,13,17,31] [(.mk
    481501613 2 [2,241,499483] [])])]),
  (52,.mk 95322951241538598911 7 [2,5,29,113] [(.mk 4434527 5 [2,701,3163] []),(.mk 655954529 3
    [2,1319,15541] [])]),
  (24,.mk 227951913834555931327 5 [2,3,83,18839] [(.mk 24297190229633 3 [2,17,401,4931,5647]
    [])]),
  (58,.mk 84710105923693371103 3 [2,3,59] [(.mk 182176871 13 [2,5,307,59341] []),(.mk 437842051
    2 [2,3,5,1319,2213] [])]),
  (61,.mk 81747513158064848063 7 [2,17,881,6091] [(.mk 448054790333 2 [2,7039] [(.mk 15913297 5
    [2,3,7,15787] [])])]),
  (70,.mk 1242838133120959784203 2 [2,3,457,226649] [(.mk 1999831073719 3 [2,3,1423] [(.mk
    234227111 29 [2,5,13] [(.mk 1801747 2 [2,3,199,503] [])])])])]

set_option maxRecDepth 100000 in
lemma w17 : walk 852 D17 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma l17 : D17.length = 50 := by decide +kernel

def D18 : List (ℕ × Cert) := [
  (67,.mk 217904382935142326309 2 [2,73,8039] [(.mk 92828447165591 7 [2,5] [(.mk 9282844716559 3
    [2,3,7,103,2399,127781] [])])]),
  (81,.mk 2417898883224551567344831 6 [2,3,5] [(.mk 26865543146939461859387 2 [2,61,251] [(.mk
    14463551 7 [2,5,23,12577] []),(.mk 60657868013 2 [2,7,36497,59357] [])])]),
  (58,.mk 98539576465722886271 13 [2,5,7,552137] [(.mk 2549563306253 2 [2,101] [(.mk 6310800263
    10 [2,13,31,47,61,2731] [])])]),
  (61,.mk 94777331531788228607 5 [2,61,181] [(.mk 5487773 2 [2] [(.mk 1371943 6 [2,3,11,13,41]
    [])]),(.mk 782113771 10 [2,3,5,37,234869] [])]),
  (53,.mk 121420180712724414527 5 [2,31,41,2011,89963] [(.mk 264021521 3 [2,5,7,471467] [])]),
  (60,.mk 102425649009649620211 3 [2,3,5,37,607,2437] [(.mk 20793149243 2 [2,17,331] [(.mk
    1847623 3 [2,3,7,43991] [])])]),
  (21,.mk 335433994275437070911 7 [2,5,13,61151] [(.mk 42194919043457 3 [2] [(.mk 329647805027 2
    [2,23] [(.mk 7166256631 6 [2,3,5,13,881,20857] [])])])]),
  (61,.mk 106691052359846637253 5 [2,3,103,1471,7919] [(.mk 823349077 13 [2,3,11] [(.mk 6237493
    5 [2,3,71,7321] [])])]),
  (57,.mk 121555288701545529407 10 [2,37,53,914789] [(.mk 33880150907 2 [2,7,499] [(.mk 4849721
    3 [2,5,263,461] [])])]),
  (27,.mk 306901445314791661613 2 [2,179] [(.mk 428633303512278857 3 [2,47,2273,10781] [(.mk
    46519987 3 [2,3,1373,5647] [])])]),
  (68,.mk 387619393701927360511 21 [2,3,5] [(.mk 4306882152243637339 2 [2,3,53,113,992539] [(.mk
    2278421 2 [2,5,113921] [])])]),
  (55,.mk 141189593136954822133 2 [2,3] [(.mk 11765799428079568511 17 [2,5,26393] [(.mk
    44579242329707 2 [2,7,773] [(.mk 4119316423 6 [2,3,13,23] [(.mk 2296163 5 [2,11,29,59,61]
    [])])])])]),
  (48,.mk 179474064068775678427 5 [2,3,7,37] [(.mk 785657657958727 5 [2,3,7] [(.mk
    18706134713303 5 [2,1759,5119] [(.mk 1038731 6 [2,5,7,11,19,71] [])])])]),
  (49,.mk 179474345543752389083 2 [2] [(.mk 18455531 2 [2,5,977,1889] []),(.mk 4862345752711 3
    [2,3,5,61] [(.mk 98408131 3 [2,3,5,47,71,983] [])])]),
  (37,.mk 264551549476478812189 6 [2,3,83,89,3221,304961] [(.mk 3038267 2 [2,7,11,109,181] [])]),
  (53,.mk 169040547181711211519 7 [2,47,6151,13831,50839,415783] []),
  (7,.mk 679541947228839137099 2 [2,709,877] [(.mk 13011071 13 [2,5,379,3433] []),(.mk 41997883
    3 [2,3] [(.mk 6999647 5 [2] [(.mk 3499823 5 [2] [(.mk 1749911 7 [2,5,174991] [])])])])]),
  (8,.mk 679541947228839137227 3 [2,3,7,109,863,286687] [(.mk 85708451 2 [2,5,41,41809] [])]),
  (21,.mk 477979067614431842813 2 [2,2503] [(.mk 1249901 2 [2,5,29,431] []),(.mk 38195519501 2
    [2,5,19,283,14207] [])]),
  (56,.mk 174247946737727731007 10 [2,17] [(.mk 5124939609933168559 3 [2,3,13,19,113,52391]
    [(.mk 584124493 2 [2,3,7,67,14827] [])])]),
  (60,.mk 160339041653560962047 5 [2,55903] [(.mk 2473421 3 [2,5,19,23,283] []),(.mk 579797221 6
    [2,3,5,269,35923] [])]),
  (31,.mk 388877902760989810759 6 [2,3,401,17027] [(.mk 9492475980059 2 [2,97,277,773,228517]
    [])]),
  (47,.mk 249267251293533478927 5 [2,3,37,27107] [(.mk 4602441584491 3 [2,3,5,3407,5099,8831]
    [])]),
  (44,.mk 280754752041827476619 2 [2,1181] [(.mk 118863146503737289 7 [2,3] [(.mk
    1650877034774129 3 [2,7,19] [(.mk 775788080251 2 [2,3,5] [(.mk 1034384107 2
    [2,3,7,23,59,18149] [])])])])]),
  (43,.mk 297930815623090927681 7 [2,3,5,13,6053] [(.mk 3943938792047 5 [2,11,499,3313,108439]
    [])]),
  (19,.mk 622453032128932313599 3 [2,3,20047] [(.mk 574994163834371 2 [2,5,7] [(.mk 167636782459
    10 [2,3,367] [(.mk 25376443 3 [2,3,7,13,46477] [])])])]),
  (44,.mk 306901462906843488301 2 [2,3,5] [(.mk 1023004876356144961 14 [2,3,5,61,443] [(.mk
    39434188637 2 [2] [(.mk 9858547159 3 [2,3,29,157,509,709] [])])])]),
  (20,.mk 640938861809841837349 2 [2,3] [(.mk 77970701 2 [2,5,779707] []),(.mk 228340351493 2
    [2,11] [(.mk 5189553443 2 [2,71,103,199,1783] [])])]),
  (36,.mk 412521668788194422783 5 [2,13,229] [(.mk 69284794892205983 5 [2,1637,9391] [(.mk
    2253447373 2 [2,3,11] [(.mk 1551961 7 [2,3,5,479] [])])])]),
  (59,.mk 215322971641375712377 5 [2,3,41,197,631] [(.mk 1760352660527 10 [2,53,241,653,105527]
    [])]),
  (52,.mk 272539489695115050721 7 [2,3,5,13,17,593,3301] [(.mk 33653567 5 [2,2377,7079] [])]),
  (44,.mk 355885767369282404351 11 [2,5,17,149,1583] [(.mk 1775106895333 2 [2,3,37,59] [(.mk
    67762517 2 [2,101,167729] [])])]),
  (117,.mk 166153499473114524620301115050069389 2 [2] [(.mk 6028697593 10 [2,3] [(.mk 27910637 2
    [2,13,536743] [])]),(.mk 16686335279 11 [2,17,59,1259,6607] []),(.mk 412919160843701 2
    [2,5,7,37] [(.mk 15942824743 5 [2,3,13,53] [(.mk 3856513 7 [2,3,11,83] [])])])]),
  (63,.mk 223969882925927064697 15 [2,3,7,11,281,3347] [(.mk 128862224411 2 [2,5,3863] [(.mk
    3335807 5 [2,541,3083] [])])]),
  (24,.mk 699690439537502583743 11 [2,11,13,41,492799] [(.mk 121083852983 5 [2] [(.mk
    60541926491 2 [2,5,71] [(.mk 85270319 7 [2,7] [(.mk 6090737 3 [2,151,2521] [])])])])]),
  (48,.mk 355886031252073070591 17 [2,5,29,37] [(.mk 33167384086866083 2 [2,115321] [(.mk
    143804615321 3 [2,5] [(.mk 3595115383 3 [2,3] [(.mk 599185897 5 [2,3] [(.mk 24966079 13
    [2,3] [(.mk 4161013 2 [2,3,346751] [])])])])])])]),
  (51,.mk 335436246075248659007 5 [2,19] [(.mk 8827269633559175237 2 [2,19,31] [(.mk
    120861898701451 12 [2,3,5] [(.mk 805745991343 3 [2,3] [(.mk 134290998557 2
    [2,11,13,1627,144299] [])])])])]),
  (25,.mk 741762727547025255793 11 [2,3,7,7229,7507] [(.mk 5811430507 5 [2,3,7] [(.mk 138367393
    5 [2,3] [(.mk 1441327 3 [2,3,229,1049] [])])])]),
  (47,.mk 400528713161055670417 5 [2,3,101,113,69859] [(.mk 387620263 6 [2,3,367,19559] [])]),
  (55,.mk 325681282311507090811 12 [2,3,5] [(.mk 2425663 3 [2,3,17,7927] []),(.mk 1491831682543
    3 [2,3,4013] [(.mk 20652763 2 [2,3,13,264779] [])])]),
  (44,.mk 464120047181312158759 6 [2,3,11,156841] [(.mk 44835992674043 2 [2,29,479,10313,156487]
    [])]),
  (51,.mk 388880154558656012359 3 [2,3] [(.mk 21604453031036445131 2 [2,5,11] [(.mk
    196404118463967683 2 [2] [(.mk 98202059231983841 6 [2,5,7] [(.mk 87680410028557 7 [2,3,23]
    [(.mk 317682645031 3 [2,3,5,3433,342733] [])])])])])]),
  (57,.mk 335578109463510829631 7 [2,5,11,13] [(.mk 18051538970603057 3 [2] [(.mk
    1128221185662691 7 [2,3,5,7,37,67] [(.mk 2167197191 11 [2,5,19,131,87071] [])])])]),
  (47,.mk 464120170326614469671 11 [2,5,43,2081] [(.mk 518668540758149 2 [2,11,17] [(.mk
    693407140051 2 [2,3,5,241] [(.mk 19181387 2 [2,7] [(.mk 1370099 2 [2,17,59,683] [])])])])]),
  (63,.mk 307154178863852681281 13 [2,3,5,29,18341,394529] [(.mk 1524703 3 [2,3,163,1559] [])]),
  (36,.mk 679541947297558613707 5 [2,3,61,3119] [(.mk 595277969590189 2 [2,3,17,353,5003,183587]
    [])]),
  (36,.mk 699690439606205283263 5 [2,13,47] [(.mk 664026547 3 [2,3,149,742759] []),(.mk
    862281943 3 [2,3] [(.mk 143713657 7 [2,3,71,9371] [])])]),
  (63,.mk 334868625551342902651 3 [2,3,5] [(.mk 3367957 5 [2,3,59,67,71] []),(.mk 662852139643 3
    [2,3,7,11,19,1213,6917] [])]),
  (43,.mk 604490904199822951583 5 [2,577,1181,117709] [(.mk 3768117127 3 [2,3,19,2113,15643]
    [])]),
  (62,.mk 360497435795523747839 19 [2,13,465119,673769] [(.mk 44243933 2 [2,19,582157] [])])]

set_option maxRecDepth 100000 in
lemma w18 : walk 902 D18 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma l18 : D18.length = 50 := by decide +kernel

def D19 : List (ℕ × Cert) := [
  (41,.mk 679541949427862392523 2 [2,7,9833,96989] [(.mk 50895538679 13 [2,19] [(.mk 1339356281
    3 [2,5] [(.mk 33483907 2 [2,3,23,31,2609] [])])])]),
  (33,.mk 883447637025693745151 11 [2,5,21481,32491,88729,285317] []),
  (64,.mk 385012444323849401599 13 [2,3,7,11,17789,56957] [(.mk 822496673 3 [2,61,421361] [])]),
  (36,.mk 858113882693114574847 5 [2,3,11] [(.mk 13001725495350220831 3 [2,3,5,7229,142949]
    [(.mk 419392241 3 [2,5,353,14851] [])])]),
  (44,.mk 699690457129671850943 5 [2,11,41,251,2069] [(.mk 135791478169 33 [2,3] [(.mk
    5657978257 5 [2,3,7,1201,2003] [])])]),
  (59,.mk 464696490341429537831 29 [2,5,17,977] [(.mk 2797859536043287 3
    [2,3,11,13,137,149,367,435277] [])]),
  (57,.mk 507070978529348475271 3 [2,3,5,7] [(.mk 6919691 2 [2,5,29,107,223] []),(.mk
    116316547819 2 [2,3,29,487] [(.mk 1372661 2 [2,5,68633] [])])]),
  (64,.mk 443313809364676223689 17 [2,3,11,13,180701] [(.mk 54987005893 2 [2,3,7,13,149,337949]
    [])]),
  (59,.mk 507503324093576042887 5 [2,3] [(.mk 303574123 3 [2,3,37,151939] []),(.mk 278626802947
    2 [2,3,17] [(.mk 2731635323 2 [2,13,911,115327] [])])]),
  (118,.mk 332306998946229057933948636068985793 5 [2,3,244291] [(.mk 738672965081 6 [2,5,1093]
    [(.mk 16895539 2 [2,3,11,85331] [])]),(.mk 9591324573847631 17 [2,5] [(.mk 959132457384763 5
    [2,3,8693] [(.mk 18388980739 2 [2,3,239,1193,3583] [])])])]),
  (2,.mk 2794176918319711061377 5 [2,3,197,3221] [(.mk 3822473389499 2 [2,9403] [(.mk 203258183
    5 [2] [(.mk 101629091 6 [2,5,53,337,569] [])])])]),
  (47,.mk 786316148767699149883 5 [2,3,31,419,29009] [(.mk 347806320347 2 [2,199,499] [(.mk
    1751273 3 [2,17,79,163] [])])]),
  (57,.mk 604635010591805785247 5 [2] [(.mk 302317505295902892623 5 [2,23] [(.mk 1271195467 2
    [2,3,1013,209147] []),(.mk 5170030771 2 [2,3,5] [(.mk 172334359 3 [2,3,7,163,2797] [])])])]),
  (67,.mk 611693982178802527271 7 [2,5,7,17,59617] [(.mk 8622180862049 3 [2,13] [(.mk
    20726396303 5 [2,22079,469369] [])])]),
  (47,.mk 858114023361883453439 7 [2,7,13,19,439,1409,6947] [(.mk 8249909 2 [2] [(.mk 2062477 2
    [2,3,13,113] [])])]),
  (43,.mk 992333651723522183167 3 [2,3,7,13,29,2089] [(.mk 30000510070691 2 [2,5] [(.mk
    3000051007069 2 [2,3,179] [(.mk 1396671791 7 [2,5] [(.mk 139667179 2 [2,3,7,23,144583]
    [])])])])]),
  (49,.mk 858114445574348519423 5 [2,10657] [(.mk 5225527 3 [2,3,96769] []),(.mk 7704601049 3
    [2,151] [(.mk 6377981 2 [2,5,7,45557] [])])]),
  (60,.mk 642091783314447635749 2 [2,3] [(.mk 610481497 5 [2,3,47,59,9173] []),(.mk 87648272507
    2 [2,19,103,127,176327] [])]),
  (12,.mk 2639330222933498320297 5 [2,3,7,17,23] [(.mk 54896957 2 [2,97,151,937] []),(.mk
    81323659 3 [2,3,13,227,1531] [])]),
  (58,.mk 720713351801884585471 3 [2,3,5,1289] [(.mk 2386399 6 [2,3,7,8117] []),(.mk 7809897559
    3 [2,3] [(.mk 1301649593 3 [2,277,587387] [])])]),
  (67,.mk 717653762176546127167 3 [2,3,13,170899] [(.mk 53836998804403 2 [2,3,11] [(.mk
    815712103097 3 [2,11,17,1429,381569] [])])]),
  (52,.mk 909519835041033983539 2 [2,3] [(.mk 151586639173505663923 5 [2,3,23,29,1129,292867]
    [(.mk 114556427 2 [2,53,577,1873] [])])]),
  (63,.mk 688765319265693912779 2 [2,353] [(.mk 23111723 2 [2,1973,5857] []),(.mk 42211836431 7
    [2,5,62983,67021] [])]),
  (67,.mk 770026984718608202239 3 [2,3,41] [(.mk 25448707274724311 7 [2,5,193] [(.mk
    13185858691567 3 [2,3,11,19,38351,91393] [])])]),
  (10,.mk 3314242276286253037987 3 [2,3,13,41893] [(.mk 13543307 2 [2,7,138197] []),(.mk
    74889937 5 [2,3,11,47279] [])]),
  (68,.mk 936086766989193614629 6 [2,3,131,227,761] [(.mk 127670125721 3 [2,5,2683] [(.mk
    1189621 2 [2,3,5,2203] [])])]),
  (31,.mk 1926908413525536155647 6 [2,3,31,659,322039] [(.mk 48815106911 7 [2,5] [(.mk
    4881510691 2 [2,3,5,7] [(.mk 23245289 3 [2,11,31,8521] [])])])]),
  (60,.mk 859266804129001945087 3 [2,3] [(.mk 5636539 2 [2,3,487,643] []),(.mk 25407636498479 11
    [2,13] [(.mk 977216788403 2 [2] [(.mk 488608394201 3 [2,5,67,1129,32297] [])])])]),
  (51,.mk 1147111280737927066847 5 [2,8971,646027] [(.mk 98965546919 13 [2,7,23,79,421,9241]
    [])]),
  (22,.mk 2715669753945391677857 3 [2,1301,169951] [(.mk 383818546183 3 [2,3,189517,337541]
    [])]),
  (39,.mk 1717850111820510486719 19 [2,17,19,53,8647,37993] [(.mk 152724191 11 [2,5] [(.mk
    15272419 7 [2,3,7,41,181] [])])]),
  (62,.mk 914127017459834000947 2 [2,3] [(.mk 3080864363 2 [2,761] [(.mk 2024221 6
    [2,3,5,11,3067] [])]),(.mk 49451869657 10 [2,3,7,73,448031] [])]),
  (42,.mk 1669168772411302760447 5 [2,23,97,92893] [(.mk 1837943 5 [2,918971] []),(.mk 2191067 2
    [2,29,37,1021] [])]),
  (32,.mk 2288142594738423343103 7 [2,7,13] [(.mk 12572212059002326061 3 [2,5,11] [(.mk 1378217
    3 [2,7,24611] []),(.mk 41464020869 2 [2,23] [(.mk 19595473 5 [2,3,13,31,1013] [])])])]),
  (66,.mk 957234613311942017023 3 [2,3,31,3643] [(.mk 470896024541563 2
    [2,3,83,1153,16087,16993] [])]),
  (66,.mk 983302307736244819507 2 [2,3,149,13751] [(.mk 26662078504283 2 [2,13,23,13249] [(.mk
    3365191 3 [2,3,5,139,269] [])])]),
  (69,.mk 1448409692983100749823 5 [2] [(.mk 724204846491550374911 7 [2,5,67,193] [(.mk 3157577
    3 [2,43,67,137] []),(.mk 1773680393 3 [2,11,101,199559] [])])]),
  (67,.mk 1083911784603978176177 3 [2,11,59,6803] [(.mk 15343653685313 3 [2,389,1783,345659]
    [])]),
  (39,.mk 2160899332844585141087 5 [2,23,3319] [(.mk 14153682570998239 3 [2,3,43,176227] [(.mk
    103766231 7 [2,5] [(.mk 10376623 3 [2,3,19,30341] [])])])]),
  (16,.mk 4277215142748893030711 7 [2,5,263,5233] [(.mk 310781109262649 3 [2,109,293,523,4447]
    [])]),
  (58,.mk 1325810985970621790267 2 [2,11,36781] [(.mk 1638458327014963 5 [2,3,137] [(.mk
    1993258305371 2 [2,5,1531] [(.mk 130193227 3 [2,3,173,41809] [])])])]),
  (63,.mk 1190017850944605738751 3 [2,3,5] [(.mk 105779364528409399 3 [2,3,19,115201] [(.mk
    2684841169 7 [2,3,5881,9511] [])])]),
  (58,.mk 1404570511586971328227 2 [2,3,11] [(.mk 23184517 2 [2,3,41,47123] []),(.mk
    917913079133 2 [2,7] [(.mk 32782609969 11 [2,3,227] [(.mk 3008683 5 [2,3,167149] [])])])]),
  (66,.mk 1220896005232951588063 3 [2,3,61] [(.mk 3335781435062709257 3 [2,13,433,50627] [(.mk
    1463167879 6 [2,3] [(.mk 243861313 5 [2,3] [(.mk 1270111 6 [2,3,5,42337] [])])])])]),
  (36,.mk 2794176918388430538109 2 [2,3,23,359501,849221] [(.mk 33160723 2 [2,3,7,53,14897]
    [])]),
  (7,.mk 6526636521979833420529 17 [2,3,19] [(.mk 108318733 2 [2,3] [(.mk 9026561 3 [2,5,41,43]
    [])]),(.mk 66067978243 2 [2,3,7,499] [(.mk 3152399 29 [2,887,1777] [])])]),
  (55,.mk 1717886140067773636799 11 [2,17,67,113497] [(.mk 6644407715053 2
    [2,3,47,593,1741,11411] [])]),
  (66,.mk 1361573235792655622197 2 [2,3,211,25621] [(.mk 20988491615393 3 [2,7] [(.mk
    93698623283 2 [2,11,733] [(.mk 5810407 3 [2,3,7,37,3739] [])])])]),
  (58,.mk 1669456998389407961087 5 [2,31] [(.mk 26926725780474321953 3 [2] [(.mk 7336447 3
    [2,3,13,94057] []),(.mk 114695871263 5 [2,7,59,131,811,1307] [])])])]

set_option maxRecDepth 100000 in
lemma w19 : walk 952 D19 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma l19 : D19.length = 49 := by decide +kernel

lemma all : UpTo 1001 := by
  have u := upTo2
  have u := u.step w0 l0
  have u := u.step w1 l1
  have u := u.step w2 l2
  have u := u.step w3 l3
  have u := u.step w4 l4
  have u := u.step w5 l5
  have u := u.step w6 l6
  have u := u.step w7 l7
  have u := u.step w8 l8
  have u := u.step w9 l9
  have u := u.step w10 l10
  have u := u.step w11 l11
  have u := u.step w12 l12
  have u := u.step w13 l13
  have u := u.step w14 l14
  have u := u.step w15 l15
  have u := u.step w16 l16
  have u := u.step w17 l17
  have u := u.step w18 l18
  have u := u.step w19 l19
  exact u

end OMA.A233390Step

theorem OMA.solution : OMA.R_oeis_a233390_R1.H1 :=
  fun n h1 h2 => OMA.A233390Step.all n h1 (by omega)

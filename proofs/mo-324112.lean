import OMAStatements.S_mo_324112
import Mathlib

/-!
# Laguerre weights for a prescribed mass vector (MathOverflow 324112)

Semi-discrete optimal transport, Kantorovich dual argument.

* Ties between two power cells lie in an affine hyperplane (the sites are distinct), which is
  Lebesgue-null, hence `μ`-null. So the cell masses always sum to at most one.
* `profile` is monotone in the weight and right-continuous (continuity from above of `μ`).
* If `w` maximises the dual, raising `w i` by `t > 0` cannot increase the dual, which gives
  `α i ≤ profile (w i + t)`; letting `t → 0` gives `α i ≤ mass i`, and the masses sum to at most one,
  so all are equal.
* The dual is 2-Lipschitz, invariant under adding a constant to all weights, and tends to `-∞` on
  normalised weights (min weight zero) with large maximum; so it has a maximiser on a box.
* The loss criterion: `loss` is the integral of `profile - α i`, which is monotone; it is nonnegative
  for all `s` iff `profile` crosses `α i` at `w i`, which by right-continuity gives `mass i ≥ α i`.
-/

namespace OMA.LagW324112
open MeasureTheory Filter Topology Set
open OMA.S_mo_324112

variable {d n : ℕ}

theorem env_le (P : Instance d n) (w : W n) (x : E d) (i : Fin n) :
    lowerEnvelope P w x ≤ dist x (P.site i) ^ 2 - w i := by
  unfold lowerEnvelope
  exact ciInf_le (Set.finite_range _).bddBelow i

theorem env_eq (P : Instance d n) [Nonempty (Fin n)] (w : W n) (x : E d) :
    ∃ i, lowerEnvelope P w x = dist x (P.site i) ^ 2 - w i := by
  obtain ⟨i, hi⟩ := Finite.exists_min (fun i => dist x (P.site i) ^ 2 - w i)
  refine ⟨i, le_antisymm (env_le P w x i) ?_⟩
  unfold lowerEnvelope
  exact le_ciInf hi

theorem le_env (P : Instance d n) [Nonempty (Fin n)] (w : W n) (x : E d) (a : ℝ)
    (h : ∀ i, a ≤ dist x (P.site i) ^ 2 - w i) : a ≤ lowerEnvelope P w x := by
  unfold lowerEnvelope
  exact le_ciInf h

theorem env_le_add (P : Instance d n) [Nonempty (Fin n)] (w v : W n) (x : E d) :
    lowerEnvelope P w x ≤ lowerEnvelope P v x + ‖w - v‖ := by
  obtain ⟨j, hj⟩ := env_eq P v x
  have h1 := env_le P w x j
  have h2 : |w j - v j| ≤ ‖w - v‖ := by
    have := norm_le_pi_norm (w - v) j
    simpa [Real.norm_eq_abs] using this
  have h3 := neg_abs_le (w j - v j)
  linarith

theorem env_abs (P : Instance d n) [Nonempty (Fin n)] (w v : W n) (x : E d) :
    |lowerEnvelope P w x - lowerEnvelope P v x| ≤ ‖w - v‖ := by
  have h1 := env_le_add P w v x
  have h2 := env_le_add P v w x
  rw [norm_sub_rev] at h2
  rw [abs_sub_le_iff]
  constructor <;> linarith

theorem env_meas (P : Instance d n) (w : W n) : Measurable (lowerEnvelope P w) := by
  unfold lowerEnvelope
  exact Measurable.iInf (fun i => by fun_prop)

theorem env_int (P : Instance d n) [Nonempty (Fin n)] (w v : W n) :
    Integrable (fun x => lowerEnvelope P w x - lowerEnvelope P v x) P.μ := by
  have := P.prob
  refine Integrable.of_bound ((env_meas P w).sub (env_meas P v)).aestronglyMeasurable ‖w - v‖ ?_
  exact Eventually.of_forall (fun x => by
    rw [Real.norm_eq_abs]; exact env_abs P w v x)

theorem dual_sub (P : Instance d n) [Nonempty (Fin n)] (w v : W n) :
    dual P w - dual P v = (∑ i, P.α i * (w i - v i)) +
      ∫ x, lowerEnvelope P w x - lowerEnvelope P v x ∂P.μ := by
  have h := integral_sub (env_int P w 0) (env_int P v 0)
  simp only [sub_sub_sub_cancel_right] at h
  unfold dual
  rw [h]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

theorem dual_lip (P : Instance d n) [Nonempty (Fin n)] (w v : W n) :
    |dual P w - dual P v| ≤ 2 * ‖w - v‖ := by
  have := P.prob
  rw [dual_sub]
  have h1 : |∑ i, P.α i * (w i - v i)| ≤ ‖w - v‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |P.α i * (w i - v i)| ≤ ∑ i, P.α i * ‖w - v‖ := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          rw [abs_mul, abs_of_pos (P.positive i)]
          refine mul_le_mul_of_nonneg_left ?_ (P.positive i).le
          have := norm_le_pi_norm (w - v) i
          simpa [Real.norm_eq_abs] using this
      _ = ‖w - v‖ := by rw [← Finset.sum_mul, P.total, one_mul]
  have h2 : |∫ x, lowerEnvelope P w x - lowerEnvelope P v x ∂P.μ| ≤ ‖w - v‖ := by
    have := norm_integral_le_of_norm_le_const (μ := P.μ)
      (f := fun x => lowerEnvelope P w x - lowerEnvelope P v x) (C := ‖w - v‖)
      (Eventually.of_forall (fun x => by rw [Real.norm_eq_abs]; exact env_abs P w v x))
    simpa [Real.norm_eq_abs] using this
  calc _ ≤ |∑ i, P.α i * (w i - v i)| + |∫ x, lowerEnvelope P w x - lowerEnvelope P v x ∂P.μ| :=
        abs_add_le _ _
    _ ≤ 2 * ‖w - v‖ := by linarith

theorem dual_cont (P : Instance d n) [Nonempty (Fin n)] : Continuous (dual P) := by
  have : LipschitzWith 2 (dual P) := by
    refine LipschitzWith.of_dist_le_mul (fun w v => ?_)
    rw [Real.dist_eq, dist_eq_norm]
    simpa using dual_lip P w v
  exact this.continuous

theorem dual_shift (P : Instance d n) [Nonempty (Fin n)] (w : W n) (m : ℝ) :
    dual P (fun j => w j - m) = dual P w := by
  have := P.prob
  have h := dual_sub P (fun j => w j - m) w
  have hfun : (fun x => lowerEnvelope P (fun j => w j - m) x - lowerEnvelope P w x) =
      fun _ => m := by
    funext x
    obtain ⟨j, hj⟩ := env_eq P w x
    obtain ⟨k, hk⟩ := env_eq P (fun j => w j - m) x
    have h1 := env_le P (fun j => w j - m) x j
    have h2 := env_le P w x k
    linarith
  rw [hfun, integral_const] at h
  have hs : ∑ i, P.α i * (w i - m - w i) = -m := by
    simp only [sub_sub_cancel_left, mul_neg, Finset.sum_neg_distrib, ← Finset.sum_mul, P.total,
      one_mul]
  rw [hs] at h
  simp at h
  linarith

theorem dual_zero (P : Instance d n) : dual P 0 = 0 := by
  unfold dual
  simp

/-- Ties between two distinct sites lie in a null hyperplane. -/
theorem tie_null (P : Instance d n) (i j : Fin n) (hij : i ≠ j) (a : ℝ) :
    P.μ {x | dist x (P.site i) ^ 2 - dist x (P.site j) ^ 2 = a} = 0 := by
  apply P.ac
  set v : E d := P.site j - P.site i with hvdef
  have hv : v ≠ 0 := sub_ne_zero.2 (P.distinct.ne hij.symm)
  have hvv : inner ℝ (v) (v) ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]; positivity
  set c : ℝ := (a - ‖P.site i‖ ^ 2 + ‖P.site j‖ ^ 2) / 2
  set x0 : E d := (c / inner ℝ (v) (v)) • v
  have hx0 : inner ℝ (v) (x0) = c := by
    simp only [x0, inner_smul_right]
    field_simp
  set K : Submodule ℝ (E d) := (ℝ ∙ v)ᗮ
  have hK : K ≠ ⊤ := by
    intro h
    have : v ∈ K := h ▸ Submodule.mem_top
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at this
    exact hvv this
  have hsub : {x : E d | dist x (P.site i) ^ 2 - dist x (P.site j) ^ 2 = a} ⊆
      (fun x => x + (-x0)) ⁻¹' (K : Set (E d)) := by
    intro x hx
    simp only [mem_ofPred_eq] at hx
    simp only [mem_preimage, SetLike.mem_coe, K,
      Submodule.mem_orthogonal_singleton_iff_inner_right]
    rw [dist_eq_norm, dist_eq_norm, norm_sub_sq_real, norm_sub_sq_real] at hx
    rw [inner_add_right, inner_neg_right, hx0]
    have e : inner ℝ (v) (x) = inner ℝ (x) (P.site j) - inner ℝ (x) (P.site i) := by
      rw [hvdef, inner_sub_left, real_inner_comm x, real_inner_comm x]
    rw [e]
    simp only [c]
    linarith
  refine measure_mono_null hsub ?_
  rw [measure_preimage_add_right]
  exact Measure.addHaar_submodule _ K hK

theorem cell_closed (P : Instance d n) (w : W n) (i : Fin n) : IsClosed (cell P w i) := by
  have : cell P w i = ⋂ j, {x | dist x (P.site i) ^ 2 - w i ≤ dist x (P.site j) ^ 2 - w j} := by
    ext x; simp [cell]
  rw [this]
  exact isClosed_iInter (fun j => isClosed_le (by fun_prop) (by fun_prop))

theorem cell_meas (P : Instance d n) (w : W n) (i : Fin n) : MeasurableSet (cell P w i) :=
  (cell_closed P w i).measurableSet

theorem cell_inter_null (P : Instance d n) (w : W n) (i j : Fin n) (hij : i ≠ j) :
    P.μ (cell P w i ∩ cell P w j) = 0 := by
  refine measure_mono_null ?_ (tie_null P i j hij (w i - w j))
  intro x ⟨h1, h2⟩
  have a := h1 j
  have b := h2 i
  simp only [mem_ofPred_eq]
  linarith

theorem sum_mass_le (P : Instance d n) (w : W n) : ∑ i, mass P w i ≤ 1 := by
  have := P.prob
  have h := measure_iUnion₀ (μ := P.μ) (f := cell P w)
    (fun i j hij => cell_inter_null P w i j hij) (fun i => (cell_meas P w i).nullMeasurableSet)
  rw [tsum_fintype] at h
  unfold mass
  simp only [measureReal_def]
  rw [← ENNReal.toReal_sum (fun i _ => measure_ne_top _ _), ← h]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)

theorem balanced_of_ge (P : Instance d n) (w : W n) (h : ∀ i, P.α i ≤ mass P w i) :
    balanced P w := by
  have hs : ∑ i, mass P w i ≤ ∑ i, P.α i := by rw [P.total]; exact sum_mass_le P w
  have := (Finset.sum_eq_sum_iff_of_le (fun i _ => h i)).1
    (le_antisymm (Finset.sum_le_sum fun i _ => h i) hs)
  intro i
  exact (this i (Finset.mem_univ _)).symm

theorem cell_update_mono (P : Instance d n) (w : W n) (i : Fin n) {u u' : ℝ} (hu : u ≤ u') :
    cell P (Function.update w i u) i ⊆ cell P (Function.update w i u') i := by
  intro x hx j
  have := hx j
  by_cases hj : j = i
  · subst hj; exact le_refl _
  · simp only [Function.update_apply, hj, if_true, if_false] at this ⊢
    linarith

theorem profile_mono (P : Instance d n) (w : W n) (i : Fin n) : Monotone (profile P w i) := by
  intro u u' hu
  have := P.prob
  exact measureReal_mono (cell_update_mono P w i hu)

theorem profile_self (P : Instance d n) (w : W n) (i : Fin n) :
    profile P w i (w i) = mass P w i := by
  unfold profile; rw [Function.update_eq_self]

theorem profile_rc (P : Instance d n) (w : W n) (i : Fin n) :
    Tendsto (fun k : ℕ => profile P w i (w i + 1 / ((k : ℝ) + 1))) atTop
      (𝓝 (mass P w i)) := by
  have := P.prob
  set S : ℕ → Set (E d) := fun k => cell P (Function.update w i (w i + 1 / ((k : ℝ) + 1))) i
  have hanti : Antitone S := by
    intro k l hkl
    apply cell_update_mono
    have : (k : ℝ) + 1 ≤ (l : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hkl
    have := one_div_le_one_div_of_le (by positivity) this
    linarith
  have hinter : (⋂ k, S k) = cell P w i := by
    ext x
    simp only [mem_iInter]
    constructor
    · intro h j
      by_contra hlt
      push Not at hlt
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
      have := h k j
      by_cases hj : j = i
      · subst hj; exact lt_irrefl _ hlt
      · simp only [Function.update_apply, hj, if_true, if_false] at this
        linarith
    · intro hx k
      apply cell_update_mono P w i (u := w i) (by have : (0:ℝ) < 1 / ((k:ℝ) + 1) := by positivity
                                                  linarith)
      rwa [Function.update_eq_self]
  have h := tendsto_measure_iInter_atTop (μ := P.μ) (s := S)
    (fun k => (cell_meas P _ i).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  rw [hinter] at h
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h

theorem ge_of_profile (P : Instance d n) (w : W n) (i : Fin n)
    (h : ∀ t > 0, P.α i ≤ profile P w i (w i + t)) : P.α i ≤ mass P w i :=
  ge_of_tendsto' (profile_rc P w i) (fun k => h _ (by positivity))

theorem bal_of_opt (P : Instance d n) [Nonempty (Fin n)] (w : W n) (hw : optimum P w) :
    balanced P w := by
  have := P.prob
  apply balanced_of_ge
  intro i
  apply ge_of_profile
  intro t ht
  set v := Function.update w i (w i + t) with hvdef
  have hopt := hw v
  have hd := dual_sub P v w
  have hsum : ∑ j, P.α j * (v j - w j) = P.α i * t := by
    have : ∀ j, P.α j * (v j - w j) = if j = i then P.α i * t else 0 := by
      intro j
      by_cases hj : j = i
      · subst hj; simp [v]
      · simp [v, hj]
    rw [Finset.sum_congr rfl (fun j _ => this j)]
    simp
  set S := cell P v i
  have hpt : ∀ x, S.indicator (fun _ => -t) x ≤ lowerEnvelope P v x - lowerEnvelope P w x := by
    intro x
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      have : lowerEnvelope P w x - t ≤ lowerEnvelope P v x := by
        apply le_env
        intro j
        have h1 := env_le P w x j
        have h2 : v j ≤ w j + t := by
          by_cases hj : j = i
          · subst hj; simp [v]
          · simp [v, hj]; linarith
        linarith
      linarith
    · rw [indicator_of_notMem hx]
      have hx' : ∃ j, dist x (P.site j) ^ 2 - v j < dist x (P.site i) ^ 2 - v i := by
        by_contra hc
        push Not at hc
        exact hx hc
      obtain ⟨j, hj⟩ := hx'
      obtain ⟨k, hk⟩ := env_eq P v x
      by_cases hki : k = i
      · subst hki
        have := env_le P v x j
        linarith
      · have hvk : v k = w k := by simp [v, hki]
        have := env_le P w x k
        rw [hvk] at hk
        linarith
  have hint : ∫ x, S.indicator (fun _ => -t) x ∂P.μ ≤
      ∫ x, lowerEnvelope P v x - lowerEnvelope P w x ∂P.μ :=
    integral_mono ((integrable_const (-t)).indicator (cell_meas P v i)) (env_int P v w) hpt
  rw [integral_indicator_const _ (cell_meas P v i)] at hint
  have hprof : P.μ.real S = profile P w i (w i + t) := rfl
  rw [hprof, smul_eq_mul] at hint
  by_contra hc
  push Not at hc
  have := mul_pos ht (sub_pos.2 hc)
  nlinarith

theorem loss_of_bal (P : Instance d n) (w : W n) (hw : balanced P w) (i : Fin n) (s : ℝ) :
    0 ≤ loss P w i s := by
  unfold loss
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun u => profile P w i u - P.α i) volume a b :=
    fun a b => ((profile_mono P w i).intervalIntegrable).sub intervalIntegrable_const
  have hge : ∀ u, w i ≤ u → P.α i ≤ profile P w i u := by
    intro u hu
    rw [← hw i, ← profile_self]
    exact profile_mono P w i hu
  have hle : ∀ u, u ≤ w i → profile P w i u ≤ P.α i := by
    intro u hu
    rw [← hw i, ← profile_self]
    exact profile_mono P w i hu
  rcases le_total (w i) s with h | h
  · exact intervalIntegral.integral_nonneg h (fun u hu => sub_nonneg.2 (hge u hu.1))
  · rw [intervalIntegral.integral_symm, neg_nonneg]
    have := intervalIntegral.integral_mono_on h (hint s (w i)) (intervalIntegrable_const (c := (0:ℝ)))
      (fun u hu => sub_nonpos.2 (hle u hu.2))
    simpa using this

theorem bal_of_loss (P : Instance d n) (w : W n) (h : ∀ i s, 0 ≤ loss P w i s) :
    balanced P w := by
  apply balanced_of_ge
  intro i
  by_contra hlt
  push Not at hlt
  obtain ⟨k, hk⟩ := ((profile_rc P w i).eventually (gt_mem_nhds hlt)).exists
  set δ : ℝ := 1 / ((k : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  have h0 := h i (w i + δ)
  unfold loss at h0
  have hm := intervalIntegral.integral_mono_on (a := w i) (b := w i + δ)
    (μ := volume) (f := fun u => profile P w i u - P.α i) (g := fun _ => profile P w i (w i + δ) - P.α i)
    (by linarith) (((profile_mono P w i).intervalIntegrable).sub intervalIntegrable_const)
    intervalIntegrable_const (fun u hu => sub_le_sub_right (profile_mono P w i hu.2) _)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hm
  have : (w i + δ - w i) * (profile P w i (w i + δ) - P.α i) < 0 := by
    apply mul_neg_of_pos_of_neg (by linarith)
    exact sub_neg.2 hk
  linarith

theorem env_le_zero (P : Instance d n) [Nonempty (Fin n)] (w : W n) (hw : ∀ i, 0 ≤ w i)
    (x : E d) : lowerEnvelope P w x ≤ lowerEnvelope P 0 x := by
  obtain ⟨j, hj⟩ := env_eq P 0 x
  have := env_le P w x j
  have := hw j
  simp only [Pi.zero_apply, sub_zero] at hj
  linarith

theorem exists_opt (P : Instance d n) [Nonempty (Fin n)] : ∃ w, optimum P w := by
  have := P.prob
  obtain ⟨ia, hia⟩ := Finite.exists_min P.α
  set a := P.α ia
  have ha : 0 < a := P.positive ia
  set H : E d → ℝ := fun x => ∑ k, (dist x (P.site k) ^ 2 - lowerEnvelope P 0 x)
  have hHm : Measurable H := by
    refine Finset.measurable_sum _ (fun k _ => ?_)
    exact (by fun_prop : Measurable fun x : E d => dist x (P.site k) ^ 2).sub (env_meas P 0)
  set G : ℕ → Set (E d) := fun N => {x | H x ≤ N}
  have hGm : Monotone G := by
    intro N M hNM x hx
    simp only [G, mem_ofPred_eq] at hx ⊢
    exact hx.trans (by exact_mod_cast hNM)
  have hGu : (⋃ N, G N) = univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨N, hN⟩ := exists_nat_ge (H x)
    exact ⟨N, hN⟩
  have ht := tendsto_measure_iUnion_atTop (μ := P.μ) hGm
  rw [hGu, measure_univ] at ht
  have ht' : Tendsto (fun N => P.μ.real (G N)) atTop (𝓝 1) := by
    have := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp ht
    simp only [ENNReal.toReal_one] at this
    exact this
  obtain ⟨N, hN⟩ := (ht'.eventually (lt_mem_nhds (by linarith : 1 - a / 2 < 1))).exists
  set T : ℝ := (N : ℝ)
  have hT : 0 ≤ T := Nat.cast_nonneg _
  -- coercivity bound
  have bound : ∀ w : W n, (∀ i, 0 ≤ w i) → (∃ m, w m = 0) → ∀ k, (∀ i, w i ≤ w k) →
      T ≤ w k → dual P w ≤ T - a * w k / 2 := by
    intro w hw ⟨m, hm⟩ k hk hTk
    have hpt : ∀ x, lowerEnvelope P w x - lowerEnvelope P 0 x ≤
        (G N).indicator (fun _ => T - w k) x := by
      intro x
      by_cases hx : x ∈ G N
      · rw [indicator_of_mem hx]
        have h1 := env_le P w x k
        have h2 : dist x (P.site k) ^ 2 - lowerEnvelope P 0 x ≤ H x := by
          refine Finset.single_le_sum (f := fun k => dist x (P.site k) ^ 2 - lowerEnvelope P 0 x)
            (fun j _ => ?_) (Finset.mem_univ k)
          have := env_le P 0 x j
          simp only [Pi.zero_apply, sub_zero] at this
          linarith
        have h3 : H x ≤ T := hx
        linarith
      · rw [indicator_of_notMem hx]
        linarith [env_le_zero P w hw x]
    have hint := integral_mono (env_int P w 0)
      ((integrable_const (T - w k)).indicator
        (measurableSet_le hHm measurable_const : MeasurableSet (G N))) hpt
    rw [integral_indicator_const _ (measurableSet_le hHm measurable_const), smul_eq_mul] at hint
    have hsum : ∑ i, P.α i * w i ≤ w k - a * w k := by
      have h1 := Finset.single_le_sum (f := fun i => P.α i * (w k - w i))
        (fun i _ => mul_nonneg (P.positive i).le (sub_nonneg.2 (hk i))) (Finset.mem_univ m)
      have e : ∑ i, P.α i * (w k - w i) = w k - ∑ i, P.α i * w i := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, P.total, one_mul]
      simp only [hm, sub_zero] at h1
      rw [e] at h1
      have := mul_le_mul_of_nonneg_right (hia m) (hw k)
      linarith
    have hG1 : P.μ.real (G N) ≤ 1 := measureReal_le_one
    have hG2 : 1 - a / 2 < P.μ.real (G N) := hN
    have hwk : 0 ≤ w k := hw k
    unfold dual
    have e1 : P.μ.real (G N) * T ≤ T := by nlinarith
    have e2 : (1 - a / 2) * w k ≤ P.μ.real (G N) * w k := by nlinarith
    nlinarith
  set R : ℝ := T + 2 * T / a + 1
  set K : Set (W n) := Set.pi univ (fun _ => Icc 0 R)
  have hK : IsCompact K := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hR : 0 ≤ R := by positivity
  have h0K : (0 : W n) ∈ K := by
    simp only [K, mem_univ_pi]; intro i; exact ⟨le_refl _, hR⟩
  obtain ⟨w0, hw0K, hmax⟩ := hK.exists_isMaxOn ⟨0, h0K⟩ (dual_cont P).continuousOn
  refine ⟨w0, fun v => ?_⟩
  obtain ⟨im, him⟩ := Finite.exists_min v
  set v' : W n := fun j => v j - v im
  rw [← dual_shift P v (v im)]
  have hv'0 : ∀ i, 0 ≤ v' i := fun i => sub_nonneg.2 (him i)
  by_cases hv : v' ∈ K
  · exact isMaxOn_iff.1 hmax v' hv
  · obtain ⟨k, hk⟩ := Finite.exists_max v'
    have hkR : R < v' k := by
      by_contra hc
      push Not at hc
      apply hv
      simp only [K, mem_univ_pi]
      intro i
      exact ⟨hv'0 i, (hk i).trans hc⟩
    have hb := bound v' hv'0 ⟨im, by simp [v']⟩ k hk (by
      have : 0 ≤ 2 * T / a := by positivity
      linarith)
    have h2 : 2 * T / a < v' k := by linarith
    have h3 : T < a * v' k / 2 := by
      rw [div_lt_iff₀ ha] at h2; linarith
    have h4 : dual P 0 ≤ dual P w0 := isMaxOn_iff.1 hmax 0 h0K
    rw [dual_zero] at h4
    linarith

end OMA.LagW324112

open OMA.LagW324112 in
theorem OMA.solution : type_of% @OMA.S_mo_324112.main := by
  intro d n _ hn P
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine ⟨?_, fun w hw => bal_of_opt P w hw, fun w => ⟨fun h i s => loss_of_bal P w h i s,
    fun h => bal_of_loss P w h⟩⟩
  obtain ⟨w, hw⟩ := exists_opt P
  exact ⟨w, hw, bal_of_opt P w hw⟩

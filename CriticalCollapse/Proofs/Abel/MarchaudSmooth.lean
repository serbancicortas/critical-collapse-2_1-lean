module

public import CriticalCollapse.Proofs.Abel.AbelInversion
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# GT-CT-AB1, step 1: the Marchaud formula for `C¹` functions

Source: §2.4, L.400–405.
-/

@[expose] public section

namespace CriticalCollapse.Abel

open Real Set MeasureTheory intervalIntegral Filter Topology

/-- The right-hand side of the Marchaud formula:
`h(τ)τ^{−1/2} + ½∫₀^τ (h(τ) − h(σ))(τ−σ)^{−3/2} dσ`. -/
noncomputable def marchaudRHS (h : ℝ → ℝ) (τ : ℝ) : ℝ :=
  h τ * τ ^ (-(1 / 2 : ℝ)) + (1 / 2) * ∫ σ in (0 : ℝ)..τ, (h τ - h σ) * (τ - σ) ^ (-(3 / 2 : ℝ))

/-- `Ψ_φ(τ) := ∫₀¹ φ(τx)(1−x)^{−1/2} dx`, so that `I[φ](τ) = τ^{1/2} Ψ_φ(τ)` (L.390). -/
noncomputable def abelPsi (φ : ℝ → ℝ) (τ : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, φ (τ * x) * (1 - x) ^ (-(1 / 2 : ℝ))

lemma rpow_half_mul_self {τ : ℝ} (hτ : 0 < τ) : τ ^ (1 / 2 : ℝ) * τ ^ (1 / 2 : ℝ) = τ := by
  rw [← Real.rpow_add hτ]; norm_num

lemma abelI_eq_psi (φ : ℝ → ℝ) {τ : ℝ} (hτ : 0 < τ) :
    abelI φ τ = τ ^ (1 / 2 : ℝ) * abelPsi φ τ := by
  have e1 : ∫ x in (0 : ℝ)..1, φ (τ * x) * (τ - τ * x) ^ (-(1 / 2 : ℝ)) =
      τ⁻¹ * abelI φ τ := by
    have := intervalIntegral.integral_comp_mul_left
      (f := fun σ => φ σ * (τ - σ) ^ (-(1 / 2 : ℝ))) (a := 0) (b := 1) hτ.ne'
    simp only [mul_zero, mul_one, smul_eq_mul] at this
    rw [this]; rfl
  have e2 : ∫ x in (0 : ℝ)..1, φ (τ * x) * (τ - τ * x) ^ (-(1 / 2 : ℝ)) =
      τ ^ (-(1 / 2 : ℝ)) * abelPsi φ τ := by
    rw [abelPsi, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun x hx => ?_)
    rw [uIcc_of_le zero_le_one] at hx
    rw [show τ - τ * x = τ * (1 - x) by ring, Real.mul_rpow hτ.le (by linarith [hx.2])]
    ring
  rw [e1] at e2
  have hpow := rpow_half_mul_rpow_neg_half hτ
  have hsq := rpow_half_mul_self hτ
  have hinv : τ * τ⁻¹ = 1 := mul_inv_cancel₀ hτ.ne'
  linear_combination τ * e2 - abelI φ τ * hinv + abelPsi φ τ * τ ^ (1 / 2 : ℝ) * hpow -
    abelPsi φ τ * τ ^ (-(1 / 2 : ℝ)) * hsq

lemma measurable_one_sub_rpow (r : ℝ) : Measurable fun x : ℝ => (1 - x) ^ r :=
  (measurable_const.sub measurable_id).pow_const _

section Smooth

variable {g g' : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g' x) x) (hg' : Continuous g')
include hg

lemma continuous_of_hasDerivAt_all : Continuous g :=
  continuous_iff_continuousAt.2 fun x => (hg x).continuousAt

include hg'

lemma hasDerivAt_abelPsi (τ₀ : ℝ) :
    HasDerivAt (abelPsi g) (∫ x in (0 : ℝ)..1, x * g' (τ₀ * x) * (1 - x) ^ (-(1 / 2 : ℝ))) τ₀ := by
  have hgc := continuous_of_hasDerivAt_all hg
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℝ) (|τ₀| + 1)).exists_bound_of_continuousOn
    hg'.continuousOn
  have hbound : ∀ᵐ x ∂volume, x ∈ Set.uIoc (0 : ℝ) 1 → ∀ τ ∈ Metric.ball τ₀ 1,
      ‖x * g' (τ * x) * (1 - x) ^ (-(1 / 2 : ℝ))‖ ≤ B * (1 - x) ^ (-(1 / 2 : ℝ)) := by
    refine Eventually.of_forall fun x hx τ hτ => ?_
    rw [uIoc_of_le zero_le_one] at hx
    rw [norm_mul, norm_mul, Real.norm_eq_abs x, abs_of_pos hx.1, Real.norm_eq_abs (_ ^ _),
      abs_of_nonneg (rpow_neg_half_nonneg _)]
    have hτ' : |τ| ≤ |τ₀| + 1 := by
      have := Metric.mem_ball.1 hτ
      rw [Real.dist_eq] at this
      linarith [abs_sub_abs_le_abs_sub τ τ₀]
    have h1 : ‖g' (τ * x)‖ ≤ B := hB _ (by
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_pos hx.1]
      nlinarith [abs_nonneg τ, hx.2])
    have hk := rpow_neg_half_nonneg (1 - x)
    have hB0 : 0 ≤ B := le_trans (norm_nonneg _) h1
    calc x * ‖g' (τ * x)‖ * (1 - x) ^ (-(1 / 2 : ℝ)) ≤ 1 * B * (1 - x) ^ (-(1 / 2 : ℝ)) := by
          gcongr
          · exact hx.2
      _ = B * (1 - x) ^ (-(1 / 2 : ℝ)) := by ring
  have hdiff : ∀ᵐ x ∂volume, x ∈ Set.uIoc (0 : ℝ) 1 → ∀ τ ∈ Metric.ball τ₀ 1,
      HasDerivAt (fun τ => g (τ * x) * (1 - x) ^ (-(1 / 2 : ℝ)))
        (x * g' (τ * x) * (1 - x) ^ (-(1 / 2 : ℝ))) τ := by
    refine Eventually.of_forall fun x _ τ _ => ?_
    have := ((hg (τ * x)).comp τ ((hasDerivAt_id τ).mul_const x)).mul_const
      ((1 - x) ^ (-(1 / 2 : ℝ)))
    refine this.congr_deriv ?_
    ring
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := 0) (b := 1)
    (F := fun τ x => g (τ * x) * (1 - x) ^ (-(1 / 2 : ℝ)))
    (F' := fun τ x => x * g' (τ * x) * (1 - x) ^ (-(1 / 2 : ℝ)))
    (bound := fun x => B * (1 - x) ^ (-(1 / 2 : ℝ)))
    (Metric.ball_mem_nhds τ₀ one_pos)
    (Eventually.of_forall fun τ =>
      ((hgc.comp (continuous_const.mul continuous_id)).aestronglyMeasurable).mul
        (measurable_one_sub_rpow _).aestronglyMeasurable)
    (intervalIntegrable_one_sub_rpow.continuousOn_mul
      (hgc.comp (continuous_const.mul continuous_id)).continuousOn)
    (((continuous_id.mul (hg'.comp (continuous_const.mul continuous_id))).aestronglyMeasurable).mul
      (measurable_one_sub_rpow _).aestronglyMeasurable)
    hbound (intervalIntegrable_one_sub_rpow.const_mul B) hdiff
  exact key.2

/-- Integration by parts in `x` (proof of GT-CT-AB1 step 1, L.405). -/
lemma ibp_psi (τ : ℝ) :
    ∫ x in (0 : ℝ)..1, (τ * g' (τ * x) * (1 - x) ^ (1 / 2 : ℝ) -
      (1 / 2) * (g (τ * x) * (1 - x) ^ (-(1 / 2 : ℝ)))) = -g 0 := by
  have hgc := continuous_of_hasDerivAt_all hg
  have hc1 : Continuous fun x : ℝ => (1 - x) ^ (1 / 2 : ℝ) :=
    (continuous_const.sub continuous_id).rpow_const fun _ => Or.inr (by norm_num)
  have hcont : Continuous fun x => g (τ * x) * (1 - x) ^ (1 / 2 : ℝ) :=
    (hgc.comp (continuous_const.mul continuous_id)).mul hc1
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun x => g (τ * x) * (1 - x) ^ (1 / 2 : ℝ))
      (τ * g' (τ * x) * (1 - x) ^ (1 / 2 : ℝ) -
        (1 / 2) * (g (τ * x) * (1 - x) ^ (-(1 / 2 : ℝ)))) x := by
    intro x hx
    have h1 := (hg (τ * x)).comp x ((hasDerivAt_id x).const_mul τ)
    have h2 := ((hasDerivAt_id x).const_sub 1).rpow_const (p := (1 / 2 : ℝ))
      (Or.inl (by simp only [id]; linarith [hx.2]))
    refine (h1.mul h2).congr_deriv ?_
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num]
    simp only [id, Function.comp_apply]
    ring
  have hint : IntervalIntegrable (fun x => τ * g' (τ * x) * (1 - x) ^ (1 / 2 : ℝ) -
      (1 / 2) * (g (τ * x) * (1 - x) ^ (-(1 / 2 : ℝ)))) volume 0 1 := by
    refine IntervalIntegrable.sub ?_ ?_
    · exact ((continuous_const.mul (hg'.comp (continuous_const.mul continuous_id))).mul
        hc1).intervalIntegrable _ _
    · exact (intervalIntegrable_one_sub_rpow.continuousOn_mul
        (hgc.comp (continuous_const.mul continuous_id)).continuousOn).const_mul _
  rw [integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont.continuousOn hderiv hint]
  simp

/-- `I[g]′ = g(0)τ^{−1/2} + I[g′]` for `τ > 0` (first formula). -/
lemma hasDerivAt_abelI_aux {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (abelI g) (g 0 * τ ^ (-(1 / 2 : ℝ)) + abelI g' τ) τ := by
  have hgc := continuous_of_hasDerivAt_all hg
  have hev : (fun t => t ^ (1 / 2 : ℝ) * abelPsi g t) =ᶠ[𝓝 τ] abelI g := by
    filter_upwards [Ioi_mem_nhds hτ] with t ht
    exact (abelI_eq_psi g ht).symm
  have hd := (Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl hτ.ne')).mul
    (hasDerivAt_abelPsi hg hg' τ)
  refine (hd.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, abelI_eq_psi g' hτ]
  set P := abelPsi g τ
  set Q := ∫ x in (0 : ℝ)..1, x * g' (τ * x) * (1 - x) ^ (-(1 / 2 : ℝ))
  set Rr := abelPsi g' τ
  set S := ∫ x in (0 : ℝ)..1, g' (τ * x) * (1 - x) ^ (1 / 2 : ℝ)
  have hg'k : IntervalIntegrable (fun x => g' (τ * x) * (1 - x) ^ (-(1 / 2 : ℝ))) volume 0 1 :=
    intervalIntegrable_one_sub_rpow.continuousOn_mul
      (hg'.comp (continuous_const.mul continuous_id)).continuousOn
  have hc1 : Continuous fun x : ℝ => (1 - x) ^ (1 / 2 : ℝ) :=
    (continuous_const.sub continuous_id).rpow_const fun _ => Or.inr (by norm_num)
  have hS : IntervalIntegrable (fun x => g' (τ * x) * (1 - x) ^ (1 / 2 : ℝ)) volume 0 1 :=
    ((hg'.comp (continuous_const.mul continuous_id)).mul hc1).intervalIntegrable _ _
  have hQ : Q = Rr - S := by
    simp only [Q, Rr, S, abelPsi]
    rw [← intervalIntegral.integral_sub hg'k hS]
    refine intervalIntegral.integral_congr (fun x hx => ?_)
    rw [uIcc_of_le zero_le_one] at hx
    rcases hx.2.lt_or_eq with hx1 | hx1
    · have h1x : 0 < 1 - x := by linarith
      have : (1 - x) ^ (1 / 2 : ℝ) = (1 - x) * (1 - x) ^ (-(1 / 2 : ℝ)) := by
        have e := Real.rpow_add h1x 1 (-(1 / 2 : ℝ))
        rw [Real.rpow_one] at e
        rw [← e]; norm_num
      rw [this]; ring
    · subst hx1; simp
  have hibp := ibp_psi hg hg' τ
  simp only [mul_assoc] at hibp
  have hA : IntervalIntegrable (fun x => τ * (g' (τ * x) * (1 - x) ^ (1 / 2 : ℝ))) volume 0 1 :=
    hS.const_mul τ
  have hB : IntervalIntegrable (fun x => 1 / 2 * (g (τ * x) * (1 - x) ^ (-(1 / 2 : ℝ))))
      volume 0 1 :=
    (intervalIntegrable_one_sub_rpow.continuousOn_mul
      (hgc.comp (continuous_const.mul continuous_id)).continuousOn).const_mul _
  rw [intervalIntegral.integral_sub hA hB] at hibp
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hibp
  have hibp' : τ * S - (1 / 2) * P = -g 0 := by
    simpa only [S, P, abelPsi, mul_assoc] using hibp
  have hpow := rpow_half_mul_rpow_neg_half hτ
  have hsq := rpow_half_mul_self hτ
  linear_combination τ ^ (1 / 2 : ℝ) * hQ - τ ^ (-(1 / 2 : ℝ)) * hibp' +
    S * τ ^ (1 / 2 : ℝ) * hpow - S * τ ^ (-(1 / 2 : ℝ)) * hsq

/-- Integration by parts in `σ` against `h(σ) − h(τ)`. -/
lemma abelI_deriv_eq_marchaud {τ : ℝ} (hτ : 0 < τ) :
    abelI g' τ = (g τ - g 0) * τ ^ (-(1 / 2 : ℝ)) +
      (1 / 2) * ∫ σ in (0 : ℝ)..τ, (g τ - g σ) * (τ - σ) ^ (-(3 / 2 : ℝ)) := by
  have hgc := continuous_of_hasDerivAt_all hg
  obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg'.continuousOn (s := Icc 0 τ))
  have hlip : ∀ σ ∈ Icc 0 τ, |g σ - g τ| ≤ L * (τ - σ) := by
    intro σ hσ
    have := (convex_Icc (0 : ℝ) τ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ => (hg x).hasDerivWithinAt) hL ⟨hτ.le, le_rfl⟩ hσ
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm σ τ,
      abs_of_nonneg (show (0 : ℝ) ≤ τ - σ by linarith [hσ.2])] at this
    exact this
  set F : ℝ → ℝ := fun σ => (g σ - g τ) * (τ - σ) ^ (-(1 / 2 : ℝ)) with hF
  have hk3 : ∀ σ, σ < τ → (τ - σ) * (τ - σ) ^ (-(3 / 2 : ℝ)) = (τ - σ) ^ (-(1 / 2 : ℝ)) := by
    intro σ hσ
    have e := Real.rpow_add (show 0 < τ - σ by linarith) 1 (-(3 / 2 : ℝ))
    rw [Real.rpow_one] at e
    rw [← e]; norm_num
  have hk1 : ∀ σ, σ < τ → (τ - σ) * (τ - σ) ^ (-(1 / 2 : ℝ)) = (τ - σ) ^ (1 / 2 : ℝ) := by
    intro σ hσ
    have e := Real.rpow_add (show 0 < τ - σ by linarith) 1 (-(1 / 2 : ℝ))
    rw [Real.rpow_one] at e
    rw [← e]; norm_num
  have hFbound : ∀ σ ∈ Icc 0 τ, ‖F σ‖ ≤ L * (τ - σ) ^ (1 / 2 : ℝ) := by
    intro σ hσ
    rcases hσ.2.lt_or_eq with hlt | heq
    · simp only [hF, norm_mul, Real.norm_eq_abs, abs_of_nonneg (rpow_neg_half_nonneg _)]
      calc |g σ - g τ| * (τ - σ) ^ (-(1 / 2 : ℝ))
          ≤ L * (τ - σ) * (τ - σ) ^ (-(1 / 2 : ℝ)) := by
            gcongr; exact hlip σ hσ
        _ = L * (τ - σ) ^ (1 / 2 : ℝ) := by rw [mul_assoc, hk1 σ hlt]
    · subst heq; simp [hF]
  have hcont : ContinuousOn F (Icc 0 τ) := by
    intro σ hσ
    rcases hσ.2.lt_or_eq with hlt | heq
    · refine ContinuousAt.continuousWithinAt ?_
      refine ((hgc.sub continuous_const).continuousAt).mul ?_
      exact ((continuous_const.sub continuous_id).continuousAt).rpow_const
        (Or.inl (show τ - σ ≠ 0 from (sub_pos.2 hlt).ne'))
    · subst heq
      have hF0 : F σ = 0 := by simp [hF]
      rw [ContinuousWithinAt, hF0]
      have hb : Tendsto (fun s => L * (σ - s) ^ (1 / 2 : ℝ)) (𝓝[Icc 0 σ] σ) (𝓝 0) := by
        have : Continuous fun s : ℝ => L * (σ - s) ^ (1 / 2 : ℝ) :=
          continuous_const.mul ((continuous_const.sub continuous_id).rpow_const
            fun _ => Or.inr (by norm_num))
        have h0 := (this.tendsto σ).mono_left (nhdsWithin_le_nhds (s := Icc 0 σ))
        simpa using h0
      exact squeeze_zero_norm' (eventually_nhdsWithin_of_forall fun s hs => hFbound s hs) hb
  have hderiv : ∀ σ ∈ Ioo 0 τ, HasDerivAt F (g' σ * (τ - σ) ^ (-(1 / 2 : ℝ)) +
      (1 / 2) * ((g σ - g τ) * (τ - σ) ^ (-(3 / 2 : ℝ)))) σ := by
    intro σ hσ
    have h2 := ((hasDerivAt_id σ).const_sub τ).rpow_const (p := -(1 / 2 : ℝ))
      (Or.inl (by simp only [id]; linarith [hσ.2]))
    refine (((hg σ).sub_const (g τ)).mul h2).congr_deriv ?_
    rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2) by norm_num]
    simp only [id]
    ring
  have hker : IntervalIntegrable (fun σ => (τ - σ) ^ (-(1 / 2 : ℝ))) volume 0 τ := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))
      (a := 0) (b := τ)).comp_sub_left τ
    simpa using h.symm
  have hI1 : IntervalIntegrable (fun σ => g' σ * (τ - σ) ^ (-(1 / 2 : ℝ))) volume 0 τ :=
    hker.continuousOn_mul hg'.continuousOn
  have hI2 : IntervalIntegrable (fun σ => (g σ - g τ) * (τ - σ) ^ (-(3 / 2 : ℝ))) volume 0 τ := by
    refine (hker.const_mul L).mono_fun' ?_ ?_
    · exact ((hgc.sub continuous_const).aestronglyMeasurable).mul
        ((measurable_const.sub measurable_id).pow_const _).aestronglyMeasurable
    · rw [uIoc_of_le hτ.le]
      refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun σ hσ => ?_)
      show ‖(g σ - g τ) * (τ - σ) ^ (-(3 / 2 : ℝ))‖ ≤ L * (τ - σ) ^ (-(1 / 2 : ℝ))
      rcases hσ.2.lt_or_eq with hlt | heq
      · have hpos : 0 ≤ (τ - σ) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hpos]
        calc |g σ - g τ| * (τ - σ) ^ (-(3 / 2 : ℝ)) ≤ L * (τ - σ) * (τ - σ) ^ (-(3 / 2 : ℝ)) := by
              gcongr; exact hlip σ ⟨hσ.1.le, hσ.2⟩
          _ = L * (τ - σ) ^ (-(1 / 2 : ℝ)) := by rw [mul_assoc, hk3 σ hlt]
      · subst heq
        simp [Real.zero_rpow (by norm_num : (-(3 / 2 : ℝ)) ≠ 0)]
  have hFTC := integral_eq_sub_of_hasDerivAt_of_le hτ.le hcont hderiv
    (hI1.add (hI2.const_mul (1 / 2)))
  rw [intervalIntegral.integral_add hI1 (hI2.const_mul (1 / 2)),
    intervalIntegral.integral_const_mul] at hFTC
  have hFτ : F τ = 0 := by simp [hF]
  have hF0 : F 0 = (g 0 - g τ) * τ ^ (-(1 / 2 : ℝ)) := by simp [hF]
  rw [hFτ, hF0] at hFTC
  have hneg : ∫ σ in (0 : ℝ)..τ, (g τ - g σ) * (τ - σ) ^ (-(3 / 2 : ℝ)) =
      -∫ σ in (0 : ℝ)..τ, (g σ - g τ) * (τ - σ) ^ (-(3 / 2 : ℝ)) := by
    rw [← intervalIntegral.integral_neg]
    congr 1; funext σ; ring
  rw [hneg, abelI]
  linear_combination hFTC

/-- GT-CT-AB1 for `C¹ I[g]′(τ)` is the Marchaud
right-hand side, for every `τ > 0`. -/
theorem hasDerivAt_abelI_smooth {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (abelI g) (marchaudRHS g τ) τ := by
  refine (hasDerivAt_abelI_aux hg hg' hτ).congr_deriv ?_
  rw [abelI_deriv_eq_marchaud hg hg' hτ, marchaudRHS]
  ring

/-- Continuity of `I[g′]` on `(0, ∞)` (dominated convergence), hence of the Marchaud
right-hand side of a `C¹` function. -/
lemma continuousOn_marchaudRHS_smooth : ContinuousOn (marchaudRHS g) (Ioi 0) := by
  have hgc := continuous_of_hasDerivAt_all hg
  have hPsi : Continuous (abelPsi g') := by
    rw [continuous_iff_continuousAt]
    intro τ₀
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℝ) (|τ₀| + 1)).exists_bound_of_continuousOn
      hg'.continuousOn
    refine intervalIntegral.continuousAt_of_dominated_interval
      (bound := fun x => B * (1 - x) ^ (-(1 / 2 : ℝ)))
      (Eventually.of_forall fun τ =>
        ((hg'.comp (continuous_const.mul continuous_id)).aestronglyMeasurable).mul
          (measurable_one_sub_rpow _).aestronglyMeasurable) ?_
      (intervalIntegrable_one_sub_rpow.const_mul B)
      (Eventually.of_forall fun x _ =>
        ((hg'.comp (continuous_id.mul continuous_const)).mul continuous_const).continuousAt)
    filter_upwards [Metric.ball_mem_nhds τ₀ one_pos] with τ hτ
    refine Eventually.of_forall fun x hx => ?_
    rw [uIoc_of_le zero_le_one] at hx
    rw [norm_mul, Real.norm_eq_abs (_ ^ _), abs_of_nonneg (rpow_neg_half_nonneg _)]
    have hτ' : |τ| ≤ |τ₀| + 1 := by
      have := Metric.mem_ball.1 hτ
      rw [Real.dist_eq] at this
      linarith [abs_sub_abs_le_abs_sub τ τ₀]
    refine mul_le_mul_of_nonneg_right (hB _ ?_) (rpow_neg_half_nonneg _)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_pos hx.1]
    nlinarith [abs_nonneg τ, hx.2]
  have heq : EqOn (marchaudRHS g)
      (fun τ => g 0 * τ ^ (-(1 / 2 : ℝ)) + τ ^ (1 / 2 : ℝ) * abelPsi g' τ) (Ioi 0) := by
    intro τ hτ
    have h1 := abelI_deriv_eq_marchaud hg hg' (show 0 < τ from hτ)
    rw [abelI_eq_psi g' hτ] at h1
    simp only [marchaudRHS]
    linear_combination -h1
  refine ContinuousOn.congr ?_ heq
  refine ContinuousOn.add ?_ ?_
  · exact continuousOn_const.mul (continuousOn_id.rpow_const fun x hx => Or.inl (ne_of_gt hx))
  · exact (continuousOn_id.rpow_const fun x hx => Or.inl (ne_of_gt hx)).mul hPsi.continuousOn

end Smooth

end CriticalCollapse.Abel

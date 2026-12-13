module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Abel kernel: Beta integral and the composition `I^{1/2} I^{1/2} = π I^1`

Auxiliary lemmas for GT-CT-AB0 / GT-CT-AB1.

Convention: for `x ≤ 0`, Mathlib's `x ^ (-(1/2) : ℝ)` is `0` (for `x < 0` it is
`exp(log x · (-1/2)) cos(-π/2) = 0`), so `(v - τ) ^ (-1/2)` is the kernel `(v - τ)₊^{-1/2}`
extended by zero; this lets triangle integrals be written over squares.
-/

@[expose] public section

namespace CriticalCollapse.Abel

open Real Set MeasureTheory intervalIntegral

lemma rpow_neg_half_of_nonpos {x : ℝ} (hx : x ≤ 0) : x ^ (-(1 / 2 : ℝ)) = 0 := by
  rcases hx.lt_or_eq with h | h
  · rw [Real.rpow_def_of_neg h]
    have : cos (-(1 / 2 : ℝ) * π) = 0 := by
      rw [show -(1 / 2 : ℝ) * π = -(π / 2) by ring, Real.cos_neg, Real.cos_pi_div_two]
    rw [this, mul_zero]
  · rw [h, Real.zero_rpow (by norm_num)]

lemma rpow_neg_half_nonneg (x : ℝ) : 0 ≤ x ^ (-(1 / 2 : ℝ)) := by
  rcases le_or_gt x 0 with h | h
  · rw [rpow_neg_half_of_nonpos h]
  · exact Real.rpow_nonneg h.le _

lemma hasDerivAt_betaPrimitive {a b v : ℝ} (hv : v ∈ Ioo a b) :
    HasDerivAt (fun v => arcsin ((2 * v - a - b) / (b - a)))
      ((v - a) ^ (-(1 / 2 : ℝ)) * (b - v) ^ (-(1 / 2 : ℝ))) v := by
  obtain ⟨hav, hvb⟩ := hv
  have hab : 0 < b - a := by linarith
  have hw1 : (2 * v - a - b) / (b - a) < 1 := by rw [div_lt_one hab]; linarith
  have hw2 : -1 < (2 * v - a - b) / (b - a) := by rw [lt_div_iff₀ hab]; linarith
  have hinner : HasDerivAt (fun v => (2 * v - a - b) / (b - a)) (2 / (b - a)) v := by
    have := (((hasDerivAt_id v).const_mul 2).sub_const a |>.sub_const b).div_const (b - a)
    simpa using this
  have h := (Real.hasDerivAt_arcsin hw2.ne' hw1.ne).comp v hinner
  refine h.congr_deriv ?_
  symm
  have hP : 0 < (v - a) * (b - v) := mul_pos (by linarith) (by linarith)
  rw [← Real.mul_rpow (by linarith) (by linarith), Real.rpow_neg hP.le, ← Real.sqrt_eq_rpow]
  have hsP : 0 < √((v - a) * (b - v)) := Real.sqrt_pos.2 hP
  have hsq : √(1 - ((2 * v - a - b) / (b - a)) ^ 2) = 2 * √((v - a) * (b - v)) / (b - a) := by
    have e : (2 * √((v - a) * (b - v)) / (b - a)) ^ 2 = 4 * ((v - a) * (b - v)) / (b - a) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt hP.le]; norm_num
    rw [show 1 - ((2 * v - a - b) / (b - a)) ^ 2 = (2 * √((v - a) * (b - v)) / (b - a)) ^ 2 by
      rw [e]; field_simp; ring]
    exact Real.sqrt_sq (by positivity)
  rw [hsq]
  field_simp

/-- Beta integral `B(1/2,1/2) = π` on `[a,b]`. -/
lemma beta_half {a b : ℝ} (hab : a < b) :
    IntervalIntegrable (fun v => (v - a) ^ (-(1 / 2 : ℝ)) * (b - v) ^ (-(1 / 2 : ℝ))) volume a b ∧
    ∫ v in a..b, (v - a) ^ (-(1 / 2 : ℝ)) * (b - v) ^ (-(1 / 2 : ℝ)) = π := by
  have hcont : Continuous (fun v => arcsin ((2 * v - a - b) / (b - a))) :=
    Real.continuous_arcsin.comp (by fun_prop)
  have hderiv : ∀ x ∈ Ioo a b, HasDerivAt (fun v => arcsin ((2 * v - a - b) / (b - a)))
      ((x - a) ^ (-(1 / 2 : ℝ)) * (b - x) ^ (-(1 / 2 : ℝ))) x :=
    fun x hx => hasDerivAt_betaPrimitive hx
  have hint : IntervalIntegrable (fun v => (v - a) ^ (-(1 / 2 : ℝ)) * (b - v) ^ (-(1 / 2 : ℝ)))
      volume a b := by
    refine intervalIntegrable_deriv_of_nonneg hcont.continuousOn ?_ ?_
    · rw [min_eq_left hab.le, max_eq_right hab.le]; exact hderiv
    · intro x _; exact mul_nonneg (rpow_neg_half_nonneg _) (rpow_neg_half_nonneg _)
  refine ⟨hint, ?_⟩
  rw [integral_eq_sub_of_hasDerivAt_of_le hab.le hcont.continuousOn hderiv hint]
  have hba : b - a ≠ 0 := by linarith
  have h1 : (2 * b - a - b) / (b - a) = 1 := by field_simp; ring
  have h2 : (2 * a - a - b) / (b - a) = -1 := by field_simp; ring
  simp only [h1, h2, Real.arcsin_one, Real.arcsin_neg_one]
  ring

/-- Beta integral over `(0,w)` with the zero-extended kernel: for `0 ≤ τ < w`,
`∫_{(0,w)} (v-τ)₊^{-1/2} (w-v)^{-1/2} dv = π`. -/
lemma beta_ext {τ w : ℝ} (h0 : 0 ≤ τ) (hτw : τ < w) :
    IntegrableOn (fun v => (v - τ) ^ (-(1 / 2 : ℝ)) * (w - v) ^ (-(1 / 2 : ℝ))) (Ioo 0 w) ∧
    ∫ v in Ioo 0 w, (v - τ) ^ (-(1 / 2 : ℝ)) * (w - v) ^ (-(1 / 2 : ℝ)) = π := by
  obtain ⟨hi, hv⟩ := beta_half hτw
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hτw.le] at hi
  rw [intervalIntegral.integral_of_le hτw.le, integral_Ioc_eq_integral_Ioo] at hv
  have hsub : Ioo τ w ⊆ Ioo 0 w := Ioo_subset_Ioo_left h0
  have hzero : ∀ v ∈ Ioo 0 w \ Ioo τ w,
      (v - τ) ^ (-(1 / 2 : ℝ)) * (w - v) ^ (-(1 / 2 : ℝ)) = 0 := by
    intro v hv
    simp only [mem_sdiff, mem_Ioo, not_and, not_lt] at hv
    have : v - τ ≤ 0 := by
      by_contra hc
      have := hv.2 (by linarith)
      linarith [hv.1.2]
    rw [rpow_neg_half_of_nonpos this, zero_mul]
  refine ⟨hi.of_forall_sdiff_eq_zero measurableSet_Ioo hzero, ?_⟩
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo hsub hzero, hv]

/-- The kernel `(τ(v-τ))^{-1/2}` of the flat cone map is integrable on `[0,v]`. -/
lemma intervalIntegrable_coneKernel {v : ℝ} (hv : 0 < v) :
    IntervalIntegrable (fun τ => (τ * (v - τ)) ^ (-(1 / 2 : ℝ))) volume 0 v := by
  have h := (beta_half hv).1
  refine h.congr ?_
  intro τ hτ
  rw [uIoc_of_le hv.le] at hτ
  simp only [sub_zero]
  rw [Real.mul_rpow hτ.1.le (by linarith [hτ.2])]

/-- The composition `I^{1/2} ∘ I^{1/2} = π I^1`, in the form
`∫₀^w (w-v)^{-1/2} (∫₀^v g(τ)(v-τ)^{-1/2} dτ) dv = π ∫₀^w g`, for `g ∈ L¹(0,w)`
(Fubini–Tonelli and the Beta integral). -/
theorem abel_compose {g : ℝ → ℝ} {w : ℝ} (hg : IntegrableOn g (Ioo 0 w)) :
    ∫ v in Ioo 0 w, (w - v) ^ (-(1 / 2 : ℝ)) *
        ∫ τ in Ioo 0 v, g τ * (v - τ) ^ (-(1 / 2 : ℝ)) =
      π * ∫ τ in Ioo 0 w, g τ := by
  set F : ℝ → ℝ → ℝ := fun v τ => (w - v) ^ (-(1 / 2 : ℝ)) * (g τ * (v - τ) ^ (-(1 / 2 : ℝ)))
    with hF
  have hinner : ∀ v ∈ Ioo 0 w, ∫ τ in Ioo 0 v, g τ * (v - τ) ^ (-(1 / 2 : ℝ)) =
      ∫ τ in Ioo 0 w, g τ * (v - τ) ^ (-(1 / 2 : ℝ)) := by
    intro v hv
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo
      (Ioo_subset_Ioo_right hv.2.le) (fun τ hτ => ?_)).symm
    simp only [mem_sdiff, mem_Ioo, not_and, not_lt] at hτ
    have : v - τ ≤ 0 := by linarith [hτ.2 hτ.1.1]
    rw [rpow_neg_half_of_nonpos this, mul_zero]
  have hLHS : ∫ v in Ioo 0 w, (w - v) ^ (-(1 / 2 : ℝ)) *
        ∫ τ in Ioo 0 v, g τ * (v - τ) ^ (-(1 / 2 : ℝ)) = ∫ v, ∫ τ, F v τ ∂(volume.restrict (Ioo 0 w)) ∂(volume.restrict (Ioo 0 w)) := by
    refine setIntegral_congr_fun measurableSet_Ioo (fun v hv => ?_)
    simp only [hF]
    rw [hinner v hv, MeasureTheory.integral_const_mul]
  -- a.e. τ lies in `Ioo 0 w`
  have hae : ∀ᵐ τ ∂(volume.restrict (Ioo (0 : ℝ) w)), τ ∈ Ioo 0 w := ae_restrict_mem measurableSet_Ioo
  have hkern : ∀ τ ∈ Ioo 0 w, (fun v => F v τ) =
      fun v => g τ * ((v - τ) ^ (-(1 / 2 : ℝ)) * (w - v) ^ (-(1 / 2 : ℝ))) := by
    intro τ _; funext v; simp only [hF]; ring
  have hmeas : AEStronglyMeasurable (Function.uncurry F) ((volume.restrict (Ioo (0 : ℝ) w)).prod (volume.restrict (Ioo (0 : ℝ) w))) := by
    have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ => g p.2) ((volume.restrict (Ioo (0 : ℝ) w)).prod (volume.restrict (Ioo (0 : ℝ) w))) :=
      hg.aestronglyMeasurable.comp_snd
    have h2 : Measurable (fun p : ℝ × ℝ => (w - p.1) ^ (-(1 / 2 : ℝ))) :=
      (measurable_const.sub measurable_fst).pow_const _
    have h3 : Measurable (fun p : ℝ × ℝ => (p.1 - p.2) ^ (-(1 / 2 : ℝ))) :=
      (measurable_fst.sub measurable_snd).pow_const _
    exact h2.aestronglyMeasurable.mul (h1.mul h3.aestronglyMeasurable)
  have hInt : Integrable (Function.uncurry F) ((volume.restrict (Ioo (0 : ℝ) w)).prod (volume.restrict (Ioo (0 : ℝ) w))) := by
    rw [integrable_prod_iff' hmeas]
    constructor
    · filter_upwards [hae] with τ hτ
      simp only [Function.uncurry_apply_pair]
      rw [hkern τ hτ]
      exact (beta_ext hτ.1.le hτ.2).1.const_mul (g τ)
    · refine (hg.norm.mul_const π).congr ?_
      filter_upwards [hae] with τ hτ
      simp only [Function.uncurry_apply_pair]
      have hn : ∀ x, ‖F x τ‖ = ‖g τ‖ * ((x - τ) ^ (-(1 / 2 : ℝ)) * (w - x) ^ (-(1 / 2 : ℝ))) := by
        intro x
        simp only [hF, norm_mul, Real.norm_eq_abs]
        rw [abs_of_nonneg (rpow_neg_half_nonneg _), abs_of_nonneg (rpow_neg_half_nonneg _)]
        ring
      simp_rw [hn]
      rw [MeasureTheory.integral_const_mul, (beta_ext hτ.1.le hτ.2).2]
  rw [hLHS, integral_integral_swap hInt, ← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo (fun τ hτ => ?_)
  have := congrArg (fun φ : ℝ → ℝ => ∫ v in Ioo 0 w, φ v) (hkern τ hτ)
  rw [this, MeasureTheory.integral_const_mul, (beta_ext hτ.1.le hτ.2).2]
  ring

end CriticalCollapse.Abel

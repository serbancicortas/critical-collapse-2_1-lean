module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import CriticalCollapse.Proofs.MassGap192.EnergyCalculus

@[expose] public section

namespace CriticalCollapse.MassGap194

open Set MeasureTheory Filter Topology intervalIntegral

/-- The Abel kernel `(2√t)⁻¹ avg_r f = ∫₀¹ f(rt)(2√t)⁻¹ dt`). -/
lemma abelKernel_intervalIntegrable :
    IntervalIntegrable (fun t : ℝ => (2 * Real.sqrt t)⁻¹) volume 0 1 := by
  have h := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := -(1 / 2 : ℝ))
    (by norm_num)
  have h2 := h.const_mul (1 / 2 : ℝ)
  refine h2.congr (fun t ht => ?_)
  rw [uIoc_of_le zero_le_one] at ht
  show 1 / 2 * t ^ (-(1 / 2 : ℝ)) = (2 * Real.sqrt t)⁻¹
  rw [Real.sqrt_eq_rpow, Real.rpow_neg ht.1.le, mul_inv]
  ring

/-- Differentiation under the integral sign for `x ↦ ∫₀¹ f(xt) c(t) dt` at `x₀ ∈ (0,L)`,
with `f` differentiable on `(0,L)` with bounded derivative and `c` integrable on `[0,1]`. -/
lemma hasDerivAt_kernelAvg {L x₀ M : ℝ} {f f' c : ℝ → ℝ} (hx₀ : x₀ ∈ Ioo 0 L)
    (hfc : ContinuousOn f (Icc 0 L)) (hf : ∀ y ∈ Ioo 0 L, HasDerivAt f (f' y) y)
    (hf'c : ContinuousOn f' (Ioo 0 L)) (hM : ∀ y ∈ Ioo 0 L, |f' y| ≤ M)
    (hc : ContinuousOn c (Ioc 0 1)) (hcint : IntervalIntegrable c volume 0 1) :
    HasDerivAt (fun x => ∫ t in (0 : ℝ)..1, f (x * t) * c t)
      (∫ t in (0 : ℝ)..1, f' (x₀ * t) * (t * c t)) x₀ := by
  have hs : Ioo 0 L ∈ 𝓝 x₀ := Ioo_mem_nhds hx₀.1 hx₀.2
  have hI : uIoc (0 : ℝ) 1 = Ioc 0 1 := uIoc_of_le zero_le_one
  have hmem : ∀ x ∈ Ioo 0 L, ∀ t ∈ Ioc (0 : ℝ) 1, x * t ∈ Ioo 0 L := fun x hx t ht =>
    ⟨mul_pos hx.1 ht.1, by nlinarith [hx.1, hx.2, ht.1, ht.2]⟩
  have hfIoo : ContinuousOn f (Ioo 0 L) := fun y hy => (hf y hy).continuousAt.continuousWithinAt
  have hcomp : ∀ x ∈ Ioo 0 L, ContinuousOn (fun t => f (x * t)) (Ioc 0 1) := fun x hx =>
    hfIoo.comp (continuousOn_const.mul continuousOn_id) (fun t ht => hmem x hx t ht)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun x t => f (x * t) * c t) (F' := fun x t => f' (x * t) * (t * c t))
    (bound := fun t => M * |c t|)
    hs ?_ ?_ ?_ ?_ ?_ ?_).2
  · filter_upwards [hs] with x hx
    rw [hI]
    exact ((hcomp x hx).mul hc).aestronglyMeasurable measurableSet_Ioc
  · have hg : ContinuousOn (fun t => f (x₀ * t)) (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      exact hfc.comp (continuousOn_const.mul continuousOn_id) (fun t ht =>
        ⟨mul_nonneg hx₀.1.le ht.1, by nlinarith [hx₀.1, hx₀.2, ht.1, ht.2]⟩)
    exact hcint.continuousOn_mul hg
  · rw [hI]
    exact ((hf'c.comp (continuousOn_const.mul continuousOn_id) (fun t ht => hmem x₀ hx₀ t ht)).mul
      (continuousOn_id.mul hc)).aestronglyMeasurable measurableSet_Ioc
  · refine Filter.Eventually.of_forall (fun t ht x hx => ?_)
    rw [hI] at ht
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos ht.1]
    have h1 := hM _ (hmem x hx t ht)
    have h2 : t * |c t| ≤ |c t| := by nlinarith [abs_nonneg (c t), ht.2]
    calc |f' (x * t)| * (t * |c t|) ≤ M * (t * |c t|) :=
          mul_le_mul_of_nonneg_right h1 (mul_nonneg ht.1.le (abs_nonneg _))
      _ ≤ M * |c t| := mul_le_mul_of_nonneg_left h2 ((abs_nonneg _).trans h1)
  · exact hcint.abs.const_mul M
  · refine Filter.Eventually.of_forall (fun t ht x hx => ?_)
    rw [hI] at ht
    have hd : HasDerivAt (fun x : ℝ => x * t) t x := by
      simpa using (hasDerivAt_id x).mul_const t
    have h2 : HasDerivAt (fun x => f (x * t)) (f' (x * t) * t) x :=
      (hf _ (hmem x hx t ht)).comp x hd
    have h3 := h2.mul_const (c t)
    convert h3 using 1
    ring

/--: for `r > 0`, `avg_r f = ∫₀¹ f(rt)(2√t)⁻¹ dt`. -/
lemma radialAverage_eq_kernel {f : ℝ → ℝ} {r : ℝ} (hr : 0 < r) :
    MassGap192.radialAverage f r = ∫ t in (0 : ℝ)..1, f (r * t) * (2 * Real.sqrt t)⁻¹ := by
  unfold MassGap192.radialAverage
  have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
    (fun s => f s * (Real.sqrt s)⁻¹) hr.ne'
  simp only [mul_zero, mul_one, smul_eq_mul] at h
  have e : ∀ t : ℝ, 0 ≤ t → f (r * t) * (2 * Real.sqrt t)⁻¹ =
      Real.sqrt r / 2 * (f (r * t) * (Real.sqrt (r * t))⁻¹) := by
    intro t ht
    rw [Real.sqrt_mul hr.le]
    rcases ht.eq_or_lt with h0 | h0
    · subst h0; simp
    · have h1 : 0 < Real.sqrt r := Real.sqrt_pos.2 hr
      have h2 : 0 < Real.sqrt t := Real.sqrt_pos.2 h0
      field_simp
  have hR : (∫ t in (0 : ℝ)..1, f (r * t) * (2 * Real.sqrt t)⁻¹) =
      Real.sqrt r / 2 * (r⁻¹ * ∫ s in (0 : ℝ)..r, f s * (Real.sqrt s)⁻¹) := by
    rw [intervalIntegral.integral_congr (g := fun t => Real.sqrt r / 2 *
      (f (r * t) * (Real.sqrt (r * t))⁻¹)) (fun t ht => by
        rw [uIcc_of_le zero_le_one] at ht; exact e t ht.1)]
    rw [intervalIntegral.integral_const_mul, h]
  rw [hR]
  have h1 : 0 < Real.sqrt r := Real.sqrt_pos.2 hr
  have h3 : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr.le
  rw [show r⁻¹ = (Real.sqrt r * Real.sqrt r)⁻¹ by rw [h3]]
  field_simp

end CriticalCollapse.MassGap194

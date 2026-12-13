module

public import Mathlib

@[expose] public section

namespace CriticalCollapse
namespace Gt18p

open MeasureTheory Set

/-- Graph node GT-18p#delta-geometry-log-estimates:
the weighted Cauchy–Schwarz inequality behind the logarithmic estimates.
The weight is the radius; its reciprocal integral is `Λ̂`. This general analysis
lemma states integrability explicitly; it does not assert the node's geometric estimates. -/
theorem weighted_integral_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {r f : α → ℝ} (hr : ∀ᵐ x ∂μ, 0 < r x) (hf : Integrable f μ)
    (hR : Integrable (fun x => (r x)⁻¹) μ)
    (hB : Integrable (fun x => r x * f x ^ 2) μ) :
    (∫ x, f x ∂μ) ^ 2 ≤ (∫ x, (r x)⁻¹ ∂μ) * (∫ x, r x * f x ^ 2 ∂μ) := by
  have hquad : ∀ t : ℝ, 0 ≤ (∫ x, (r x)⁻¹ ∂μ) * (t * t) +
      (-2 * ∫ x, f x ∂μ) * t + ∫ x, r x * f x ^ 2 ∂μ := by
    intro t
    have hpos : ∀ᵐ x ∂μ,
        0 ≤ r x * f x ^ 2 - (2 * t) * f x + t ^ 2 * (r x)⁻¹ := by
      filter_upwards [hr] with x hx
      have he : r x * f x ^ 2 - (2 * t) * f x + t ^ 2 * (r x)⁻¹ =
          r x * (f x - t / r x) ^ 2 := by
        field_simp
        ring
      rw [he]
      exact mul_nonneg hx.le (sq_nonneg _)
    have hi := integral_nonneg_of_ae hpos
    rw [integral_add (f := fun x => r x * f x ^ 2 - (2 * t) * f x)
        (g := fun x => t ^ 2 * (r x)⁻¹) (hB.sub (hf.const_mul (2 * t)))
        (hR.const_mul (t ^ 2)),
      integral_sub (f := fun x => r x * f x ^ 2) (g := fun x => (2 * t) * f x)
        hB (hf.const_mul (2 * t)), integral_const_mul, integral_const_mul] at hi
    nlinarith
  have hdisc := discrim_le_zero hquad
  unfold discrim at hdisc
  nlinarith

/-- Graph node GT-18p#delta-geometry-log-estimates:
the corresponding absolute integral estimate in square-root form. -/
theorem abs_weighted_integral_le_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {r f : α → ℝ} (hr : ∀ᵐ x ∂μ, 0 < r x) (hf : Integrable f μ)
    (hR : Integrable (fun x => (r x)⁻¹) μ)
    (hB : Integrable (fun x => r x * f x ^ 2) μ) :
    |∫ x, f x ∂μ| ≤ Real.sqrt ((∫ x, (r x)⁻¹ ∂μ) * (∫ x, r x * f x ^ 2 ∂μ)) := by
  have hsq := weighted_integral_sq_le hr hf hR hB
  have hnonneg : 0 ≤ (∫ x, (r x)⁻¹ ∂μ) * (∫ x, r x * f x ^ 2 ∂μ) :=
    (sq_nonneg _).trans hsq
  have hs := Real.sq_sqrt hnonneg
  have ha := sq_abs (∫ x, f x ∂μ)
  have hp := Real.sqrt_nonneg ((∫ x, (r x)⁻¹ ∂μ) * (∫ x, r x * f x ^ 2 ∂μ))
  nlinarith [abs_nonneg (∫ x, f x ∂μ)]

/-- Graph node GT-18p#delta-geometry-log-estimates:
weighted Cauchy–Schwarz on a closed null segment with a continuous positive radius. -/
theorem interval_weighted_integral_sq_le {a b : ℝ} (hab : a ≤ b) {r f : ℝ → ℝ}
    (hr : ContinuousOn r (Icc a b)) (hf : ContinuousOn f (Icc a b))
    (hrpos : ∀ x ∈ Icc a b, 0 < r x) :
    (∫ x in a..b, f x) ^ 2 ≤
      (∫ x in a..b, (r x)⁻¹) * (∫ x in a..b, r x * f x ^ 2) := by
  have hR := (hr.inv₀ (fun x hx => (hrpos x hx).ne')).intervalIntegrable_of_Icc (μ := volume) hab
  have hB := (hr.mul (hf.pow 2)).intervalIntegrable_of_Icc (μ := volume) hab
  have hF := hf.intervalIntegrable_of_Icc (μ := volume) hab
  have hp : ∀ᵐ x ∂volume.restrict (Ioc a b), 0 < r x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hrpos x (Ioc_subset_Icc_self hx)
  have hR' : Integrable (fun x => (r x)⁻¹) (volume.restrict (Ioc a b)) := by
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hR
  have hB' : Integrable (fun x => r x * f x ^ 2) (volume.restrict (Ioc a b)) := by
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hB
  have hF' : Integrable f (volume.restrict (Ioc a b)) := by
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hF
  simpa only [intervalIntegral.integral_of_le hab] using weighted_integral_sq_le hp hF' hR' hB'

end Gt18p
end CriticalCollapse

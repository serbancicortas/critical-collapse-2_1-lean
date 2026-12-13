module

public import CriticalCollapse.Proofs.MgEndB.SourceSetMoments
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section
namespace CriticalCollapse.MgEndB
open Set MeasureTheory
open scoped ENNReal

/-- Slice integrals over a measurable Bondi region are measurable in time;
continuity is needed only on that region. -/
theorem source_region_slice_measurable {U : Set (ℝ×ℝ)} {f : ℝ×ℝ → ℝ≥0∞}
    (hU : MeasurableSet U) (hf : ContinuousOn f U) :
    Measurable (fun s:ℝ => ∫⁻ y in (Prod.mk s ⁻¹' U), f (s,y)) := by
  classical
  have hm : Measurable (U.indicator f) := hf.measurable_piecewise continuousOn_const hU
  have he (s:ℝ) : (∫⁻ y in (Prod.mk s ⁻¹' U), f (s,y)) =
      ∫⁻ y, U.indicator f (s,y) := by
    rw [← lintegral_indicator (hU.preimage measurable_prodMk_left)]
    rfl
  simp_rw [he]
  exact hm.lintegral_prod_right'

end CriticalCollapse.MgEndB

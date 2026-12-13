module

public import CriticalCollapse.Proofs.MgEndB.SourceSetMoments

@[expose] public section
namespace CriticalCollapse.MgEndB
open Set MeasureTheory
open scoped ENNReal

/-- Parametric integration in Bondi time preserves the literal time-length
constant for arbitrary measurable regions. -/
theorem source_parametric_time {J : Set ℝ} {F g p : ℝ → ℝ≥0∞}
    {C c7 c8 L : ℝ} (hJ : MeasurableSet J) (hC : 0 ≤ C)
    (hL : volume J ≤ ENNReal.ofReal L)
    (hg : AEMeasurable g (volume.restrict J))
    (hp : AEMeasurable p (volume.restrict J))
    (hpt : ∀ s ∈ J, F s ≤ ENNReal.ofReal C+ENNReal.ofReal c7*g s+ENNReal.ofReal c8*p s) :
    (∫⁻ s in J,F s) ≤ ENNReal.ofReal (L*C)+
      ENNReal.ofReal c7*(∫⁻ s in J,g s)+ENNReal.ofReal c8*(∫⁻ s in J,p s) := by
  have hh := setLIntegral_mono' (μ := volume) hJ hpt
  rw [lintegral_add_right' _ (hp.const_mul _),lintegral_add_left' aemeasurable_const,
    setLIntegral_const,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hh
  have hb : ENNReal.ofReal C*volume J ≤ ENNReal.ofReal (L*C) := by
    rw [mul_comm L C,ENNReal.ofReal_mul hC]
    gcongr
  exact hh.trans (by gcongr)

end CriticalCollapse.MgEndB

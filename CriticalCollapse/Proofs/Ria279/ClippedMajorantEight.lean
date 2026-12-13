module

public import CriticalCollapse.Proofs.Ria279.ClippedIntegrabilitySeven

@[expose] public section
namespace CriticalCollapse.Ria279
open Set MeasureTheory CentreExt

/-- Graph node R63B-3-SRC-CLIPPED (RR-63B-STEPS L157):
nonnegative continuous source majorants on the full source triangle
bound their clipped-Delta integrals. This extends only the majorant. -/
theorem r63b3srcClipped_triangleExtension8 {u v seam : ℝ}
    (huv : u ≤ v) (hseam : u ≤ seam) {w : ℝ × ℝ → ℝ}
    (hw : ContinuousOn w (centreTriangle u v))
    (hw0 : ∀ p ∈ centreTriangle u v, 0 ≤ w p) :
    (∫ s in u..min v seam, ∫ t in s..v, w (s,t)) ≤
      ∫ s in u..v, ∫ t in s..v, w (s,t) := by
  have hfull : IntervalIntegrable (fun s => ∫ t in s..v, w (s,t)) volume u v := by
    have hh := (r63b3srcClipped_integrable7 (seam := v) huv huv
      (hw.mono (fun p hp => ⟨hp.1,(le_min_iff.mp hp.2.1).1,hp.2.2⟩))).1
    simpa only [min_self] using hh
  apply intervalIntegral.integral_mono_interval le_rfl (le_min huv hseam) (min_le_left _ _) _ hfull
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact intervalIntegral.integral_nonneg hs.2 (fun t ht => hw0 (s,t) ⟨hs.1.le,ht.1,ht.2⟩)

end CriticalCollapse.Ria279

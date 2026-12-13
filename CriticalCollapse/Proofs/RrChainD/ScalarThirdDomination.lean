module

public import CriticalCollapse.Proofs.RrChainD.PowerIntegrals
public import CriticalCollapse.Proofs.Rrx294.StripPointwise

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set Rrx294 MeasureTheory

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.5): integration of
a continuous scalar source on its horizontal closed-strip segment,
using an integrable majorant and its retained endpoint bound. -/
theorem strip2_horizontalSourceIntegralBound {uIn uEnd wEnd u w A B : ℝ}
    {F P : ℝ × ℝ → ℝ} (hp : (u,w) ∈ strip2 uIn uEnd wEnd)
    (hF : ContinuousOn F (strip2 uIn uEnd wEnd))
    (hP : IntervalIntegrable (fun s => P (s,w)) volume u uEnd)
    (hA : 0 ≤ A)
    (hsource : ∀ p ∈ strip2 uIn uEnd wEnd, |F p| ≤ A*P p)
    (hbound : (∫ s in u..uEnd, P (s,w)) ≤ B) :
    |∫ s in u..uEnd, F (s,w)| ≤ A*B := by
  have hmap : MapsTo (fun s => (s,w)) (Icc u uEnd) (strip2 uIn uEnd wEnd) := by
    intro s hs
    exact ⟨hp.1.trans hs.1,hs.2,hp.2.2⟩
  have hFi : IntervalIntegrable (fun s => F (s,w)) volume u uEnd := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hp.2.1]
    exact hF.comp (continuousOn_id.prodMk continuousOn_const) hmap
  calc
    _ ≤ ∫ s in u..uEnd, |F (s,w)| := intervalIntegral.abs_integral_le_integral_abs hp.2.1
    _ ≤ ∫ s in u..uEnd, A*P (s,w) :=
      intervalIntegral.integral_mono_on hp.2.1 hFi.abs (hP.const_mul A)
        (fun s hs => hsource (s,w) (hmap hs))
    _ = A*(∫ s in u..uEnd, P (s,w)) := intervalIntegral.integral_const_mul _ _
    _ ≤ A*B := mul_le_mul_of_nonneg_left hbound hA

end CriticalCollapse.RrChainD

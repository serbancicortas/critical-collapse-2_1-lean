module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set MeasureTheory

/-- Graph node RR-F1-L1, signed-transport calculus (RR-F1-DOWNSTREAM
L48–58): an additive boundary anomaly constant in u is transported exactly.
All derivatives are within the closed integration interval. -/
theorem rrF1L1_signedTransport {u seam coeff bg anomaly : ℝ} {f forcing : ℝ → ℝ}
    (hu : u ≤ seam)
    (hderiv : ∀ t ∈ Icc u seam, HasDerivWithinAt f (forcing t) (Icc u seam) t)
    (hint : IntervalIntegrable forcing volume u seam)
    (hboundary : f seam = coeff*bg+anomaly) :
    f u-anomaly = coeff*bg-∫ t in u..seam, forcing t := by
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu
    (fun t ht => (hderiv t ht).continuousWithinAt)
    (fun t ht => (hderiv t ⟨ht.1.le,ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)) hint
  rw [hboundary] at hFTC
  linarith only [hFTC]

/-- Graph node RR-F1-L1, signed-transport estimate (RR-F1-DOWNSTREAM
L48–66): the estimate subtracts the anomaly before taking the absolute value.
It yields the corrected unsigned bound with the same source coefficient. -/
theorem rrF1L1_transportBound {u seam coeff bg anomaly boundaryB bulkB : ℝ}
    {f forcing : ℝ → ℝ} (hu : u ≤ seam)
    (hderiv : ∀ t ∈ Icc u seam, HasDerivWithinAt f (forcing t) (Icc u seam) t)
    (hint : IntervalIntegrable forcing volume u seam)
    (hboundary : f seam = coeff*bg+anomaly)
    (hbg : |coeff*bg| ≤ boundaryB)
    (hbulk : (∫ t in u..seam, |forcing t|) ≤ bulkB) :
    |f u-anomaly| ≤ boundaryB+bulkB ∧
    |f u| ≤ boundaryB+bulkB+|anomaly| := by
  have hid := rrF1L1_signedTransport hu hderiv hint hboundary
  have htri := abs_sub_le (coeff*bg) 0 (∫ t in u..seam, forcing t)
  simp only [sub_zero,zero_sub,abs_neg] at htri
  have hi := intervalIntegral.abs_integral_le_integral_abs (f := forcing) (μ := volume) hu
  have hren : |f u-anomaly| ≤ boundaryB+bulkB := by rw [hid]; linarith
  refine ⟨hren,?_⟩
  have h := abs_add_le (f u-anomaly) anomaly
  rw [sub_add_cancel] at h
  linarith only [h,hren]

/-- Graph nodes R63B-4/RR-F1-L1, second-derivative shift
(RR-63B-STEPS Table T2-L2): subtracting the signed anomaly retains the
second-order Lambda/2 correction, including its boundary mismatch. -/
theorem rrF1L1_shiftedTransport {u seam eps Λ bg anomaly : ℝ} {f forcing : ℝ → ℝ}
    (hu : u ≤ seam)
    (hderiv : ∀ t ∈ Icc u seam, HasDerivWithinAt f (forcing t) (Icc u seam) t)
    (hint : IntervalIntegrable forcing volume u seam)
    (hboundary : f seam = (1-eps)^2*bg+anomaly) :
    f u+Λ/2-anomaly = (1-eps)^2*(bg+Λ/2) + eps*(2-eps)*Λ/2 -
      ∫ t in u..seam, forcing t := by
  have h := rrF1L1_signedTransport hu hderiv hint hboundary
  nlinarith only [h]

end CriticalCollapse.RrChainA

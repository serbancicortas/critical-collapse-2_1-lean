module

public import CriticalCollapse.Proofs.Riasm275.MetricRadiusThirdJet

@[expose] public section
namespace CriticalCollapse.Riasm275.MetricBridge
open Set

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810; RI-GAPS-A
L135-L136): differentiating a fixed source first-partial evaluation
commutes with the second source differential. This identifies the
Hessian of a first partial, rather than assuming an extra source jet. -/
theorem sourcePartial_second_zero {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 3 f D)
    {p : ℝ × ℝ} (hp : p ∈ D)
    (hthird : fderivWithin ℝ (fderivWithin ℝ (fderivWithin ℝ f D) D) D p = 0)
    (v : ℝ × ℝ) :
    fderivWithin ℝ (fderivWithin ℝ (fun q => fderivWithin ℝ f D q v) D) D p = 0 := by
  have hdf := hf.fderivWithin hD (m := 2) (by norm_num)
  have hg : ContDiffOn ℝ 2 (fun q => fderivWithin ℝ f D q v) D :=
    hdf.clm_apply contDiffOn_const
  have H (e d : ℝ × ℝ) :
      fderivWithin ℝ (fun q => fderivWithin ℝ (fun z => fderivWithin ℝ f D z v) D q d) D p e = 0 := by
    rw [third_derivative_evaluation hD hf hp e d v,hthird]
    simp
  apply second_derivative_zero hD hg hp
  · exact H (1,0) (1,0)
  · exact H (1,0) (0,1)
  · exact H (0,1) (1,0)
  · exact H (0,1) (0,1)

end CriticalCollapse.Riasm275.MetricBridge

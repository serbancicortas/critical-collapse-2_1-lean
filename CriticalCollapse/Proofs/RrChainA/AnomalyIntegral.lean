module

public import CriticalCollapse.Proofs.RrChainA.Anomaly
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set GammaCe MeasureTheory

/-- Graph node R63B-4, K4e (RR-63B-STEPS L235–239): integrating the
actual signed anomaly derivative across the seam contributes precisely H,
including its source normalization H(a)=0. No absolute value replaces H. -/
theorem r63b4_signedSeamIntegral {a b eps Λ : ℝ}
    (D : NonCollapsingSolutionData a b eps Λ) {v : ℝ} (hv : v ∈ Icc a b) :
    (∫ w in a..v, eps*(2-eps)*
      (partialV D.domain (partialV D.domain D.radius) (a,w) /
        partialV D.domain D.radius (a,w))) =
      eps*(2-eps)*Real.log (2*partialV D.domain D.radius (a,v)) := by
  have hdr2 : ContDiffOn ℝ 2 (partialV D.domain D.radius) D.domain :=
    DoubleNull.contDiffOn_partialV (D.solution.2.2.2.1.of_le (by norm_num)) D.solution.2.1
  have hdr1 : ContDiffOn ℝ 1 (partialV D.domain (partialV D.domain D.radius)) D.domain :=
    DoubleNull.contDiffOn_partialV hdr2 D.solution.2.1
  have hpath : ContinuousOn (fun w : ℝ => ((a,w) : ℝ × ℝ)) (Icc a b) :=
    continuousOn_const.prodMk continuousOn_id
  have hc1 := hdr2.continuousOn.comp hpath D.cone
  have hc2 := hdr1.continuousOn.comp hpath D.cone
  have hc : ContinuousOn (fun w => eps*(2-eps)*
      (partialV D.domain (partialV D.domain D.radius) (a,w) /
        partialV D.domain D.radius (a,w))) (Icc a b) :=
    continuousOn_const.mul (hc2.div hc1 (fun w hw => (D.dRadius_pos w hw).ne'))
  have hsub : Icc a v ⊆ Icc a b := fun w hw => ⟨hw.1,hw.2.trans hv.2⟩
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hv.1
    (fun w hw => (rrF1H_firstDerivative D (hsub hw)).continuousWithinAt.mono hsub)
    (fun w hw => ((rrF1H_firstDerivative D (hsub ⟨hw.1.le,hw.2.le⟩)).mono hsub).hasDerivAt
      (Icc_mem_nhds hw.1 hw.2))
    ((hc.mono hsub).intervalIntegrable_of_Icc (μ := volume) hv.1)
  simpa only [D.dRadius_vertex,show (2 : ℝ)*(1/2) = 1 by norm_num,
    Real.log_one,mul_zero,sub_zero] using hFTC

end CriticalCollapse.RrChainA

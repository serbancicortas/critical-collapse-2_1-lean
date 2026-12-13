module

public import CriticalCollapse.Proofs.SideS3.S0RadialTrace

/-! # The second radial centre trace in GT-CT-S0
Source: L.275–277.
-/

@[expose] public section
namespace CriticalCollapse.SideS3
open Real Set MeasureTheory intervalIntegral Filter Topology
  CriticalCollapse.Abel CriticalCollapse.SideS CriticalCollapse.SideS2

/-- Graph node GT-CT-S0 (L.275–277): multiplying a function continuous at the
centre by the radial coordinate has the expected full within-domain differential there. -/
lemma hasFDerivWithinAt_radial_mul {D : Set (ℝ × ℝ)} {A : ℝ × ℝ → ℝ} {t : ℝ}
    (hA : ContinuousWithinAt A D (0,t)) :
    HasFDerivWithinAt (fun q : ℝ × ℝ => q.1*A q)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (A (0,t))) D (0,t) := by
  rw [hasFDerivWithinAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  have he := hA.tendsto.eventually (Metric.ball_mem_nhds (A (0,t)) hε)
  filter_upwards [he] with q hq
  have hb : |A q-A (0,t)| < ε := by simpa only [Metric.mem_ball,Real.dist_eq] using hq
  have hf : |q.1| ≤ ‖q-(0,t)‖ := by
    have h := norm_fst_le (q-(0,t))
    simpa only [Prod.fst_sub,sub_zero,Real.norm_eq_abs] using h
  simp only [zero_mul,sub_zero,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_fst',Prod.fst_sub,smul_eq_mul,Real.norm_eq_abs]
  calc
    |q.1*A q-q.1*A (0,t)| = |q.1| * |A q-A (0,t)| := by rw [← mul_sub,abs_mul]
    _ ≤ ‖q-(0,t)‖*ε := mul_le_mul hf hb.le (abs_nonneg _) (norm_nonneg _)
    _ = _ := mul_comm _ _

/-- Graph node GT-CT-S0 (L.249, L.275–277): the actual frozen second radial
partial of S is g/2 at every centre point of the nondegenerate closed triangle. -/
theorem gtCtS0_secondRadialCentre {t₀ δ : ℝ} (hδ : 0 < δ) {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (sideTriangle t₀ δ)) {t : ℝ}
    (ht : (0,t) ∈ sideTriangle t₀ δ) :
    partialU (sideTriangle t₀ δ) (partialU (sideTriangle t₀ δ) (sideS g)) (0,t) =
      (1/2)*g (0,t) := by
  have hd := hasFDerivWithinAt_radial_mul ((continuousOn_s0RadialTrace hδ hg) (0,t) ht)
  have he := gtCtS0_radialTrace hδ hg
  have hd' := hd.congr (fun q hq => he hq) (he ht)
  rw [partialU,hd'.fderivWithin (uniqueDiffOn_sideTriangle hδ (0,t) ht)]
  simpa only [ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.coe_fst',
    smul_eq_mul,one_mul] using gtCtS0_radialTrace_center t₀ δ g t

end CriticalCollapse.SideS3

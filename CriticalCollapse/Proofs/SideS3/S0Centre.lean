module

public import CriticalCollapse.Proofs.SideS3.S0Time

/-! # The proved centre clauses of GT-CT-S0
Source: L.249, L.276.
The second radial trace is not asserted in this file.
-/

@[expose] public section
namespace CriticalCollapse.SideS3
open Real Set MeasureTheory intervalIntegral Filter Topology
  CriticalCollapse.Abel CriticalCollapse.SideS CriticalCollapse.SideS2 CriticalCollapse.Loc4b

/-- Graph node GT-CT-S0 (L.249, L.276): S and its first radial derivative vanish
at the centre, and the two derivatives of its temporal partial vanish there. -/
theorem gtCtS0_zeroCentreData {t₀ δ : ℝ} (hδ : 0 < δ) {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (sideTriangle t₀ δ)) {t : ℝ}
    (ht : (0,t) ∈ sideTriangle t₀ δ) :
    sideS g (0,t) = 0 ∧ partialU (sideTriangle t₀ δ) (sideS g) (0,t) = 0 ∧
      partialV (sideTriangle t₀ δ) (partialV (sideTriangle t₀ δ) (sideS g)) (0,t) = 0 ∧
      partialU (sideTriangle t₀ δ) (partialV (sideTriangle t₀ δ) (sideS g)) (0,t) = 0 := by
  have hb := gtCtS0_timeSecond_bounds hδ hg (0,t) ht
  simp only [zero_mul,mul_zero] at hb
  exact ⟨by simp [sideS],by simp [partialU,fderivWithin_sideS_center hg.continuousOn],
    abs_nonpos_iff.mp hb.1,abs_nonpos_iff.mp hb.2⟩

/-- Graph node GT-CT-S0 (L.276): both derivatives of the temporal partial
extend continuously to the whole closed triangle, including Γ. -/
theorem gtCtS0_timeHessian_continuous {t₀ δ : ℝ} (hδ : 0 < δ) {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (sideTriangle t₀ δ)) :
    ContinuousOn (partialV (sideTriangle t₀ δ) (partialV (sideTriangle t₀ δ) (sideS g)))
      (sideTriangle t₀ δ) ∧
    ContinuousOn (partialU (sideTriangle t₀ δ) (partialV (sideTriangle t₀ δ) (sideS g)))
      (sideTriangle t₀ δ) := by
  have hc := (gtCtS0_timePartial_C1 hδ hg).continuousOn_fderivWithin
    (uniqueDiffOn_sideTriangle hδ) (by norm_num)
  exact ⟨hc.clm_apply continuousOn_const,hc.clm_apply continuousOn_const⟩

end CriticalCollapse.SideS3

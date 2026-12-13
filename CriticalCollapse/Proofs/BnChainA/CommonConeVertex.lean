module

public import CriticalCollapse.Proofs.BnChainA.CommonCoordinate
public import CriticalCollapse.Proofs.CovRootA.Chart

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set

/-- Graph node BND-O1, agreement with the vertex portion of the outgoing
data.
The common coordinate equals the original centre-normalized coordinate
near the vertex. The prescribed old-V lapse factor therefore cancels
with the actual inverse Jacobian, including at the closed vertex. -/
theorem bndO1_common_cone_negative_trace {n : ℕ} (hn : 4 ≤ n)
    {uS vStar B : ℝ} (huS : uS < vStar) (hvStar : vStar < 0) (hB : 0 ≤ B)
    {r Ω φ R O P : ℝ → ℝ}
    (hTrace : ∀ v ∈ Icc uS vStar,
      r (B0.b0Vchart n v) = R v ∧
      Ω (B0.b0Vchart n v) =
        (2*(n:ℝ)*|B0.b0Vchart n v|^(2*(n:ℝ)-1))*O v ∧
      φ (B0.b0Vchart n v) = P v) :
    let H := bnc01CommonCoordinate n vStar
    let T := Icc (B0.b0VGamma n uS) B
    let S := Icc uS (H B)
    let G := Function.invFunOn H T
    ∀ v ∈ Icc uS vStar,
      r (G v) = R v ∧
      Real.log (derivWithin G S v * Ω (G v)) = Real.log (O v) ∧
      φ (G v) = P v := by
  intro H T S G
  have hn1 : 1 ≤ n := by omega
  have hAB : B0.b0VGamma n uS < B :=
    (B0.b0Vchart_neg (huS.trans hvStar)).trans_le hB
  have hStart : H (B0.b0VGamma n uS) = uS := bnc01_common_centre hn1 hvStar huS.le
  have hEnd : H (B0.b0VGamma n vStar) = vStar := bnc01_common_centre hn1 hvStar le_rfl
  have hd := (bnc01_common_compact_charts hn1 hvStar hAB).1
  change DoubleNull.IsIncrDiffeoOn 4 H G T (Icc (H (B0.b0VGamma n uS)) (H B)) at hd
  rw [hStart] at hd
  have hMono : StrictMono H := (bnc01_common_smooth hn1 hvStar).2.1
  have hsub : Icc uS vStar ⊆ S := by
    intro v hv
    refine ⟨hv.1,hv.2.trans ?_⟩
    rw [← hEnd]
    exact hMono.monotone ((B0.b0Vchart_neg hvStar).le.trans hB)
  have hEq : EqOn G (B0.b0Vchart n) (Icc uS vStar) := by
    intro v hv
    have hv0 := hv.2.trans_lt hvStar
    have hV : B0.b0Vchart n v ∈ T :=
      ⟨(B0.b0Vchart_le_iff hn1 (huS.trans hvStar) hv0).mpr hv.1,
        (B0.b0Vchart_neg hv0).le.trans hB⟩
    have hV' : H (B0.b0Vchart n v) = v := bnc01_common_centre hn1 hvStar hv.2
    simpa only [hV'] using hd.leftInvOn hV
  intro v hv
  have hv0 := hv.2.trans_lt hvStar
  have hJac := CovRootA.centreChartJacobian hn hv0
  have hdV : derivWithin G S v = deriv (B0.b0VGamma n) v := by
    rw [← derivWithin_subset hsub (uniqueDiffOn_Icc huS v hv)
      (hd.contDiffOn_inv.differentiableOn (by norm_num) v (hsub hv)),
      derivWithin_congr hEq (hEq hv)]
    exact hJac.2.1.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc huS v hv)
  obtain ⟨hR,hO,hP⟩ := hTrace v hv
  refine ⟨(congrArg r (hEq hv)).trans hR,?_,(congrArg φ (hEq hv)).trans hP⟩
  rw [hEq hv,hO,hdV,← mul_assoc,mul_comm (deriv (B0.b0VGamma n) v)]
  change Real.log ((2*(n:ℝ)*|B0.b0VGamma n v|^(2*(n:ℝ)-1) *
    deriv (B0.b0VGamma n) v)*O v) = _
  rw [hJac.2.2,one_mul]

end CriticalCollapse.BnChainA

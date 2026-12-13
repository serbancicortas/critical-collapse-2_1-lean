module

public import CriticalCollapse.Proofs.RrChainB.CurveCutoff
public import CriticalCollapse.Proofs.RrChainC.CurveBackgroundRestriction
public import CriticalCollapse.Proofs.RrChainC.MatchingConeRegionI

@[expose] public section

namespace CriticalCollapse.RrChainC
open Set Elem NCData Ri211 Rrx294 RrChainA RrChainB GammaCe

/-- Graph node RR-F1-T2 (RR-64A-CLOSE §§1.3, 2.0 and RR-F1-DOWNSTREAM T2).
On the reviewed RR-64-A cutoff, the curve-data carrier restricts to the
background of the chart theorem while retaining the same perturbed fields
and the actual derivative that defines the chart. -/
theorem rrF1T2_matchingConeCarrier {n : ℕ} {Λ c eps uIn : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0)
    (hc : c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)))
    (huIn : uIn ∈ Ico (-(min 1
      (((2:ℝ)^(33/20:ℝ)*curveCoeffEps
        (Real.sqrt ((2*(n:ℝ)-1)/(2*(n:ℝ)))) Λ 0)^(-4/7:ℝ)))) 0)
    (he : eps ∈ Ioc (0:ℝ)
      (min (1/16) (1/(16*(1+|Real.log |Λ|/Real.log 4|)))))
    (heCone : eps < eps1 uIn)
    (D : NonCollapsingSolutionData (uEps eps) (epsilonSeam c Λ eps) eps Λ)
    (hD : D.domain = regionK (c^2) (curveCoeffEps c Λ 0/4) uIn)
    (hCenter : HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi) :
    ∃ E : NonCollapsingSolutionData (uEps eps) (epsilonSeam c Λ eps) eps Λ,
      E.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn ∧
      E.domainEps = D.domainEps ∧ E.OmegaSq = D.OmegaSq ∧
      E.radius = D.radius ∧ E.phi = D.phi ∧
      E.OmegaEpsSq = D.OmegaEpsSq ∧ E.radiusEps = D.radiusEps ∧ E.phiEps = D.phiEps ∧
      HasCenterData E.domain (phiCenterLog c) E.OmegaSq E.radius E.phi ∧
      EqOn (fun v => partialV E.domain E.radius (uEps eps,v))
        (fun v => partialV D.domain D.radius (uEps eps,v))
        (Icc (uEps eps) (epsilonSeam c Λ eps)) := by
  let d := (2*(n:ℝ)-1)/(2*(n:ℝ))
  let K₀ := curveCoeffEps (Real.sqrt d) Λ 0
  let U := ((2:ℝ)^(33/20:ℝ)*K₀)^(-4/7:ℝ)
  obtain ⟨hc0,hc1⟩ := rrP_sourceParameterBounds hn hc
  have hCanonical : curveCoeffEps c Λ 0 = K₀ := by
    have hEq : c^2 = (Real.sqrt d)^2 := hc.trans (Real.sq_sqrt (hc ▸ sq_nonneg c)).symm
    dsimp [K₀,curveCoeffEps,zEps,cEps]
    simp only [sub_zero,one_mul,hEq]
  have hK : 0 < K₀ := rrP_curveCoefficient_pos hΛ
  have hCap : |uIn| ≤ min 1 U := by
    rw [abs_of_neg huIn.2]
    exact neg_le.mp huIn.1
  have huOne := hCap.trans (min_le_left _ _)
  have hAbs : 0 < |uIn| := abs_pos.mpr huIn.2.ne
  have hIn : -1 ≤ uIn := by
    rw [abs_of_neg huIn.2] at huOne
    linarith only [huOne]
  have hInStrict : -1 < uIn := by
    refine lt_of_le_of_ne hIn ?_
    intro h
    have heZero : eps1 (-1) = 0 := by norm_num [eps1]
    rw [← h,heZero] at heCone
    exact (not_lt_of_ge he.1.le) heCone
  have ha : uIn ≤ uEps eps :=
    ((bn01_between_iff huIn.2 hInStrict he.1).2 heCone).1.le
  have hHalf := rr64A_reviewedCurveCutoff hK hK
    (le_mul_of_one_le_left hK.le (Real.one_le_rpow (by norm_num) (by norm_num)))
    (show 3/4 ≤ c^2 by linarith only [hc0]) hAbs huOne (hCap.trans (min_le_right _ _))
  have hWidth : curveCoeffEps c Λ 0*|uIn|^(c^2+1) < 1 := by
    rw [hCanonical]
    have hPower : |uIn|^(c^2+2) = |uIn|^(c^2+1)*|uIn| := by
      rw [show c^2+2 = c^2+1+1 by ring,Real.rpow_add hAbs,Real.rpow_one]
    rw [hPower,← mul_assoc] at hHalf
    have hBound : K₀*|uIn|^(c^2+1) ≤ 1/2 :=
      le_of_mul_le_mul_right (by nlinarith only [hHalf]) hAbs
    exact hBound.trans_lt (by norm_num)
  obtain ⟨hUnique,hSub⟩ := rrF1T2_narrowRegionIGeometry hΛ huIn.2 hWidth
  exact rrF1T2_restrictCurveBackground D hUnique (hD.symm ▸ hSub)
    (rrF1T2_matchingConeInRegionI hΛ hc0 hc1 he.1
      (he.2.trans (min_le_left _ _)) (he.2.trans (min_le_right _ _)) hIn ha) hCenter

end CriticalCollapse.RrChainC

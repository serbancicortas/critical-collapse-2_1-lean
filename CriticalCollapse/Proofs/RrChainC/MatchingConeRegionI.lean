module

public import CriticalCollapse.Proofs.RrChainA.SourceCurveRatio
public import CriticalCollapse.Proofs.Riabc272.RegionRegular

@[expose] public section

namespace CriticalCollapse.RrChainC
open Set Elem NCData Ri211 Rrx294 RrChainA

/-- Graph node RR-F1-T2 (RR-F1-DOWNSTREAM T2, RR-P4(ii)).
The entire prescribed outgoing cone, including the center and the matching
point, fits in the narrower background Region I. -/
theorem rrF1T2_matchingConeInRegionI {c Λ eps uIn : ℝ} (hΛ : Λ < 0)
    (hc0 : (7/8 : ℝ) ≤ c^2) (hc1 : c^2 < 1)
    (heps : 0 < eps) (he16 : eps ≤ 1/16)
    (heP4 : eps ≤ 1/(16*(1+|Real.log (|Λ|)/Real.log 4|)))
    (huIn : -1 ≤ uIn) (hu : uIn ≤ uEps eps) :
    ∀ v ∈ Icc (uEps eps) (epsilonSeam c Λ eps),
      (uEps eps,v) ∈ regionK (c^2) (curveCoeffEps c Λ 0) uIn := by
  intro v hv
  have hc : cEps c 0 ≠ 0 := by
    have hc' : c ≠ 0 := sq_pos_iff.mp (by linarith only [hc0])
    simpa [cEps] using hc'
  have hK : 0 < curveCoeffEps c Λ 0 := rrP_curveCoefficient_pos hΛ
  have he : uEps eps < 0 := uEps_neg heps
  have hBackground : vCurveEps c Λ 0 (uEps eps) =
      -(curveCoeffEps c Λ 0*|uEps eps|^(c^2+2)) := by
    rw [rrP_curveFormula hc]
    simp [cEps]
  have hNeg : vCurveEps c Λ 0 (uEps eps) < 0 := by
    rw [hBackground]
    exact neg_neg_of_pos (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr he.ne) _))
  have hShift := rrP_parameterShifts hc0 hc1 heps.le he16
  have hcEps : cEps c eps ≠ 0 := sq_pos_iff.mp (by linarith only [hShift.2.2.2.1])
  have hbNeg : epsilonSeam c Λ eps < 0 := vCurveEps_neg c Λ eps _ hΛ hcEps he
  have hRatio := (rrP_sourceCurveRatio hΛ hc0 hc1 heps he16 heP4 huIn).2
  change (2 : ℝ)^(11/10 : ℝ)*|vCurveEps c Λ 0 (uEps eps)| ≤
    |epsilonSeam c Λ eps| at hRatio
  have hSize : |vCurveEps c Λ 0 (uEps eps)| ≤ |epsilonSeam c Λ eps| :=
    (le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_rpow (by norm_num) (by norm_num))).trans hRatio
  rw [abs_of_neg hNeg,abs_of_neg hbNeg] at hSize
  have hb : epsilonSeam c Λ eps ≤ vCurveEps c Λ 0 (uEps eps) := neg_le_neg_iff.mp hSize
  exact ⟨hu,he,hv.1,hv.2.trans (hb.trans_eq hBackground)⟩

/-- Graph node RR-F1-T2 (RR-64A-CLOSE §1.3).
The standard Region I background is a unique-differentiation subdomain of
the widened background used by the curve-data theorem. -/
theorem rrF1T2_narrowRegionIGeometry {c Λ uIn : ℝ} (hΛ : Λ < 0)
    (huIn : uIn < 0)
    (hWidth : curveCoeffEps c Λ 0*|uIn|^(c^2+1) < 1) :
    UniqueDiffOn ℝ (regionK (c^2) (curveCoeffEps c Λ 0) uIn) ∧
    regionK (c^2) (curveCoeffEps c Λ 0) uIn ⊆
      regionK (c^2) (curveCoeffEps c Λ 0/4) uIn := by
  have hK : 0 < curveCoeffEps c Λ 0 := rrP_curveCoefficient_pos hΛ
  refine ⟨Riabc272.riaBc_region_uniqueDiff (sq_nonneg c) hK huIn hWidth, ?_⟩
  intro p hp
  refine ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans ?_⟩
  exact neg_le_neg (mul_le_mul_of_nonneg_right (by linarith only [hK])
    (Real.rpow_nonneg (abs_nonneg _) _))

end CriticalCollapse.RrChainC

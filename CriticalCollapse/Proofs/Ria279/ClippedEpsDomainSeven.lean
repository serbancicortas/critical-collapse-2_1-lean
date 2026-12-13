module

public import CriticalCollapse.Proofs.Ria279.ClippedGeometrySeven
public import CriticalCollapse.Proofs.NCData.Regions

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt GarfExact NCData

/-- R63B-3-SRC-CLIPPED, RR-63B-STEPS L129: the source Delta is
contained in the landed R^I_eps carrier because its upper curve increases. -/
theorem r63b3srcClipped_epsContainment7 {uIn seam c Λ eps u v : ℝ}
    (hseam : seam < 0) (hroot : (u,v) ∈ regionIEps uIn seam c Λ eps) :
    clippedDelta7 u v seam ⊆ regionIEps uIn seam c Λ eps := by
  intro p hp
  have hu : u < 0 := hroot.2.1.trans_lt hseam
  have hp0 : p.1 < 0 := (le_min_iff.mp hp.2.1).2.trans_lt hseam
  have habs : |p.1| ≤ |u| := by
    rw [abs_of_neg hp0,abs_of_neg hu]
    linarith only [hp.1]
  have ha : 0 ≤ alphaEps c eps := by unfold alphaEps; positivity
  have he : 0 ≤ 1+alphaEps c eps/(cEps c eps)^2 := by positivity
  have hpow := Real.rpow_le_rpow (abs_nonneg p.1) habs he
  have hm := mul_le_mul_of_nonneg_left hpow
    (mul_nonneg (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 4) (zEps c eps))
      (Real.rpow_nonneg (abs_nonneg Λ) (1/(cEps c eps)^2)))
  have hcurve : vCurveEps c Λ eps u ≤ vCurveEps c Λ eps p.1 := by
    dsimp only [vCurveEps]
    simp only [Real.rpow_eq_pow]
    nlinarith only [hm]
  exact ⟨hroot.1.trans hp.1,(le_min_iff.mp hp.2.1).2,
    (le_min_iff.mp hp.2.1).1,hp.2.2.trans (hroot.2.2.2.trans hcurve)⟩

/-- R63B-3-SRC-CLIPPED, source region and parameter range: the actual
R^I_eps lies in the frozen negative Garfinkle domain, including its centre. -/
theorem r63b3srcClipped_epsD07 {uIn seam c Λ eps : ℝ}
    (hΛ : Λ < 0) (hseam : seam < 0) :
    regionIEps uIn seam c Λ eps ⊆ D0 := by
  intro p hp
  have hp0 : p.1 < 0 := hp.2.1.trans_lt hseam
  have hK : 0 < Real.rpow 4 (zEps c eps)*Real.rpow |Λ| (1/(cEps c eps)^2) :=
    mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)
  have hP : 0 < |p.1|^(1+alphaEps c eps/(cEps c eps)^2) :=
    Real.rpow_pos_of_pos (abs_pos.mpr hp0.ne) _
  have hv : vCurveEps c Λ eps p.1 < 0 := by
    dsimp only [vCurveEps]
    simp only [Real.rpow_eq_pow] at hK ⊢
    nlinarith only [mul_pos hK hP]
  exact ⟨hp.2.2.1,hp.2.2.2.trans_lt hv⟩

end CriticalCollapse.Ria279

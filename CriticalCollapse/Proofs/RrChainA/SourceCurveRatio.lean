module

public import CriticalCollapse.Proofs.RrChainA.CurveInclusions
public import CriticalCollapse.Proofs.Rrx294.Parameters

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set Elem NCData Rrx294

/-- RR-P4(ii) (P63-65-RERUNS L118–125, correction C6):
the literal epsilon-to-background curve quotient on the closed outgoing
range, and its stronger lower bound at the source endpoint. -/
theorem rrP_sourceCurveRatio {c Λ eps uIn : ℝ} (hΛ : Λ < 0)
    (hc0 : (7/8 : ℝ) ≤ c^2) (hc1 : c^2 < 1)
    (heps : 0 < eps) (he16 : eps ≤ 1/16)
    (heP4 : eps ≤ 1/(16*(1+|Real.log (|Λ|)/Real.log 4|))) (huIn : -1 ≤ uIn) :
    let K := curveCoeffEps c Λ 0
    let Ke := curveCoeffEps c Λ eps
    let a := c^2
    let ae := (cEps c eps)^2
    (∀ u ∈ Icc uIn (uEps eps),
      |vCurveEps c Λ eps u|/|vCurveEps c Λ 0 u| = (Ke/K)*|u|^(-(a-ae)) ∧
      (2 : ℝ)^(-(1/2 : ℝ)) ≤ |vCurveEps c Λ eps u|/|vCurveEps c Λ 0 u| ∧
      |vCurveEps c Λ eps u|/|vCurveEps c Λ 0 u| ≤ (2 : ℝ)^(1/2 : ℝ)*(4 : ℝ)^a) ∧
    (2 : ℝ)^(11/10 : ℝ)*|vCurveEps c Λ 0 (uEps eps)| ≤
      |vCurveEps c Λ eps (uEps eps)| := by
  intro K Ke a ae
  have hK : 0 < K := rrP_curveCoefficient_pos hΛ
  have hKe : 0 < Ke := rrP_curveCoefficient_pos hΛ
  have hPar := rrP_parameterShifts hc0 hc1 heps.le he16
  have hra := rrP_curveCoefficientRatio hΛ hc0 hc1 heps.le he16 heP4
  have hce : cEps c eps ≠ 0 := sq_pos_iff.mp (by linarith only [hPar.2.2.2.1])
  have hc : cEps c 0 ≠ 0 := by simp [cEps]; exact sq_pos_iff.mp (by linarith)
  have hshift : a-ae = eps*(2-eps)*a := hPar.1
  have ha0 : 0 ≤ a := sq_nonneg _
  have hmono : 0 ≤ a-ae := sub_nonneg.mpr hPar.2.2.2.2.1
  have hseam := uEps_neg heps
  have hQuot (u : ℝ) (hu : u < 0) :
      |vCurveEps c Λ eps u|/|vCurveEps c Λ 0 u| = (Ke/K)*|u|^(-(a-ae)) := by
    rw [rrP_curveFormula hce,rrP_curveFormula hc,abs_neg,abs_neg]
    have he : (cEps c 0)^2 = a := by simp [cEps,a]
    rw [he,abs_of_nonneg (mul_nonneg hKe.le (Real.rpow_nonneg (abs_nonneg _) _)),
      abs_of_nonneg (mul_nonneg hK.le (Real.rpow_nonneg (abs_nonneg _) _)),mul_div_mul_comm,
      ← Real.rpow_sub (abs_pos.mpr hu.ne)]
    congr 2
    ring
  have hPower (u : ℝ) (hu : u < 0) (hEnd : u ≤ uEps eps) :
      |u|^(-(a-ae)) ≤ (2 : ℝ)^(a*(2-eps)) := by
    have hAbs : |uEps eps| ≤ |u| := by
      rw [abs_of_neg hu,abs_of_neg hseam]
      exact neg_le_neg hEnd
    calc
      _ ≤ |uEps eps|^(-(a-ae)) :=
        Real.rpow_le_rpow_of_nonpos (abs_pos.mpr hseam.ne) hAbs (neg_nonpos.mpr hmono)
      _ = _ := by
        rw [abs_uEps,← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),hshift]
        congr 1
        field_simp
  constructor
  · intro u hu
    have hu0 := hu.2.trans_lt hseam
    have hU : |u| ≤ 1 := by rw [abs_of_neg hu0]; linarith only [huIn,hu.1]
    have hlow : 1 ≤ |u|^(-(a-ae)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos (abs_pos.mpr hu0.ne) hU (neg_nonpos.mpr hmono)
    have hhigh : (2 : ℝ)^(a*(2-eps)) ≤ (4 : ℝ)^a := by
      rw [show (4 : ℝ) = 2^(2 : ℝ) by norm_num,← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by nlinarith only [mul_nonneg ha0 heps.le])
    refine ⟨hQuot u hu0,?_,?_⟩
    · rw [hQuot u hu0]
      exact hra.1.trans (le_mul_of_one_le_right (div_nonneg hKe.le hK.le) hlow)
    · rw [hQuot u hu0]
      exact mul_le_mul hra.2 ((hPower u hu0 hu.2).trans hhigh) (by positivity) (by positivity)
  · have hb : 0 < |vCurveEps c Λ 0 (uEps eps)| := by
      rw [rrP_curveFormula hc,abs_neg]
      exact abs_pos.mpr (mul_ne_zero hK.ne' (Real.rpow_pos_of_pos (abs_pos.mpr hseam.ne) _).ne')
    apply (le_div_iff₀ hb).mp
    rw [hQuot _ hseam,abs_uEps,← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),hshift]
    have hexp : -(1/eps)*(-(eps*(2-eps)*a)) = a*(2-eps) := by
      field_simp
    rw [hexp]
    calc
      _ ≤ (2 : ℝ)^(-(1/2 : ℝ)+a*(2-eps)) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have hm := mul_le_mul_of_nonneg_right hc0 (show 0 ≤ 2-eps by linarith)
        linarith only [hm,he16]
      _ = (2 : ℝ)^(-(1/2 : ℝ))*(2 : ℝ)^(a*(2-eps)) := Real.rpow_add (by norm_num) _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hra.1 (by positivity)

end CriticalCollapse.RrChainA

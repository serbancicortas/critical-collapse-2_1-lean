module

public import CriticalCollapse.Proofs.RrChainA.CurveInclusions
public import CriticalCollapse.Proofs.RrChainC.FirstStripObjects

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set NCData Elem GammaCe Rrx294 RrChainC

/-- Graph node RR-F1-CH-DEF (RR-F1-DOWNSTREAM section 3.1): the
actual first-strip lower bound on |v| controls both the exponent shift
and the anomaly's normalized cutoff weight. The constant precedes c,
epsilon and the coordinate. No quantitative chart premise is assumed. -/
theorem rrF1ChDef_sourcePowerWeights {n : ℕ} {L : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) :
    ∃ W ≥ 1, ∀ c eps v : ℝ,
      c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
      0 < eps → eps ≤ 1/16 → v ≤ epsilonSeam c L eps →
      v < 0 ∧ |v|^((cEps c eps)^2-c^2) ≤ W ∧
        |uEps eps|^(c^2+2)/|v| ≤ W := by
  obtain ⟨K,hK,_Khi,_hKhi,HK⟩ := rrP_uniformCurveCoefficient hn hL
  let M := max 1 K⁻¹
  let W := 64*M
  have hM : 1 ≤ M := le_max_left _ _
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one hM
  refine ⟨W,by dsimp [W]; linarith only [hM],?_⟩
  intro c eps v hc he he16 hv
  obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hp := rrP_parameterShifts hc0 hc1 he.le he16
  have hce : cEps c eps ≠ 0 := sq_pos_iff.mp (by linarith only [hp.2.2.2.1])
  have hb := vCurveEps_neg c L eps (uEps eps) hL hce (uEps_neg he)
  have hv0 : v < 0 := hv.trans_lt hb
  let A := |uEps eps|
  let d := c^2-(cEps c eps)^2
  have hA : 0 < A := abs_pos.mpr (uEps_neg he).ne
  have hA1 : A ≤ 1 := by
    dsimp only [A]
    rw [abs_uEps]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by exact neg_nonpos.mpr (one_div_nonneg.mpr he.le))
  have hd : 0 ≤ d := sub_nonneg.mpr hp.2.2.2.2.1
  have hd2 : d ≤ 2*eps := hp.2.2.1
  have hd1 : d ≤ 1 := by linarith only [hd2,he16]
  have hpowA : A^3 ≤ A^((cEps c eps)^2+2) := by
    have hh : (cEps c eps)^2+2 ≤ (3 : ℝ) := by linarith only [hp.2.2.2.2.1,hc1]
    simpa only [Real.rpow_ofNat] using Real.rpow_le_rpow_of_exponent_ge hA hA1 hh
  have hV : K*A^((cEps c eps)^2+2) ≤ |v| := by
    have H := mul_le_mul_of_nonneg_right (HK c eps hc he.le he16).1
      (Real.rpow_nonneg hA.le ((cEps c eps)^2+2))
    have hh := hv
    change v ≤ vCurveEps c L eps (uEps eps) at hh
    rw [RrChainA.rrP_curveFormula hce] at hh
    rw [abs_of_neg hv0]
    linarith only [H,hh]
  have hV3 : K*A^3 ≤ |v| :=
    (mul_le_mul_of_nonneg_left hpowA hK.le).trans hV
  have hKpow : K^(-d) ≤ M := by
    by_cases hK1 : 1 ≤ K
    · exact (Real.rpow_le_one_of_one_le_of_nonpos hK1 (by linarith only [hd])).trans hM
    · have HH := Real.rpow_le_rpow_of_exponent_ge hK (not_le.mp hK1).le
        (show (-1 : ℝ) ≤ -d by linarith only [hd1])
      rw [Real.rpow_neg_one] at HH
      exact HH.trans (le_max_right _ _)
  have hApow : A^(-3*d) ≤ 64 := by
    have HA := Real.rpow_le_rpow_of_exponent_ge hA hA1
      (show -6*eps ≤ -3*d by linarith only [hd2])
    have heq : A^(-6*eps) = 64 := by
      dsimp only [A]
      rw [abs_uEps,← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hh : -(1/eps)*(-6*eps) = (6 : ℝ) := by field_simp
      rw [hh]
      norm_num
    exact HA.trans_eq heq
  have hshift : |v|^((cEps c eps)^2-c^2) ≤ W := by
    have H := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < K*A^3) hV3
      (show -d ≤ 0 by linarith only [hd])
    rw [Real.mul_rpow hK.le (by positivity),← Real.rpow_natCast_mul hA.le] at H
    have heq : (3 : ℝ)*(-d) = -3*d := by ring
    norm_num only [Nat.cast_ofNat] at H
    rw [heq] at H
    have Hprod := mul_le_mul hKpow hApow (Real.rpow_nonneg hA.le _) hM0.le
    have hex : (cEps c eps)^2-c^2 = -d := by dsimp [d]; ring
    rw [hex]
    exact H.trans (by simpa only [W,mul_comm] using Hprod)
  have hAcomp : A^(c^2+2) ≤ A^((cEps c eps)^2+2) :=
    Real.rpow_le_rpow_of_exponent_ge hA hA1 (by linarith only [hp.2.2.2.2.1])
  have hnorm : A^(c^2+2)/|v| ≤ K⁻¹ := by
    apply (div_le_iff₀ (abs_pos.mpr hv0.ne)).2
    have H := mul_le_mul_of_nonneg_left hV (inv_nonneg.mpr hK.le)
    rw [← mul_assoc,inv_mul_cancel₀ hK.ne',one_mul] at H
    exact hAcomp.trans H
  refine ⟨hv0,hshift,hnorm.trans ?_⟩
  have H := le_max_right 1 K⁻¹
  dsimp only [W]
  linarith only [H,hM0]

end CriticalCollapse.RrChainB

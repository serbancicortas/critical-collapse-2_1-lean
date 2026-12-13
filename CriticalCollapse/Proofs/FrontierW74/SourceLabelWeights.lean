module

public import CriticalCollapse.Proofs.FrontierW74.LabelWeights
public import CriticalCollapse.Proofs.RrChainC.CurveLapseRemainderWeights
public import CriticalCollapse.Proofs.RrChainC.FirstStripObjects
public import CriticalCollapse.Section3.AlphaC

@[expose] public section

namespace CriticalCollapse.FrontierW74

open Set NCData Elem Rrx294 RrChainC RrChainA

/-- Graph node RR-64-B2-SIDES (RR-64-B-C23 §§3.1 and 5.3). The exact
curve equation and the two chart labels supply all matching powers
with one coefficient before the cone, perturbation, and point. -/
theorem rr64b2Sides_sourceLabelWeights {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ K > 0,
      ∀ {c eps uIn : ℝ}, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      eps ∈ Ioo 0 (1/3184:ℝ) → uIn ∈ Ico (-U) 0 →
      ∀ p ∈ firstStrip c Λ uIn eps, ∀ Vhat < 0,
      let d := cEps c eps
      let m := firstStripIndex c eps
      let V := firstStripPowerV c eps p.2
      let s := inverseEpsilonCurve c Λ eps p.2
      |Vhat| ≤ 2*|V| →
      s < 0 ∧ p.1 ≤ s ∧ s ∈ Icc uIn (uEps eps) ∧ |p.1| ≤ 1 ∧
      V < 0 ∧ |V| ≤ 1 ∧ |Vhat| ≤ 1 ∧ |Vhat|^m ≤ K*|s| ∧
      |V|^m ≤ K*|s| ∧ |V|^(m-1) ≤ K*|s| ∧ |s|^(2-alphaC d) ≤ K*|V| ∧
      |s|^(d^2+1) ≤ K*|V| := by
  obtain ⟨D,hD,HD⟩ := rrF1T2_uniformCurveLapseCoefficient hn hΛ
  obtain ⟨_,_,Q,hQ,HQ⟩ := rrP_uniformCurveCoefficient hn hΛ
  let C := max 1 Q
  let B := 2*C+D
  let βn := (6*(n:ℝ)-1)/(4*(n:ℝ)^2)
  let U := min 1 (((2*C)⁻¹)^(βn⁻¹))
  let K := B+B^(n:ℝ)
  have hN : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hC : 1 ≤ C := le_max_left _ _
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  have hB : 1 ≤ B := by dsimp only [B]; linarith only [hC,hD]
  have hU : 0 < U := by
    dsimp only [U]
    exact lt_min one_pos (Real.rpow_pos_of_pos (inv_pos.mpr (mul_pos two_pos hC₀)) (βn⁻¹))
  have hK : 0 < K := add_pos_of_pos_of_nonneg (zero_lt_one.trans_le hB) (Real.rpow_nonneg (zero_le_one.trans hB) _)
  refine ⟨U,hU,K,hK,?_⟩
  intro c eps uIn hc he hu p hp Vhat hVhat d m V s hcomp₂
  obtain ⟨hm,hmN,_,_,_⟩ := rr64b2Sides_realIndexMargins hn hc he.1.le he.2.le
  have hm₁ : 1 ≤ m := by linarith only [hm]
  have hm₀ : 0 < m := zero_lt_one.trans_le hm₁
  have he₁₆ : eps ≤ 1/16 := he.2.le.trans (by norm_num)
  obtain ⟨hcL,hcH⟩ := rrP_sourceParameterBounds hn hc
  have hShift := rrP_parameterShifts hcL hcH he.1.le he₁₆
  have hd : d ≠ 0 := sq_pos_iff.mp (by linarith only [hShift.2.2.2.1])
  have ha₁ : d^2 < 1 := hShift.2.2.2.2.1.trans_lt hcH
  have hIndex : 2*m*(1-d^2) = 1 := by
    dsimp only [m,firstStripIndex,d]
    field_simp [show 1-(cEps c eps)^2 ≠ 0 from (sub_pos.mpr ha₁).ne']
  have hSquare : d^2 = 1-1/(2*m) := by
    dsimp only [m,firstStripIndex,d]
    field_simp [show 1-(cEps c eps)^2 ≠ 0 from (sub_pos.mpr ha₁).ne']
    ring
  let β := (6*m-1)/(4*m^2)
  have hβ : 0 < β := div_pos (by linarith only [hm]) (by positivity)
  have hBeta : 2-alphaC d = β := by
    unfold alphaC
    rw [hSquare]
    dsimp only [β]
    field_simp [hm₀.ne']
    ring
  have hWindow : (6*(n:ℝ)-1)/(4*(n:ℝ)^2) ≤ β := by
    have hα : d^2*(d^2+1) ≤ c^2*(c^2+1) := by
      have h := hShift.2.2.2.2.1
      exact mul_le_mul h (by linarith only [h]) (by positivity) (sq_nonneg c)
    have hBetaN : (6*(n:ℝ)-1)/(4*(n:ℝ)^2) = 2-c^2*(c^2+1) := by
      rw [hc]
      field_simp [show (n:ℝ) ≠ 0 by positivity]
      ring
    rw [hBetaN,← hBeta]
    exact sub_le_sub_left hα 2
  have hv := hp.2.trans_lt (vCurveEps_neg c Λ eps _ hΛ hd (uEps_neg he.1))
  have hV : V < 0 := neg_lt_zero.mpr (Real.rpow_pos_of_pos (abs_pos.mpr hv.ne) _)
  obtain ⟨hs,hsEq⟩ := rr64bW_inverseCurve (c := c) (eps := eps) hΛ hd hv
  have hsV : vCurveEps c Λ eps s = p.2 := hsEq
  have hNeg : p.1 < 0 := hp.1.2.1.trans_lt (uEps_neg he.1)
  have hMono := rr64bW_curveStrictMono (c := c) (eps := eps) hΛ hd
  have hps : p.1 ≤ s := (hMono.le_iff_le hNeg.le hs.le).1 (hsV.symm ▸ hp.1.2.2.1)
  have hsEnd : s ≤ uEps eps := (hMono.le_iff_le hs.le (uEps_neg he.1).le).1 (hsV.trans_le hp.2)
  have hpU : |p.1| ≤ U := by
    rw [abs_of_neg hNeg]
    exact neg_le.mp (hu.1.trans hp.1.1)
  have hsU : |s| ≤ U := by
    rw [abs_of_neg hs]
    exact (neg_le_neg hps).trans (abs_of_neg hNeg ▸ hpU)
  have hT₁ : |s| ≤ 1 := hsU.trans (min_le_left _ _)
  have hT := abs_pos.mpr hs.ne
  let k := (curveCoeffEps c Λ eps)^(1/(2*m))
  obtain ⟨hk,hki,hLaw⟩ := HD c eps m hc he.1.le he₁₆ hm₁ hIndex
  have hkC : k ≤ C := by
    have hq := (HQ c eps hc he.1.le he₁₆).2
    have hExp : 1/(2*m) ≤ 1 := (div_le_one (by positivity)).2 (by linarith only [hm₁])
    calc
      k ≤ C^(1/(2*m)) := Real.rpow_le_rpow (rrP_curveCoefficient_pos hΛ).le
        (hq.trans (le_max_right _ _)) (by positivity)
      _ ≤ C^1 := Real.rpow_le_rpow_of_exponent_le hC hExp
      _ = C := Real.rpow_one _
  have hW : |V| = k*|s|^β := by
    change |- |p.2|^(1/(2*m))| = _
    rw [abs_neg,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),← hsV]
    have H : |vCurveEps c Λ eps s|^(1/(2*m)) = k*|s|^(2-alphaC d) := hLaw s
    exact H.trans (by rw [hBeta])
  have hβn : 0 < βn := div_pos (by linarith only [hN]) (by positivity)
  have hcut : |s| ≤ ((2*C)⁻¹)^(βn⁻¹) := hsU.trans (min_le_right _ _)
  have hsmall : |s|^β ≤ (2*C)⁻¹ := by
    calc
      _ ≤ |s|^βn := Real.rpow_le_rpow_of_exponent_ge hT hT₁ hWindow
      _ ≤ (((2*C)⁻¹)^(βn⁻¹))^βn := Real.rpow_le_rpow hT.le hcut hβn.le
      _ = _ := by rw [← Real.rpow_mul (by positivity : 0 ≤ (2*C)⁻¹),inv_mul_cancel₀ hβn.ne',Real.rpow_one]
  have hBoth : 2*|V| ≤ 1 := by
    rw [hW]
    calc
      _ ≤ 2*(C*(2*C)⁻¹) := by gcongr
      _ = 1 := by field_simp
  have hV₁ : |Vhat| ≤ 1 := hcomp₂.trans hBoth
  have hW₁ : |V| ≤ 1 := (le_mul_of_one_le_left (abs_nonneg V) (by norm_num : (1:ℝ) ≤ 2)).trans hBoth
  have hUpper : 2*|V| ≤ B*|s|^β := by
    rw [hW, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by dsimp only [B]; linarith only [hkC,hD]) (by positivity)
  have hLower : |s|^β ≤ B*|V| := by
    have hi : k⁻¹ ≤ D := hki.trans' (le_add_of_nonneg_right (Real.rpow_nonneg hk.le _))
    calc
      _ = k⁻¹*|V| := by rw [hW,← mul_assoc,inv_mul_cancel₀ hk.ne',one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hi.trans (by dsimp only [B]; linarith only [hC])) (by positivity)
  have hWh := abs_pos.mpr hVhat.ne
  have hWpos := abs_pos.mpr hV.ne
  have hMix := rr64b2Sides_signedTraceWeights hm hmN hB hT hT₁ hWpos hW₁
    ((le_mul_of_one_le_left (abs_nonneg V) (by norm_num : (1:ℝ) ≤ 2)).trans hUpper) hLower
  have hMatchHat := rr64b2Sides_matchingPowerForLapse hm hmN hB hT hT₁ hWh (hcomp₂.trans hUpper)
  have hMixHat : |Vhat|^m ≤ K*|s| := by
    apply (Real.rpow_le_rpow_of_exponent_ge hWh hV₁ (by linarith : m-1 ≤ m)).trans
    exact hMatchHat.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (zero_le_one.trans hB)) hT.le)
  have hβa : β ≤ d^2+1 := by
    rw [← hBeta,alphaC]
    have ha := hShift.2.2.2.1
    nlinarith only [ha,sq_nonneg (d^2)]
  exact ⟨hs,hps,⟨hp.1.1.trans hps,hsEnd⟩,hpU.trans (min_le_left _ _),hV,hW₁,hV₁,
    hMixHat,hMix.1,hMix.2.1,by rw [hBeta]; exact hMix.2.2,
    (Real.rpow_le_rpow_of_exponent_ge hT hT₁ hβa).trans hMix.2.2⟩

end CriticalCollapse.FrontierW74

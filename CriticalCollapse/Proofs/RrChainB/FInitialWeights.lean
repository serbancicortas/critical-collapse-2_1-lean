module

public import CriticalCollapse.Proofs.RrChainA.TableActual
public import CriticalCollapse.Proofs.RrChainA.CurveInclusions

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set NCData Elem Rrx294

/-- RR-63-F, I-m: the closed initial-cone segment has a common
negative v cutoff as epsilon varies. The coefficient and uIn are
fixed before epsilon, so this bound can be used in the equal-radius
estimate. -/
theorem rr63F_initialConeWeights {n : ℕ} {L : ℝ} (hn : 4 ≤ n) (hL : L < 0) :
    ∃ K > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
    ∀ a ∈ Ico (-1:ℝ) 0, ∀ eps ∈ Ioc (0:ℝ) (1/16),
    ∀ v ∈ Icc a (vCurveEps c L eps a),
      let W := K*|a|^3
      0 < W ∧ W ≤ |v| ∧ |v| ≤ |a| ∧ 1 ≤ |a/v| ∧ |a/v| ≤ |a|/W := by
  obtain ⟨K,hK,_,_,HK⟩ := rrP_uniformCurveCoefficient hn hL
  refine ⟨K,hK,?_⟩
  intro c hc a ha eps he v hv W
  obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hparams := rrP_parameterShifts hc0 hc1 he.1.le he.2
  have hce : cEps c eps ≠ 0 := sq_pos_iff.mp (by linarith only [hparams.2.2.2.1])
  have hv0 := hv.2.trans_lt (vCurveEps_neg c L eps _ hL hce ha.2)
  have hUp := abs_pos.mpr ha.2.ne
  have hVp := abs_pos.mpr hv0.ne
  have hUp1 : |a| ≤ 1 := by rw [abs_of_neg ha.2]; linarith only [ha.1]
  have hVU : |v| ≤ |a| := by rw [abs_of_neg hv0,abs_of_neg ha.2]; exact neg_le_neg hv.1
  have hKp := (HK c eps hc he.1.le he.2).1
  have hcE : (cEps c eps)^2 ≤ 1 := hparams.2.2.2.2.1.trans hc1.le
  have hVpW : W ≤ |v| := by
    calc
      W = K*|a|^(3:ℝ) := by dsimp [W]; rw [show (3:ℝ) = (3:ℕ) by norm_num,Real.rpow_natCast]
      _ ≤ curveCoeffEps c L eps*|a|^((cEps c eps)^2+2) :=
        mul_le_mul hKp (Real.rpow_le_rpow_of_exponent_ge hUp hUp1 (by linarith only [hcE]))
          (Real.rpow_nonneg hUp.le _) (hK.le.trans hKp)
      _ ≤ |v| := by
        have hTop := hv.2
        rw [RrChainA.rrP_curveFormula hce] at hTop
        rw [abs_of_neg hv0]
        linarith only [hTop]
  have hW : 0 < W := by dsimp [W]; positivity
  rw [abs_div]
  exact ⟨hW,hVpW,hVU,(one_le_div hVp).2 hVU,
    div_le_div_of_nonneg_left (abs_nonneg _) hW hVpW⟩

/-- RR-63-F, I-m: the enlarged background cone leaves at least
half the absolute epsilon curve coordinate as a vertical margin. -/
theorem rr63F_initialCurveMargin {c L eps a : ℝ} (hL : L < 0)
    (hc0 : 7/8 ≤ c^2) (hc1 : c^2 < 1) (ha : a ∈ Ico (-1:ℝ) 0)
    (he : eps ∈ Ioc (0:ℝ) (1/16))
    (heP : eps ≤ 1/(16*(1+|Real.log |L| / Real.log 4|))) :
    let bB := -(curveCoeffEps c L 0/4*|a|^(c^2+2))
    let bE := vCurveEps c L eps a
    |bE|/2 ≤ bB-bE := by
  intro bB bE
  have hUp := abs_pos.mpr ha.2.ne
  have hUp1 : |a| ≤ 1 := by rw [abs_of_neg ha.2]; linarith only [ha.1]
  have hs := rrP_parameterShifts hc0 hc1 he.1.le he.2
  have hce : cEps c eps ≠ 0 := sq_pos_iff.mp (by linarith only [hs.2.2.2.1])
  have hbE : bE < 0 := vCurveEps_neg c L eps a hL hce ha.2
  have hK := RrChainA.rrP_curveCoefficient_pos (c := c) (eps := 0) hL
  have hK' := RrChainA.rrP_curveCoefficient_pos (c := c) (eps := eps) hL
  have hRatio := (RrChainA.rrP_curveCoefficientRatio hL hc0 hc1 he.1.le he.2 heP).1
  have hHalf : (1/2:ℝ) ≤ (2:ℝ)^(-(1/2):ℝ) := by
    have H := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (show (-1:ℝ) ≤ -(1/2) by norm_num)
    simpa only [Real.rpow_neg_one,one_div] using H
  have hKab : curveCoeffEps c L 0/2 ≤ curveCoeffEps c L eps := by
    have H := (le_div_iff₀ hK).1 (hHalf.trans hRatio)
    linarith only [H]
  have hPow : |a|^(c^2+2) ≤ |a|^((cEps c eps)^2+2) :=
    Real.rpow_le_rpow_of_exponent_ge hUp hUp1 (by linarith only [hs.2.2.2.2.1])
  have hProd := mul_le_mul hKab hPow (Real.rpow_nonneg hUp.le _) hK'.le
  rw [abs_of_neg hbE]
  dsimp only [bB,bE]
  rw [RrChainA.rrP_curveFormula hce]
  linarith only [hProd]

end CriticalCollapse.RrChainB

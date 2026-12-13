module

public import CriticalCollapse.Proofs.RrChainC.CurveGarfinkleLapseWeights

@[expose] public section

namespace CriticalCollapse.RrChainC
open Set RrChainB

/-- Graph node RR-F1-T2 (RR-F1-DOWNSTREAM §3.4, T2).
On a smooth-side outgoing fibre ending at the matching point, the
anomaly-subtracted log lapse has the first two source weights and the
exact Garfinkle leading term at order three. The error estimates may
be obtained from either side's signed physical derivatives. -/
theorem rrF1T2_matchingCurveLapseLeading {L E : ℝ → ℝ} {u a b c m N C : ℝ}
    (hua : u ≤ a) (hab : a < b) (hb : b < 0)
    (hm : 1 ≤ m) (hmN : m ≤ N) (hc : 2*m*c^2 = 2*m-1) (hu1 : |u| ≤ 1)
    (hb1 : |b| ≤ 1) (hC : 0 ≤ C) :
    let V := -|b|^(1/(2*m))
    let W := |V|
    let X := |u|
    let J := Icc (-|a|^(1/(2*m))) V
    let G := fun t => Real.log (2*m*|t|^(2*m-1)*garfinkleOmega2 c (u,-|t|^(2*m)))
    ContDiffOn ℝ 3 E J →
    EqOn L (fun t => G t+E t) J →
    |derivWithin E J V| ≤ C*W^m →
    |iteratedDerivWithin 2 E J V| ≤ C*W^(m-1) →
    |iteratedDerivWithin 3 E J V| ≤ C*W^(m-2) →
    ContDiffOn ℝ 3 L J ∧
    |derivWithin L J V| ≤ (4*N+C)*X^(-1/2:ℝ)*W^(m-1) ∧
    |iteratedDerivWithin 2 L J V| ≤ (4*(2*N)^2+C)*X^(-1/2:ℝ)*W^(m-2) ∧
    |iteratedDerivWithin 3 L J V -
      4*c^2*iteratedDerivWithin 3 (fun t => Real.log (1+|t|^m*X^(-1/2:ℝ))) J V| ≤
      C*W^(m-2) := by
  intro V W X J G hE hEq h₁ h₂ h₃
  have hm0 : 0 < m := lt_of_lt_of_le zero_lt_one hm
  have hu : u < 0 := hua.trans_lt (hab.trans hb)
  have ha : a < 0 := hab.trans hb
  let A := -|a|^(1/(2*m))
  have hAV : A < V := by
    apply neg_lt_neg
    rw [abs_of_neg ha,abs_of_neg hb]
    exact Real.rpow_lt_rpow (neg_nonneg.mpr hb.le) (neg_lt_neg hab) (by positivity)
  have hV0 : V < 0 := neg_lt_zero.mpr (Real.rpow_pos_of_pos (abs_pos.mpr hb.ne) _)
  have hV : V ∈ J := ⟨hAV.le,le_rfl⟩
  have hUD : UniqueDiffOn ℝ J := uniqueDiffOn_Icc hAV
  have hNeg (t : ℝ) (ht : t ∈ J) : t < 0 ∧ u ≤ -|t|^(2*m) := by
    have ht0 : t < 0 := ht.2.trans_lt hV0
    have hInv := (RrChainB.rrF1ChDef_powerInverseGeometry hm0).2.monotoneOn
      (hAV.trans hV0) ht0 ht.1
    rw [RrChainB.rrF1ChDef_powerInverse_left hm0 ha] at hInv
    exact ⟨ht0,hua.trans (by simpa only [outgoingPowerInverse,abs_of_neg ht0] using hInv)⟩
  let g := fun t => Real.log (1+|t|^m*X^(-1/2:ℝ))
  have hAbs : ContDiffOn ℝ 3 (fun t : ℝ => |t| ^ m) J := by
    apply ((contDiffOn_id.neg : ContDiffOn ℝ 3 (fun t : ℝ => -t) J).rpow_const_of_ne (p := m)
      (fun t ht => neg_ne_zero.mpr (hNeg t ht).1.ne)).congr
    intro t ht
    simp only [id_eq,abs_of_neg (hNeg t ht).1]
  have hg : ContDiffOn ℝ 3 g J :=
    (contDiffOn_const.add (hAbs.mul contDiffOn_const)).log (fun t _ => by
      change 1+|t|^m*X^(-1/2:ℝ) ≠ 0
      positivity)
  have hG : ContDiffOn ℝ 3 G J := by
    apply (contDiffOn_const.add (contDiffOn_const.mul hg)).congr
    intro t ht
    exact rrF1T2_garfinkleChartLogLapse hu hm0 (hNeg t ht).1 hc (hNeg t ht).2
  have hJet (j : ℕ) (hj : j ≤ 3) :
      iteratedDerivWithin j L J V = iteratedDerivWithin j G J V +
        iteratedDerivWithin j E J V := by
    rw [iteratedDerivWithin_congr hEq hV,
      iteratedDerivWithin_fun_add hV hUD
        ((hG.of_le (by exact_mod_cast hj)) V hV) ((hE.of_le (by exact_mod_cast hj)) V hV)]
  have hJ₁ := hJet 1 (by norm_num)
  simp only [iteratedDerivWithin_one] at hJ₁
  have hW : 0 < W := abs_pos.mpr hV0.ne
  have hW1 : W ≤ 1 := by
    rw [show W = |b|^(1/(2*m)) by
      dsimp only [W,V]
      rw [abs_neg,abs_of_nonneg (by positivity)]]
    exact Real.rpow_le_one (abs_nonneg _) hb1 (by positivity)
  have hX : 1 ≤ X^(-1/2:ℝ) := by
    rw [← Real.rpow_zero X]
    exact Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr hu.ne) hu1 (by norm_num)
  have strengthen (j : ℝ) : C*W^(j+1) ≤ C*X^(-1/2:ℝ)*W^j := by
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hC
    exact (Real.rpow_le_rpow_of_exponent_ge hW hW1 (by linarith)).trans
      (le_mul_of_one_le_left (by positivity) hX)
  have hE₁ := h₁.trans (by simpa only [show m-1+1 = m by ring] using strengthen (m-1))
  have hE₂ := h₂.trans (by simpa only [show m-2+1 = m-1 by ring] using strengthen (m-2))
  obtain ⟨hG₁,hG₂⟩ := rrF1T2_curveGarfinkleLapseWeights hua hab hb hm hmN hc
  refine ⟨(hG.add hE).congr hEq, ?_, ?_, ?_⟩
  · rw [hJ₁]
    exact (abs_add_le _ _).trans ((add_le_add hG₁ hE₁).trans_eq (by ring))
  · rw [hJet 2 (by norm_num)]
    exact (abs_add_le _ _).trans ((add_le_add hG₂ hE₂).trans_eq (by ring))
  · rw [hJet 3 (by norm_num),
      rrF1T2_garfinkleChartLapseJets hu hm0 hc hNeg (by decide : 0 < 3) hV,
      add_sub_cancel_left]
    exact h₃

end CriticalCollapse.RrChainC

module

public import CriticalCollapse.Proofs.CondRIIE1_E.ChartGeometry
public import CriticalCollapse.Proofs.EpsChainB.FirstStripBondiSharpCurveWeight
public import CriticalCollapse.Proofs.FrontierW74.SourceLabelWeights
public import CriticalCollapse.Proofs.RrChainB.Chart

@[expose] public section

namespace CriticalCollapse.Cond

open Set Elem EpsChainB NCData RrChainA RrChainB RrChainC Rrx294 FrontierW74
  MeasureTheory

set_option autoImplicit false

/-- The absolute corrected outgoing label and inverse matching time satisfy
the weights required by the scalar radial quotient estimates. -/
theorem riiE1E_bondiChartWeights {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ C ≥ 1, ∀ eps ∈ Ioo (0:ℝ) (1/3184), ∀ uIn ∈ Ico (-U) 0,
      let c := b0c n
      let a := (cEps c eps)^2
      let b := 1-a
      let m := 1/(2*b)
      let β := 2-alphaC (cEps c eps)
      let K := (curveCoeffEps c Λ eps)^b
      let Vend := firstStripPowerV c eps (epsilonSeam c Λ eps)
      ∀ {z : ℝ} {H : ℝ → ℝ}, ContinuousOn H (Icc z Vend) →
      (∀ V ∈ Icc z Vend, |H V| ≤ Real.log 2) →
      ∀ p ∈ firstStrip c Λ uIn eps,
        let V := negativePowerChart b p.2
        let W := |renormalizedV H Vend V|
        let T := |(-(|V|/K)^(1/β))|
        V ∈ Icc z Vend →
        0 < |p.1| ∧ |p.1| ≤ 1 ∧ 0 < W ∧ W ≤ 1 ∧ 0 < T ∧
        0 ≤ a ∧ a < 1 ∧ (7/2:ℝ) ≤ m ∧ W^(m-2)*T^(-(1/2):ℝ) ≤ C*W^(1/2:ℝ) := by
  obtain ⟨U,hU,_,_,hLabels⟩ := rr64b2Sides_sourceLabelWeights hn hΛ
  obtain ⟨C,hC,hSharp⟩ := firstStrip_bondiSharpCurveWeight hn hΛ
  refine ⟨min U 1,lt_min hU one_pos,C,hC,?_⟩
  intro eps hε uIn hu c a b m β K Vend z H hH hSmall p hp V W T hV
  have hu₁ : uIn ∈ Ico (-1) 0 := ⟨(neg_le_neg (min_le_right _ _)).trans hu.1,hu.2⟩
  have huU : uIn ∈ Ico (-U) 0 := ⟨(neg_le_neg (min_le_left _ _)).trans hu.1,hu.2⟩
  obtain ⟨ha,ha₁,hm,_,hSharp⟩ := hSharp eps ⟨hε.1,hε.2.le⟩ uIn hu₁
  obtain ⟨hc₀,hc₁⟩ := rrP_sourceParameterBounds hn (b0c_sq_eq n hn)
  have hd : cEps c eps ≠ 0 := sq_pos_iff.mp ((by norm_num : (0:ℝ) < 3/4).trans
    (rrP_parameterShifts hc₀ hc₁ hε.1.le (hε.2.le.trans (by norm_num))).2.2.2.1)
  have ht := uEps_neg hε.1
  have hEnd := vCurveEps_neg c Λ eps (uEps eps) hΛ hd ht
  have hpV := hp.2.trans_lt hEnd
  have hLabel : firstStripPowerV c eps p.2 = V := riiE1E_powerLabel ha₁ hpV
  have hVend : Vend < 0 := by
    change firstStripPowerV c eps (epsilonSeam c Λ eps) < 0
    rw [riiE1E_powerLabel ha₁ (show epsilonSeam c Λ eps < 0 from hEnd)]
    exact neg_lt_zero.mpr (Real.rpow_pos_of_pos (neg_pos.mpr hEnd) _)
  have hχ : renormalizedV H Vend V < 0 := by
    have hIntegral :=
      intervalIntegral.integral_nonneg (μ := volume) hV.2 (fun x _ => (Real.exp_pos (H x)).le)
    unfold renormalizedV
    rw [intervalIntegral.integral_symm]
    linarith only [hIntegral,hVend]
  have hw₀ : 0 < W := abs_pos.mpr hχ.ne
  have hWV : W ≤ 2*|firstStripPowerV c eps p.2| := by
    rw [hLabel]
    exact (rrF1ChDef_comparability hVend.le hV hH hSmall).2
  have hLabels := hLabels (b0c_sq_eq n hn) hε huU p hp (renormalizedV H Vend V) hχ hWV
  have hw₁ : W ≤ 1 := hLabels.2.2.2.2.2.2.1
  let s := inverseEpsilonCurve c Λ eps p.2
  obtain ⟨hs,hCurve⟩ := rr64bW_inverseCurve hΛ hd hpV
  have hβ : 0 < β := by
    change 0 < 2-a*(a+1)
    nlinarith only [mul_pos (sub_pos.mpr ha₁) (show 0 < a+2 by linarith only [ha])]
  have hK : 0 < K := Real.rpow_pos_of_pos (rrP_curveCoefficient_pos hΛ) _
  have hPow : |V| = K*|s|^β := by
    have hF := rrP_curveFormula (Λ := Λ) hd s
    rw [hCurve] at hF
    dsimp only [V,negativePowerChart]
    rw [abs_neg,abs_of_nonneg (Real.rpow_nonneg (neg_nonneg.mpr hpV.le) _),
      hF,neg_neg,Real.mul_rpow (rrP_curveCoefficient_pos hΛ).le (by positivity),
      ← Real.rpow_mul (abs_nonneg _)]
    have heq : ((cEps c eps)^2+2)*b = β := by
      change (a+2)*(1-a) = 2-a*(a+1)
      ring
    rw [heq]
  have hT : T = |s| := by
    dsimp only [T]
    rw [hPow,mul_comm K, mul_div_cancel_right₀ _ hK.ne',one_div,
      Real.rpow_rpow_inv (abs_nonneg _) hβ.ne',abs_neg,abs_abs]
  rw [hT]
  have hSharp := hSharp p hp W ⟨hw₀,hw₁⟩ hWV
  exact ⟨abs_pos.mpr (hp.1.2.1.trans_lt ht).ne,hLabels.2.2.2.1,hw₀,hw₁,
    hSharp.1,ha,ha₁,hm,hSharp.2⟩

end CriticalCollapse.Cond

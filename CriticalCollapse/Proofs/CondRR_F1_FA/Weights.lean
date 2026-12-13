module

public import CriticalCollapse.Proofs.RrChainB.Chart
public import CriticalCollapse.Proofs.RrChainC.FirstStripObjects
public import CriticalCollapse.Proofs.RrChainA.CurveComparison
public import CriticalCollapse.Proofs.Rrx294.ParameterCurve
public import CriticalCollapse.Proofs.EpsChainB.FirstStripCoveredScalar
public import CriticalCollapse.Proofs.EpsChainB.RealFirstStripSource
public import CriticalCollapse.Proofs.EpsChainB.RealFirstStripGeometry
public import CriticalCollapse.Proofs.EpsChainB.SourcePowerJacobian

@[expose] public section

namespace CriticalCollapse.Cond

open Set Elem NCData EpsChainB RrChainB RrChainC Rrx294

set_option autoImplicit false

/-- The inverse matching radius in the F-A weights is exactly the
terminal incoming radius on the upper null edge. -/
theorem rrF1FA_terminal_matching_radius {c Λ eps : ℝ} (hΛ : Λ < 0)
    (he : 0 < eps) (ha : 3/4 ≤ (cEps c eps)^2) (ha₁ : (cEps c eps)^2 < 1) :
    let t := uEps eps
    let d := cEps c eps
    let b := 1-d^2
    let V := firstStripPowerV c eps (epsilonSeam c Λ eps)
    (|V|/(curveCoeffEps c Λ eps)^b)^(1/(2-alphaEps c eps)) = |t| := by
  intro t d b V
  have ht := uEps_neg he
  have hd : d ≠ 0 := sq_pos_iff.mp ((by norm_num : (0 : ℝ) < 3/4).trans_le ha)
  have hv := vCurveEps_neg c Λ eps t hΛ hd ht
  have hP : V = negativePowerChart b (vCurveEps c Λ eps t) := by
    change -|vCurveEps c Λ eps t|^(1/(2*firstStripIndex c eps)) = _
    have hExp : 1/(2*firstStripIndex c eps) = b := firstStripPower_exponent ha₁
    rw [hExp,abs_of_neg hv]
    rfl
  rw [hP,firstStripPower_matchingCurve hΛ hd,abs_neg]
  let K := (curveCoeffEps c Λ eps)^b
  have hK : 0 < K := Real.rpow_pos_of_pos (RrChainA.rrP_curveCoefficient_pos hΛ) _
  have hP' : 0 < 2-alphaEps c eps :=
    (Riid288.curveC_exponents ha ha₁).2.1

  change (abs (K*|t|^(2-alphaEps c eps))/K)^(1/(2-alphaEps c eps)) = |t|
  rw [abs_of_nonneg (by positivity : 0 ≤ K*|t|^(2-alphaEps c eps)),
    mul_div_cancel_left₀ _ hK.ne', one_div, Real.rpow_rpow_inv (abs_nonneg _) hP'.ne']

/-- A fixed factor relates the positive-order weights in the integral
chart and the power chart, including at either closed endpoint. -/
theorem rrF1FA_chart_weight {z V y N : ℝ} {H : ℝ → ℝ}
    (hV : V ≤ 0) (hy : y ∈ Icc z V)
    (hH : ContinuousOn H (Icc z V))
    (hSmall : ∀ W ∈ Icc z V, |H W| ≤ Real.log 2)
    {p : ℝ} (hp : 0 ≤ p) (hpN : p ≤ N) :
    |renormalizedV H V y|^p ≤ (2 : ℝ)^N*|y|^p := by
  have hCmp := (rrF1ChDef_comparability hV hy hH hSmall).2
  calc
    _ ≤ (2*|y|)^p := Real.rpow_le_rpow (abs_nonneg _) hCmp hp
    _ = (2 : ℝ)^p*|y|^p := Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (abs_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hpN) (Real.rpow_nonneg (abs_nonneg _) _)

end CriticalCollapse.Cond

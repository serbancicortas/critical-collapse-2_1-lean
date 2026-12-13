module

public import CriticalCollapse.Proofs.RrChainB.CurveCutoff

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set NCData RrChainA

/-- Graph node RR-64-A (A6), RR-64A-CLOSE §2.1. On the closed
matching curve the slope times the scalar flux has the exact leading
coefficient. The source theta error transfers without changing powers. -/
theorem rr64A_curveThetaSlope {c L eps u C Q : ℝ} {I : Set ℝ}
    (hL : L < 0) (hce : cEps c eps ≠ 0) (hu : u < 0)
    (huI : UniqueDiffWithinAt ℝ I u) :
    let v := vCurveEps c L eps
    let Y := |v u|
    let U := |u|
    let x := (cEps c eps)^2
    let α := alphaEps c eps
    |Q-x/Y| ≤ C*U^(2-α)/Y →
    derivWithin v I u = (x+2)*Y/U ∧
      |-(derivWithin v I u)*Q+(x+α)/U| ≤ (x+2)*C*U^(1-α) := by
  intro v Y U x α hQ
  let K := curveCoeffEps c L eps
  have hK : 0 < K := rrP_curveCoefficient_pos hL
  have hU : 0 < U := abs_pos.mpr hu.ne
  have hv : v u < 0 := vCurveEps_neg c L eps u hL hce hu
  have hY : 0 < Y := abs_pos.mpr hv.ne
  have hYeq : Y = K*U^(x+2) := by
    change |vCurveEps c L eps u| = _
    rw [abs_of_neg hv,show v u = vCurveEps c L eps u from rfl,rrP_curveFormula hce,neg_neg]
  have hUpow : U^(x+2)/U = U^(x+1) := by
    rw [show x+2 = x+1+1 by ring,Real.rpow_add hU,Real.rpow_one,mul_div_cancel_right₀ _ hU.ne']
  have hbase : HasDerivAt (fun t : ℝ => -t) (-1) u := (hasDerivAt_id u).neg
  have hd := (hbase.rpow_const (p := x+2) (Or.inl (neg_pos.mpr hu).ne')).const_mul (-K)
  have hEv : v =ᶠ[nhds u] fun t => -K*(-t)^(x+2) := by
    filter_upwards [Iio_mem_nhds hu] with t ht
    change vCurveEps c L eps t = _
    rw [rrP_curveFormula hce,abs_of_neg ht,neg_mul]
  have hDeriv : HasDerivAt v ((x+2)*Y/U) u := by
    have H := hd.congr_of_eventuallyEq hEv
    convert H using 1
    rw [hYeq,mul_div_assoc,mul_div_assoc,hUpow,show x+2-1 = x+1 by ring,
      show -u = U from (abs_of_neg hu).symm]
    ring
  have hSlope := hDeriv.hasDerivWithinAt.derivWithin huI
  refine ⟨hSlope,?_⟩
  have hx : 0 ≤ x := sq_nonneg _
  have hAlpha : x+α = (x+2)*x := by
    change x+x*(x+1) = _
    ring
  have hF : -(derivWithin v I u)*Q+(x+α)/U = -((x+2)*Y/U)*(Q-x/Y) := by
    rw [hSlope,hAlpha]
    field_simp
    <;> ring
  have hPow : U^(2-α)/U = U^(1-α) := by
    rw [show 2-α = 1-α+1 by ring,Real.rpow_add hU,Real.rpow_one,mul_div_cancel_right₀ _ hU.ne']
  rw [hF,abs_mul,abs_neg,abs_of_pos (by positivity : 0 < (x+2)*Y/U)]
  calc
    _ ≤ ((x+2)*Y/U)*(C*U^(2-α)/Y) := mul_le_mul_of_nonneg_left hQ (by positivity)
    _ = ((x+2)*C)*(U^(2-α)/U) := by field_simp
    _ = _ := by rw [hPow]

end CriticalCollapse.RrChainB

module

public import CriticalCollapse.Proofs.RrChainB.CurveData

@[expose] public section
namespace CriticalCollapse.RrChainB

/-- RR-64-A (B3). The outgoing power chart converts the physical
matching-curve residual to the exact real-index pointwise flux weight. -/
theorem rr64A_curveScalarChartWeight {m x U W K B f : ℝ}
    (hm : 15/4 ≤ m) (hx : x < 1) (hmx : m = 1/(2*(1-x)))
    (hU : 0 < U) (hW : 0 < W) (hK : 0 < K) :
    let α := x*(x+1)
    let δ := 2-α
    let e := m*(4*m-1)/(6*m-1)
    W = K*U^δ →
    |f| ≤ B*U^(3/2-α)*(W^(2*m))^(-1/2:ℝ) →
    |(2*m*W^(2*m-1))*f| ≤ (2*m*B*K^(-(3/2-α)/δ))*W^e := by
  intro α δ e hcurve hf
  have hm0 : 0 < m := by linarith only [hm]
  have hDen : 2*(1-x) ≠ 0 := by linarith only [hx]
  have hRel : m*(2*(1-x)) = 1 := (eq_div_iff hDen).mp hmx
  have hx' : x = 1-1/(2*m) := by
    apply (eq_sub_iff_add_eq).2
    field_simp [hm0.ne']
    nlinarith only [hRel]
  have hδ : δ = (6*m-1)/(4*m^2) := by
    dsimp only [δ,α]
    rw [hx']
    field_simp [hm0.ne'] <;> ring
  have hDenPos : 0 < 6*m-1 := by linarith only [hm]
  have hδpos : 0 < δ := by rw [hδ]; exact div_pos hDenPos (by positivity)
  have heDen := hDenPos.ne'
  have heq : m-1+(3/2-α)/δ = e := by
    have hnum : 3/2-α = δ-1/2 := by dsimp only [δ]; ring
    rw [hnum,sub_div,div_self hδpos.ne',hδ,div_div_eq_mul_div]
    dsimp only [e]
    apply (eq_div_iff heDen).2
    have hFrac : ((1/2:ℝ)*(4*m^2)/(6*m-1))*(6*m-1) = (1/2:ℝ)*(4*m^2) :=
      div_mul_cancel₀ _ heDen
    rw [show m-1+(1-1/2*(4*m^2)/(6*m-1)) = m-1/2*(4*m^2)/(6*m-1) by ring,
      sub_mul,hFrac]
    ring
  let z := (3/2-α)/δ
  have hUeq : U^(3/2-α) = K^(-z)*W^z := by
    rw [hcurve,Real.mul_rpow hK.le (by positivity : 0 ≤ U^δ),← Real.rpow_mul hU.le,
      Real.rpow_neg hK.le,← mul_assoc,inv_mul_cancel₀ (Real.rpow_pos_of_pos hK z).ne',one_mul]
    congr 1
    dsimp only [z]
    field_simp [hδpos.ne']
  rw [abs_mul,abs_of_pos (by positivity : 0 < 2*m*W^(2*m-1))]
  refine (mul_le_mul_of_nonneg_left hf (by positivity)).trans_eq ?_
  rw [show -(3/2-α)/δ = -z by dsimp only [z]; ring]
  rw [hUeq,← Real.rpow_mul hW.le,show 2*m*(-1/2:ℝ) = -m by ring]
  calc
    _ = (2*m*B*K^(-z))*(W^(2*m-1)*W^(-m)*W^z) := by ring
    _ = _ := by rw [← Real.rpow_add hW,← Real.rpow_add hW,
      show 2*m-1+-m+z = e by change m-1+z = e at heq; linarith only [heq]]

end CriticalCollapse.RrChainB

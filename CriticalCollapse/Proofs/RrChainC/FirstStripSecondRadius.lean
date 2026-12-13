module

public import CriticalCollapse.Proofs.RiiOwnerB.RadiusSecond

@[expose] public section

namespace CriticalCollapse.RrChainC
open Set DoubleNull

private theorem halfPower_le_one {x : ℝ} (hx : 0 < x) (hx₁ : x ≤ 1) :
    x*x^(-(1/2):ℝ) ≤ 1 := by
  conv_lhs => lhs; rw [← Real.rpow_one x]
  rw [← Real.rpow_add hx]
  rw [show (1 : ℝ) + -(1/2) = 1/2 by norm_num]
  exact Real.rpow_le_one hx.le hx₁ (by norm_num)

/-- RR-64-B2-SIDES (RR-64-B-C23 §4.1, C2-r). In the corrected
chart the frozen Raychaudhuri equation gives the second outgoing
radius estimate from the first-order majorants and the matching-curve
power bound. It applies to each side with the same explicit constant. -/
theorem rr64b2Sides_secondRadiusEstimate {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} {Λ U W T a m C K : ℝ} {p : ℝ × ℝ}
    (hSol : IsDoubleNullSolution 2 Λ D Ω r φ) (hp : p ∈ D)
    (hU : 0 < U) (hU₁ : U ≤ 1) (hW : 0 < W) (hW₁ : W ≤ 1)
    (hT : 0 < T) (hT₁ : T ≤ 1) (ha : 0 ≤ a) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hCurve : W^m ≤ K*T)
    (hr : |r p| ≤ C*U)
    (hrV : |partialV D r p| ≤ C*(U^(a+2)+W^(2*m-1)))
    (hφV : |partialV D φ p| ≤ C*(W^(m-1)*U^(-(1/2):ℝ)+U^(a+1)))
    (hLV : |partialV D (fun q => Real.log (Ω q)) p| ≤
      C*(U^(a+1)+W^(m-1)*T^(-(1/2):ℝ))) :
    |partialV D (partialV D r) p| ≤
      (C^2*(2+K)+2*C^3)*(U^(2*a+3)+U^(a+2)*W^(m-1)*T^(-(1/2):ℝ)+W^(2*m-2)) := by
  let X := U^(2*a+3)
  let Y := U^(a+2)*W^(m-1)*T^(-(1/2):ℝ)
  let Z := W^(2*m-2)
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hCurve' : W^m*T^(-(1/2):ℝ) ≤ K := calc
    _ ≤ (K*T)*T^(-(1/2):ℝ) := mul_le_mul_of_nonneg_right hCurve (by positivity)
    _ = K*(T*T^(-(1/2):ℝ)) := by ring
    _ ≤ K := mul_le_of_le_one_right hK (halfPower_le_one hT hT₁)
  have hFlat : U^(a+1)*W ≤ 1 := calc
    _ ≤ 1*W := mul_le_mul_of_nonneg_right (Real.rpow_le_one hU.le hU₁ (by linarith)) hW.le
    _ = W := one_mul _
    _ ≤ 1 := hW₁
  have hCross₁ : U^(a+1)*W^(2*m-1) ≤ Z := calc
    _ = Z*(U^(a+1)*W) := by
      dsimp only [Z]
      rw [show 2*m-1=(2*m-2)+1 by ring, Real.rpow_add hW, Real.rpow_one]
      ring
    _ ≤ Z := mul_le_of_le_one_right hZ hFlat
  have hCross₂ : W^(m-1)*T^(-(1/2):ℝ)*W^(2*m-1) ≤ K*Z := calc
    _ = Z*(W^m*T^(-(1/2):ℝ)) := by
      dsimp only [Z]
      rw [show W^(m-1)*T^(-(1/2):ℝ)*W^(2*m-1) =
          (W^(m-1)*W^(2*m-1))*T^(-(1/2):ℝ) by ring, ← Real.rpow_add hW]
      rw [show m-1+(2*m-1) = (2*m-2)+m by ring, Real.rpow_add hW]
      ring
    _ ≤ K*Z := by simpa only [mul_comm Z K] using mul_le_mul_of_nonneg_left hCurve' hZ
  have hPr :
      (U^(a+1)+W^(m-1)*T^(-(1/2):ℝ))*(U^(a+2)+W^(2*m-1)) ≤ (2+K)*(X+Y+Z) := by
    have hSame : U^(a+1)*U^(a+2) = X := by
      rw [← Real.rpow_add hU]
      congr 1
      ring
    rw [add_mul,mul_add,mul_add,hSame]
    have hEq : W^(m-1)*T^(-(1/2):ℝ)*U^(a+2) = Y := by dsimp [Y]; ring
    rw [hEq]
    nlinarith only [hCross₁,hCross₂,hX,hY,hZ,
      mul_nonneg hK hX,mul_nonneg hK hY]
  let P := W^(m-1)*U^(-(1/2):ℝ)
  let Q := U^(a+1)
  have hSc : U*(P+Q)^2 ≤ 2*(X+Z) := by
    have hP : U*P^2 = Z := by
      dsimp only [P,Z]
      rw [mul_pow,pow_two (W^(m-1)),pow_two (U^(-(1/2):ℝ)),← Real.rpow_add hW,← Real.rpow_add hU]
      rw [show (-(1/2):ℝ) + -(1/2) = -1 by norm_num,Real.rpow_neg_one]
      rw [show m-1+(m-1) = 2*m-2 by ring]
      field_simp
    have hQ : U*Q^2 = X := by
      dsimp only [Q,X]
      rw [pow_two (U^(a+1)),← Real.rpow_add hU]
      conv_lhs => lhs; rw [← Real.rpow_one U]
      rw [← Real.rpow_add hU]
      congr 1
      ring
    calc
      _ ≤ U*(2*(P^2+Q^2)) := mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (P-Q)]) hU.le
      _ = 2*(X+Z) := by rw [mul_comm 2,← mul_assoc,mul_comm U (P^2+Q^2),add_mul,mul_comm (P^2),mul_comm (Q^2),hP,hQ]; ring
  rw [(RiiOwnerB.raychaudhuri_secondPartials hSol hp).2]
  calc
    _ ≤ |partialV D (fun q => Real.log (Ω q)) p * partialV D r p| +
      |r p*(partialV D φ p)^2| := abs_sub _ _
    _ ≤ (C*(U^(a+1)+W^(m-1)*T^(-(1/2):ℝ)))*(C*(U^(a+2)+W^(2*m-1))) +
      (C*U)*(C*(P+Q))^2 := by
      rw [abs_mul,abs_mul,abs_pow]
      apply add_le_add
      · exact mul_le_mul hLV hrV (abs_nonneg _) (by positivity)
      · exact mul_le_mul hr (pow_le_pow_left₀ (abs_nonneg _) hφV 2) (by positivity) (by positivity)
    _ = C^2*((U^(a+1)+W^(m-1)*T^(-(1/2):ℝ))*(U^(a+2)+W^(2*m-1))) +
      C^3*(U*(P+Q)^2) := by ring
    _ ≤ C^2*((2+K)*(X+Y+Z))+C^3*(2*(X+Z)) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hPr (by positivity)) (mul_le_mul_of_nonneg_left hSc (by positivity))
    _ ≤ _ := by
      change _ ≤ (C^2*(2+K)+2*C^3)*(X+Y+Z)
      nlinarith only [mul_nonneg (show 0 ≤ C^3 by positivity) hY]

private theorem rpow_square {x s : ℝ} (hx : 0 < x) : (x^s)^2 = x^(2*s) := by
  rw [pow_two,← Real.rpow_add hx,show s+s=2*s by ring]

/-- RR-64-B2-SIDES (RR-64-B-C23 §4.2 and review F-3). The mixed
monomial is bounded by the sum of the two source weights through their
geometric mean. The same bound applies at real similarity index m. -/
theorem rr64b2Sides_mixedScalarInterpolation {U W T a m K : ℝ}
    (hU : 0 < U) (hU₁ : U ≤ 1) (hW : 0 < W) (hT : 0 < T)
    (hK : 0 ≤ K) (hCurve : W^m ≤ K*T) :
    U^a*W^(m-1)*T^(-(1/2):ℝ) ≤
      (1+K)/2*(U^(-(3/2):ℝ)*W^(m-2)+U^(2*a+1)) := by
  let F := W^(m/2)*T^(-(1/2):ℝ)
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hF₂ : F^2 ≤ K := by
    dsimp only [F]
    rw [mul_pow,rpow_square hW,rpow_square hT,
      show 2*(m/2)=m by ring,show 2*(-(1/2):ℝ) = -1 by norm_num,Real.rpow_neg_one,
      ← div_eq_mul_inv]
    exact (div_le_iff₀ hT).mpr hCurve
  have hFB : F ≤ 1+K := by
    apply (sq_le_sq₀ hF (by positivity)).mp
    nlinarith only [hF₂,hK,sq_nonneg K]
  let P := U^(-(3/4):ℝ)*W^((m-2)/2)
  let Q := U^(a+1/2)
  have hP : P^2 = U^(-(3/2):ℝ)*W^(m-2) := by
    dsimp only [P]
    rw [mul_pow,rpow_square hU,rpow_square hW]
    congr 1 <;> congr 1 <;> ring
  have hQ : Q^2 = U^(2*a+1) := by
    dsimp only [Q]
    rw [rpow_square hU]
    congr 1
    ring
  have hGeom : U^a*W^(m-1)*T^(-(1/2):ℝ) ≤ F*(P*Q) := by
    have hUp : U^a ≤ U^(a-1/4) :=
      Real.rpow_le_rpow_of_exponent_ge hU hU₁ (by linarith)
    have hEq : F*(P*Q) = U^(a-1/4)*W^(m-1)*T^(-(1/2):ℝ) := by
      dsimp only [F,P,Q]
      calc
        _ = (U^(-(3/4):ℝ)*U^(a+1/2))*(W^(m/2)*W^((m-2)/2))*T^(-(1/2):ℝ) := by ring
        _ = _ := by
          rw [← Real.rpow_add hU,← Real.rpow_add hW,
            show -(3/4:ℝ)+(a+1/2)=a-1/4 by ring,
            show m/2+(m-2)/2=m-1 by ring]
    rw [hEq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hUp (by positivity)) (by positivity)
  have hPQ : 0 ≤ P*Q := by dsimp [P,Q]; positivity
  calc
    _ ≤ F*(P*Q) := hGeom
    _ ≤ (1+K)*(P*Q) := mul_le_mul_of_nonneg_right hFB hPQ
    _ ≤ (1+K)*((P^2+Q^2)/2) := by
      exact mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (P-Q)]) (by positivity)
    _ = _ := by rw [hP,hQ]; ring

end CriticalCollapse.RrChainC

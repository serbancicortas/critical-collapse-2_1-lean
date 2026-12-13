module

public import CriticalCollapse.Proofs.RiiOwnerC.RadialPolynomialBounds
public import CriticalCollapse.Proofs.RrChainD.RaychaudhuriJets

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set DoubleNull

/-- Graph node RR-64-B2-SIDES (RR-64-B-C23 §5.1), numerical estimate for
the four terms of the differentiated Raychaudhuri equation at real index m.
The matching-curve power bound and the slice order suffice. -/
theorem rr64b2Sides_thirdRadiusWeights {U W T a m K : ℝ}
    (hU : 0 < U) (hU₁ : U ≤ 1) (hW : 0 < W) (hW₁ : W ≤ 1)
    (hT : 0 < T) (hTU : T ≤ U) (ha : 0 ≤ a) (hm : 2 ≤ m)
    (hK : 0 ≤ K) (hCurve : W^m ≤ K*T) :
    (U^(2*a+2)+W^(m-2)*T^(-(1/2):ℝ))*(U^(a+2)+W^(2*m-1)) +
    (U^(a+1)+W^(m-1)*T^(-(1/2):ℝ))*
      (U^(2*a+3)+U^(a+2)*W^(m-1)*T^(-(1/2):ℝ)+W^(2*m-2)) +
    (U^(a+2)+W^(2*m-1))*(U^(a+1)+W^(m-1)*U^(-(1/2):ℝ))^2 +
    2*U*(U^(a+1)+W^(m-1)*U^(-(1/2):ℝ))*
      (U^(2*a+2)+W^(m-2)*U^(-(1/2):ℝ)) ≤
    (8+4*K)*(U^(3*a+4)+U^(a+2)*W^(m-2)*T^(-(1/2):ℝ)+W^(2*m-3)) := by
  let X := U^(a+1)
  let R := U^(a+2)
  let B := W^(m-2)
  let D := W^(2*m-3)
  let t := T^(-(1/2):ℝ)
  let u := U^(-(1/2):ℝ)
  let P := X^2*R
  let Q := R*B*t
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hX₁ : X ≤ 1 := Real.rpow_le_one hU.le hU₁ (by linarith)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have huT : u ≤ t := Real.rpow_le_rpow_of_nonpos hT hTU (by norm_num)
  have ht2 : T*t^2 = 1 := by
    dsimp [t]
    rw [pow_two, ← Real.rpow_add hT, show (-(1/2):ℝ)+ -(1/2) = -1 by norm_num,
      Real.rpow_neg_one, mul_inv_cancel₀ hT.ne']
  have hu2 : U*u^2 = 1 := by
    dsimp [u]
    rw [pow_two, ← Real.rpow_add hU, show (-(1/2):ℝ)+ -(1/2) = -1 by norm_num,
      Real.rpow_neg_one, mul_inv_cancel₀ hU.ne']
  have hTt : T*t ≤ 1 := by
    calc
      T*t = T^(1/2:ℝ) := by
        conv_lhs => lhs; rw [← Real.rpow_one T]
        dsimp [t]
        rw [← Real.rpow_add hT, show (1:ℝ)+ -(1/2) = 1/2 by norm_num]
      _ ≤ 1 := Real.rpow_le_one hT.le (hTU.trans hU₁) (by norm_num)
  have hCurve₁ : W^m*t ≤ K := calc
    _ ≤ K*T*t := mul_le_mul_of_nonneg_right hCurve ht
    _ = K*(T*t) := by ring
    _ ≤ K := mul_le_of_le_one_right hK hTt
  have hCurve₂ : W^m*t^2 ≤ K := calc
    _ ≤ K*T*t^2 := mul_le_mul_of_nonneg_right hCurve (sq_nonneg _)
    _ = K := by rw [mul_assoc, ht2, mul_one]
  have e1 : W^(m-1) = W*B := by
    dsimp [B]
    conv_rhs => lhs; rw [← Real.rpow_one W]
    rw [← Real.rpow_add hW]
    congr 1
    ring
  have e2 : W^(2*m-2) = W*D := by
    dsimp [D]
    conv_rhs => lhs; rw [← Real.rpow_one W]
    rw [← Real.rpow_add hW]
    congr 1
    ring
  have e3 : W^(2*m-1) = W^2*D := by
    dsimp [D]
    rw [← Real.rpow_natCast, ← Real.rpow_add hW]
    congr 1
    push_cast
    ring
  have e4 : W*B^2 = D := by
    dsimp [B,D]
    rw [pow_two, ← Real.rpow_add hW]
    conv_lhs => lhs; rw [← Real.rpow_one W]
    rw [← Real.rpow_add hW]
    congr 1
    ring
  have e5 : W^2*B = W^m := by
    dsimp [B]
    rw [← Real.rpow_natCast, ← Real.rpow_add hW]
    congr 1
    push_cast
    ring
  have e6 : U*X = R := by
    dsimp [X,R]
    conv_lhs => lhs; rw [← Real.rpow_one U]
    rw [← Real.rpow_add hU]
    congr 1
    ring
  have e7 : X^2 = U^(2*a+2) := by
    dsimp [X]
    rw [pow_two, ← Real.rpow_add hU]
    congr 1
    ring
  have e8 : X*R = U^(2*a+3) := by
    dsimp [X,R]
    rw [← Real.rpow_add hU]
    congr 1
    ring
  have e9 : P = U^(3*a+4) := by
    dsimp only [P]
    rw [e7]
    dsimp [R]
    rw [← Real.rpow_add hU]
    congr 1
    ring
  have hWD : W*D ≤ D := mul_le_of_le_one_left hD hW₁
  have hW2D : W^2*D ≤ D :=
    mul_le_of_le_one_left hD (by nlinarith only [mul_nonneg hW.le (sub_nonneg.mpr hW₁), hW₁])
  have hL2 : (X^2+B*t)*(R+W^2*D) ≤ P+Q+(1+K)*D := by
    have h1 : X^2*(W^2*D) ≤ D :=
      (mul_le_of_le_one_left (by positivity) (by nlinarith only [mul_nonneg hX (sub_nonneg.mpr hX₁), hX₁])).trans hW2D
    have h2 : B*t*(W^2*D) ≤ K*D := calc
      _ = (W^m*t)*D := by rw [← e5]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCurve₁ hD
    dsimp only [P,Q]
    nlinarith only [h1,h2]
  have hL1 : (X+W*B*t)*(X*R+R*W*B*t+W*D) ≤ P+(2+K)*Q+(1+K)*D := by
    have h1 : X*(R*W*B*t) ≤ Q := calc
      _ ≤ R*W*B*t := mul_le_of_le_one_left (by positivity) hX₁
      _ ≤ Q := by
        dsimp only [Q]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hR hW₁) hB) ht
    have h2 : W*B*t*(X*R) ≤ Q := by
      convert h1 using 1; ring
    have h3 : X*(W*D) ≤ D := (mul_le_of_le_one_left (by positivity) hX₁).trans hWD
    have h4 : W*B*t*(R*W*B*t) ≤ K*Q := calc
      _ = (W^m*t)*Q := by rw [← e5]; dsimp [Q]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCurve₁ hQ
    have h5 : W*B*t*(W*D) ≤ K*D := calc
      _ = (W^m*t)*D := by rw [← e5]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCurve₁ hD
    dsimp only [P]
    nlinarith only [h1,h2,h3,h4,h5]
  have hP1 : (R+W^2*D)*(X+W*B*u)^2 ≤ 2*P+(4+2*K)*D := by
    have hX2 : X^2 ≤ 1 := by
      nlinarith only [mul_nonneg hX (sub_nonneg.mpr hX₁), hX₁]
    have h1 : W^2*D*X^2 ≤ D := (mul_le_of_le_one_right (by positivity) hX2).trans hW2D
    have h2 : R*(W*B*u)^2 ≤ D := calc
      _ = X*(W*D) := by rw [← e6, ← e4]; linear_combination (X*W^2*B^2)*hu2
      _ ≤ W*D := mul_le_of_le_one_left (by positivity) hX₁
      _ ≤ D := hWD
    have h3 : W^2*D*(W*B*u)^2 ≤ K*D := calc
      _ ≤ W^2*D*(W*B*t)^2 := by gcongr
      _ = (W^m*t^2)*(W^m*D) := by rw [← e5]; ring
      _ ≤ K*(W^m*D) := mul_le_mul_of_nonneg_right hCurve₂ (by positivity)
      _ ≤ K*D := mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left hD (Real.rpow_le_one hW.le hW₁ (by linarith))) hK
    calc
      _ ≤ (R+W^2*D)*(2*(X^2+(W*B*u)^2)) :=
        mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (X-W*B*u)]) (by positivity)
      _ ≤ _ := by dsimp only [P]; nlinarith only [h1,h2,h3]
  have hP2 : U*(X+W*B*u)*(X^2+B*u) ≤ P+2*Q+D := by
    have h1 : R*(B*u) ≤ Q := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left huT (mul_nonneg hR hB)
    have h2 : U*(W*B*u)*X^2 ≤ Q := calc
      _ = R*(B*u)*(W*X) := by rw [← e6]; ring
      _ ≤ R*(B*u) := mul_le_of_le_one_right (by positivity)
        (by simpa using mul_le_mul hW₁ hX₁ hX zero_le_one)
      _ ≤ Q := h1
    have h3 : U*(W*B*u)*(B*u) = D := by
      rw [← e4]
      linear_combination (W*B^2)*hu2
    rw [show U*(X+W*B*u)*(X^2+B*u) =
      (U*X)*X^2+U*X*(B*u)+U*(W*B*u)*X^2+U*(W*B*u)*(B*u) by ring, e6,h3]
    dsimp only [P]
    nlinarith only [h1,h2]
  rw [e1,e2,e3,← e7,← e8,← e9,← mul_assoc (U^(a+2)) W (W^(m-2))]
  change (X^2+B*t)*(R+W^2*D) + (X+W*B*t)*(X*R+R*W*B*t+W*D) +
    (R+W^2*D)*(X+W*B*u)^2 + 2*U*(X+W*B*u)*(X^2+B*u) ≤ (8+4*K)*(P+Q+D)
  nlinarith only [hL2,hL1,hP1,hP2,hP,hQ,hD,mul_nonneg hK hP,
    mul_nonneg hK hQ,mul_nonneg hK hD]

/-- Graph node RR-64-B2-SIDES (RR-64-B-C23 §5.1, C3-rV).
On a corrected smooth side, the third outgoing radius jet satisfies
the three source weights using only the lower-order rows and the matching-curve
power bound. The coefficient is independent of the distance to the seam. -/
theorem rr64b2Sides_thirdRadiusOutgoingEstimate {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} {Λ U W T a m C K : ℝ} {p : ℝ × ℝ}
    (hSol : IsDoubleNullSolution 3 Λ D Ω r φ) (hp : p ∈ D)
    (hU : 0 < U) (hU₁ : U ≤ 1) (hW : 0 < W) (hW₁ : W ≤ 1)
    (hT : 0 < T) (hTU : T ≤ U) (ha : 0 ≤ a) (hm : 2 ≤ m)
    (hC : 1 ≤ C) (hK : 0 ≤ K) (hCurve : W^m ≤ K*T)
    (hr : |r p| ≤ C*U)
    (hrV : |partialV D r p| ≤ C*(U^(a+2)+W^(2*m-1)))
    (hrVV : |partialV D (partialV D r) p| ≤
      C*(U^(2*a+3)+U^(a+2)*W^(m-1)*T^(-(1/2):ℝ)+W^(2*m-2)))
    (hφV : |partialV D φ p| ≤ C*(U^(a+1)+W^(m-1)*U^(-(1/2):ℝ)))
    (hφVV : |partialV D (partialV D φ) p| ≤ C*(U^(2*a+2)+W^(m-2)*U^(-(1/2):ℝ)))
    (hLV : |partialV D (fun q => Real.log (Ω q)) p| ≤
      C*(U^(a+1)+W^(m-1)*T^(-(1/2):ℝ)))
    (hLVV : |partialV D (partialV D (fun q => Real.log (Ω q))) p| ≤
      C*(U^(2*a+2)+W^(m-2)*T^(-(1/2):ℝ))) :
    |partialV D (partialV D (partialV D r)) p| ≤
      C^3*(8+4*K)*(U^(3*a+4)+U^(a+2)*W^(m-2)*T^(-(1/2):ℝ)+W^(2*m-3)) := by
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hPolynomial := RiiOwnerC.radiusThird_polynomial_bound hC hU.le
    (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) hr hrV hrVV hφV hφVV hLV hLVV
  have hWeights := rr64b2Sides_thirdRadiusWeights hU hU₁ hW hW₁ hT hTU ha hm hK hCurve
  rw [RrChainD.strip2G_radiusThird hSol hp]
  rw [mul_comm (partialV D (partialV D r) p), mul_comm (partialV D r p)
    (partialV D (partialV D (fun q => Real.log (Ω q))) p), add_comm]
  exact hPolynomial.trans ((mul_le_mul_of_nonneg_left hWeights (pow_nonneg hC₀ 3)).trans_eq
    (by ring))

end CriticalCollapse.RrChainC

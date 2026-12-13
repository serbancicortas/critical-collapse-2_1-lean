module

public import CriticalCollapse.Proofs.RiiOwnerC.Closure3.CombinedFieldCalculus

@[expose] public section

namespace CriticalCollapse.EpsChainB

open Set

/-- RR-64-B2, RR-64-B-C23 §5.3. The actual non-cancelling third-lapse
integrand, evaluated on the corrected chart, has a four-monomial
majorant. The endpoint loss in the product of two scalar errors is
retained at this stage. -/
theorem firstStrip_thirdLapseBulkRows {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} {Λ X W T a m K C : ℝ} {p : ℝ × ℝ}
    (hSol : IsDoubleNullSolution 3 Λ D Ω r φ) (hp : p ∈ D)
    (hX : 0 < X) (hX₁ : X ≤ 1) (hW : 0 < W) (hW₁ : W ≤ 1)
    (hT : 0 < T) (hT₁ : T ≤ 1) (ha : 0 ≤ a) (hC : 1 ≤ C) (hK : 0 ≤ K)
    (hCurve : W^m*T^(-1:ℝ) ≤ K) :
    let U := partialU D
    let V := partialV D
    let L := fun q => Real.log (Ω q)
    |Ω p| ≤ C*X^a →
    |V L p| ≤ C*(X^(a+1)+W^(m-1)*T^(-(1/2):ℝ)) →
    |V (V L) p| ≤ C*(X^(2*a+2)+W^(m-2)*T^(-(1/2):ℝ)) →
    |V φ p| ≤ C*(X^(a+1)+W^(m-1)*X^(-(1/2):ℝ)) →
    |U (V φ) p| ≤ C*(X^a+W^(m-1)*X^(-(3/2):ℝ)) →
    |V (V φ) p| ≤ C*(X^(2*a+2)+W^(m-2)*X^(-(1/2):ℝ)) →
    |U (V (V φ)) p| ≤ C*(X^(2*a+1)+W^(m-2)*X^(-(3/2):ℝ)) →
    |Λ/2*V (V Ω) p-U (V (V φ)) p*V φ p-2*U (V φ) p*V (V φ) p| ≤
      (|Λ|/2*(C^2+2*C^3*(1+K))+6*C^2)*
        (X^(3*a+2)+W^(m-2)*T^(-(1/2):ℝ)*X^a+
          W^(m-2)*X^(a-1/2)+W^(2*m-3)*X^(-2:ℝ)) := by
  intro U V L hΩ hL hLL hφv hφuv hφvv hφuvv
  let Q := W^(m-2)*T^(-(1/2):ℝ)
  let M := W^(m-1)*T^(-(1/2):ℝ)
  let P := X^(3*a+2)
  let J := W^(m-2)*X^(a-1/2)
  let R := W^(2*m-3)*X^(-2:ℝ)
  let E := P+Q*X^a+J+R
  have hE : 0 ≤ E := by dsimp [E,P,Q,J,R]; positivity
  have hC₀ : 0 ≤ C := by linarith
  have hQlo : W^(m-2) ≤ Q := by
    have H := Real.rpow_le_rpow_of_exponent_ge hT hT₁
      (show -(1/2:ℝ) ≤ 0 by norm_num)
    rw [Real.rpow_zero] at H
    exact le_mul_of_one_le_right (by positivity) H
  have hM : M^2 ≤ K*Q := by
    have H := mul_le_mul_of_nonneg_right hCurve (show 0 ≤ W^(m-2) by positivity)
    calc
      _ = W^(2*m-2)*T^(-1:ℝ) := by
        dsimp [M]
        rw [pow_two,mul_mul_mul_comm,← Real.rpow_add hW,← Real.rpow_add hT]
        ring_nf
      _ = (W^m*T^(-1:ℝ))*W^(m-2) := by
        rw [mul_right_comm,← Real.rpow_add hW]
        ring_nf
      _ ≤ _ := H.trans (mul_le_mul_of_nonneg_left hQlo hK)
  have hSquare : |V L p|^2 ≤ 2*C^2*(X^(2*a+2)+K*Q) := by
    have H := (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans hL)).2 hL
    have H₂ := mul_le_mul_of_nonneg_left (sq_nonneg (X^(a+1)-M)) (sq_nonneg C)
    have hPow : (X^(a+1))^2 = X^(2*a+2) := by
      rw [pow_two,← Real.rpow_add hX]; ring_nf
    change |V L p|^2 ≤ (C*(X^(a+1)+M))^2 at H
    rw [mul_pow] at H
    have H₃ := mul_le_mul_of_nonneg_left hM (show 0 ≤ 2*C^2 by positivity)
    have H₄ : 2*C^2*(X^(a+1))^2 = 2*C^2*X^(2*a+2) := by rw [hPow]
    nlinarith only [H,H₂,H₃,H₄]
  have hRaw : |V (V Ω) p| ≤ (C^2+2*C^3*(1+K))*E := by
    have hId := RiiOwnerC.Closure3.lapse_second_from_log hSol.2.1
      (hSol.2.2.1.of_le (by norm_num)) hSol.2.2.2.2.2.1 hp
    change V (V Ω) p = Ω p*(V (V L) p+(V L p)^2) at hId
    have hP : X^a*X^(2*a+2) = P := by dsimp [P]; rw [← Real.rpow_add hX]; ring_nf
    have hDom : P+Q*X^a ≤ E := by
      dsimp [E,J,R]
      exact le_add_of_nonneg_right (by positivity) |>.trans (le_add_of_nonneg_right (by positivity))
    have hSqDom : P+K*Q*X^a ≤ (1+K)*E := by
      have hP₀ : 0 ≤ P := by dsimp [P]; positivity
      have hQ₀ : 0 ≤ Q*X^a := by dsimp [Q]; positivity
      have H := mul_le_mul_of_nonneg_left hDom (show 0 ≤ 1+K by positivity)
      nlinarith only [H,mul_nonneg hK hP₀,hQ₀]
    calc
      _ = |Ω p| * |V (V L) p+(V L p)^2| := by rw [hId,abs_mul]
      _ ≤ (C*X^a)*(C*(X^(2*a+2)+Q)+2*C^2*(X^(2*a+2)+K*Q)) := by
        have H := abs_add_le (V (V L) p) ((V L p)^2)
        rw [abs_pow] at H
        exact mul_le_mul hΩ (H.trans (add_le_add hLL hSquare)) (abs_nonneg _) (by positivity)
      _ = C^2*(P+Q*X^a)+2*C^3*(P+K*Q*X^a) := by
        rw [show (C*X^a)*(C*(X^(2*a+2)+Q)+2*C^2*(X^(2*a+2)+K*Q)) =
          C^2*(X^a*X^(2*a+2)+Q*X^a)+2*C^3*(X^a*X^(2*a+2)+K*Q*X^a) by ring,hP]
      _ ≤ _ := (add_le_add (mul_le_mul_of_nonneg_left hDom (by positivity))
        (mul_le_mul_of_nonneg_left hSqDom (by positivity))).trans_eq (by ring)
  have prod {f g e d j : ℝ} (he : a ≤ e) (hd : a+1 ≤ d)
      (hSum : e+d = 3*a+2) (hj : 0 ≤ j) (hj₁ : j ≤ 1)
      (hf : |f| ≤ C*(X^e+W^(m-2+j)*X^(-(3/2):ℝ)))
      (hg : |g| ≤ C*(X^d+W^(m-1-j)*X^(-(1/2):ℝ))) : |f*g| ≤ 2*C^2*E := by
    have h₁ : W^(m-1-j)*X^(e-1/2) ≤ J :=
      mul_le_mul (Real.rpow_le_rpow_of_exponent_ge hW hW₁ (by linarith))
        (Real.rpow_le_rpow_of_exponent_ge hX hX₁ (by linarith))
        (by positivity) (by positivity)
    have h₂ : W^(m-2+j)*X^(d-3/2) ≤ J :=
      mul_le_mul (Real.rpow_le_rpow_of_exponent_ge hW hW₁ (by linarith))
        (Real.rpow_le_rpow_of_exponent_ge hX hX₁ (by linarith))
        (by positivity) (by positivity)
    have hR : 0 ≤ R := by dsimp [R]; positivity
    have hP : 0 ≤ P := by dsimp [P]; positivity
    have hQ : 0 ≤ Q*X^a := by dsimp [Q]; positivity
    rw [abs_mul]
    calc
      _ ≤ (C*(X^e+W^(m-2+j)*X^(-(3/2):ℝ)))*(C*(X^d+W^(m-1-j)*X^(-(1/2):ℝ))) :=
        mul_le_mul hf hg (abs_nonneg _) (by positivity)
      _ = C^2*(P+W^(m-1-j)*X^(e-1/2)+W^(m-2+j)*X^(d-3/2)+R) := by
        calc
          _ = C^2*(X^e*X^d+W^(m-1-j)*(X^e*X^(-(1/2):ℝ))+
              W^(m-2+j)*(X^d*X^(-(3/2):ℝ))+
              (W^(m-2+j)*W^(m-1-j))*(X^(-(3/2):ℝ)*X^(-(1/2):ℝ))) := by ring
          _ = _ := by
            dsimp [P,R]
            rw [← Real.rpow_add hX,hSum]
            simp only [← Real.rpow_add hX,← Real.rpow_add hW]
            ring_nf
      _ ≤ C^2*(2*E) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        change _ ≤ 2*(P+Q*X^a+J+R)
        linarith only [h₁,h₂,hP,hQ,hR]
      _ = _ := by ring
  have h₁ := prod (j := 0) (by linarith : a ≤ 2*a+1) (le_refl (a+1)) (by ring)
    (by norm_num) (by norm_num) (by simpa only [add_zero] using hφuvv)
    (by simpa only [sub_zero] using hφv)
  have h₂ := prod (j := 1) (le_refl a) (by linarith : a+1 ≤ 2*a+2) (by ring)
    (by norm_num) (by norm_num)
    (by simpa only [show m-2+1=m-1 by ring] using hφuv)
    (by simpa only [show m-1-1=m-2 by ring] using hφvv)
  have hΛ : |Λ/2*V (V Ω) p| ≤ |Λ|/2*((C^2+2*C^3*(1+K))*E) := by
    rw [abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_left hRaw (by positivity)
  have h₂' : |2*U (V φ) p*V (V φ) p| ≤ 2*(2*C^2*E) := by
    rw [mul_assoc,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_left h₂ (by norm_num)
  change _ ≤ (|Λ|/2*(C^2+2*C^3*(1+K))+6*C^2)*E
  exact ((abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans
    (add_le_add (add_le_add hΛ h₁) h₂'))).trans_eq (by ring)

end CriticalCollapse.EpsChainB

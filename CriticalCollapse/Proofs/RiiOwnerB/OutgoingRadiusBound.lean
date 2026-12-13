module

public import CriticalCollapse.Proofs.RiiOwnerB.OutgoingLapseIntegral
public import CriticalCollapse.Proofs.RiiOwnerB.RadiusSecond

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

/-- Graph node P:main-proposition-region-ii#dV2-r-and-du2-r
(arXiv v1 L.1783–1789): the actual outgoing Raychaudhuri factors imply all
three source monomials, with one explicit coefficient before the point.
The moving-endpoint term is retained, rather than absorbed into a worse power. -/
theorem outgoingRadius_second_bound {X Y m q N R rv pv lv rr C B L K Ymax : ℝ}
    (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y) (hm : 0 < m) (hq : 0 ≤ q)
    (hR0 : 0 ≤ R) (hRX : R ≤ X) (hC : 0 ≤ C) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hK : 0 ≤ K) (hYm : 0 ≤ Ymax) (hYmax : Y ≤ Ymax)
    (hcurve : Y^N*m^(-(1/2):ℝ) ≤ K)
    (hrv : |rv| ≤ C*(X^(q+2)+Y^(2*N-1)))
    (hpv : |pv| ≤ B*(Y^(N-1)*X^(-(1/2):ℝ)+X^(q+1)))
    (hlv : |lv| ≤ L*(X^(q+1)+Y^(N-1)*m^(-(1/2):ℝ)))
    (heq : rr = lv*rv-R*pv^2) :
    |rr| ≤ (C*L*(1+Ymax+K)+2*B^2)*
      (X^(2*q+3)+X^(q+2)*(Y^(N-1)*m^(-(1/2):ℝ))+Y^(2*N-2)) := by
  let a := Y^(N-1)*X^(-(1/2):ℝ)
  let b := X^(q+1)
  let M := Y^(N-1)*m^(-(1/2):ℝ)
  let P := X^(2*q+3)
  let Q := X^(q+2)*M
  let S := Y^(2*N-2)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hab : 0 ≤ B*(a+b) := by dsimp [a,b]; positivity
  have hs := mul_self_le_mul_self (abs_nonneg pv) hpv
  change |pv| * |pv| ≤ (B*(a+b))*(B*(a+b)) at hs
  rw [← pow_two,← pow_two,sq_abs] at hs
  have hs' : pv^2 ≤ 2*B^2*(a^2+b^2) := by
    have H := mul_nonneg (sq_nonneg (a-b)) (sq_nonneg B)
    nlinarith only [hs,H]
  have hpa : X*a^2 = S := by
    dsimp [a,S]
    rw [mul_pow,pow_two,pow_two,← Real.rpow_add hY,← Real.rpow_add hX]
    norm_num only [show (-(1/2):ℝ)+(-(1/2):ℝ) = -1 by norm_num]
    rw [Real.rpow_neg_one]
    have hy : Y^((N-1)+(N-1)) = Y^(2*N-2) := by congr 1; ring
    rw [hy]
    field_simp
  have hpb : X*b^2 = P := by
    dsimp [b,P]
    calc
      X*(X^(q+1))^2 = X^(1:ℝ)*(X^(q+1)*X^(q+1)) := by rw [pow_two,Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hX,← Real.rpow_add hX]; congr 1; ring
  have hscalar : R*pv^2 ≤ 2*B^2*(S+P) := by
    have H := (mul_le_mul_of_nonneg_right hRX (sq_nonneg pv)).trans (mul_le_mul_of_nonneg_left hs' hX.le)
    apply H.trans_eq
    calc
      X*(2*B^2*(a^2+b^2)) = 2*B^2*(X*a^2+X*b^2) := by ring
      _ = _ := by rw [hpa,hpb]
  have hb1 : b ≤ 1 := Real.rpow_le_one hX.le hX1 (by linarith)
  have hpow₁ : X^(q+2)*b = P := by dsimp [b,P]; rw [← Real.rpow_add hX]; congr 1; ring
  have hpow₂ : Y^(2*N-1) = S*Y := by
    dsimp [S]
    calc
      Y^(2*N-1) = Y^((2*N-2)+1) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add hY,Real.rpow_one]

  have hpow₃ : Y^(2*N-1)*M = S*(Y^N*m^(-(1/2):ℝ)) := by
    dsimp [M,S]
    calc
      _ = (Y^(2*N-1)*Y^(N-1))*m^(-(1/2):ℝ) := by ring
      _ = _ := by rw [← Real.rpow_add hY,← mul_assoc,← Real.rpow_add hY]; congr 2 <;> ring
  have hprod₁ : Y^(2*N-1)*b ≤ Ymax*S := by
    rw [hpow₂]
    have H := mul_le_mul hYmax hb1 (by dsimp [b]; positivity) hYm
    have H' := mul_le_mul_of_nonneg_left H hS
    nlinarith only [H']
  have hprod₂ : Y^(2*N-1)*M ≤ K*S := by
    rw [hpow₃]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hcurve hS
  have hlapse : |lv*rv| ≤ C*L*(P+Q+(Ymax+K)*S) := by
    rw [abs_mul]
    have H := mul_le_mul hlv hrv (abs_nonneg _) (by positivity : 0 ≤ L*(b+M))
    apply H.trans
    change (L*(b+M))*(C*(X^(q+2)+Y^(2*N-1))) ≤ _
    have Hsum := add_le_add hprod₁ hprod₂
    have H' := mul_le_mul_of_nonneg_left Hsum (mul_nonneg hC hL)
    dsimp only [Q]
    rw [← hpow₁]
    nlinarith only [H']
  rw [heq]
  have hscalar' : |R*pv^2| ≤ 2*B^2*(S+P) := by
    rw [abs_mul,abs_of_nonneg hR0,abs_of_nonneg (sq_nonneg pv)]
    exact hscalar
  have H := (abs_sub (lv*rv) (R*pv^2)).trans (add_le_add hlapse hscalar')
  change |lv*rv-R*pv^2| ≤ (C*L*(1+Ymax+K)+2*B^2)*(P+Q+S)
  nlinarith only [H,mul_nonneg (mul_nonneg (mul_nonneg hC hL) (add_nonneg hYm hK)) (add_nonneg hP hQ),
    mul_nonneg (mul_nonneg hC hL) hS,mul_nonneg (sq_nonneg B) hQ]

end CriticalCollapse.RiiOwnerB

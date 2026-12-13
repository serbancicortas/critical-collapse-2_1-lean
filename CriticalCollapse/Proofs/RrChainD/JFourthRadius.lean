module

public import CriticalCollapse.Proofs.RrChainD.JFourthWeights
public import CriticalCollapse.Proofs.RrChainD.RaychaudhuriJets

@[expose] public section
namespace CriticalCollapse.RrChainD

/-- Analytic J4 deduction supporting STRIP2-J (STRIP2-CLOSE section 5.2):
the actual fourth-radius identity and the G rows plus J3 give the full
asserted fourth-radius weight, retaining both T losses. No fourth scalar
jet or numerical fourth-radius estimate is a premise. -/
theorem strip2J_fourthRadiusBound {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution 3 Λ D Ω r φ)
    {p : ℝ × ℝ} (hp : p ∈ D) {T a m K C delta : ℝ}
    (hT : 0 < T) (hTU : T ≤ |p.1|) (hU1 : |p.1| ≤ 1) (hW1 : |p.2| ≤ 1)
    (ha : (3 : ℝ)/4 ≤ a) (hm : 4 ≤ m) (hK : 1 ≤ K) (hC : 1 ≤ C) (hd : 0 ≤ delta)
    (hwidth : |p.2|^(m/(a+2)) ≤ K*|p.1|^((1 : ℝ)/2))
    (hr : |r p| ≤ C*|p.1|)
    (hrV : |partialV D r p| ≤ C*(|p.1|^(a+2)+|p.2|^(2*m-1)))
    (hrVV : |partialV D (partialV D r) p| ≤ C*(|p.1|^(2*a+3)+|p.1|^(a+2)*|p.2|^(m-1-m/(a+2))+|p.2|^(2*m-2)))
    (hrVVV : |partialV D (partialV D (partialV D r)) p| ≤ C*(|p.1|^(3*a+4)+|p.1|^(a+2)*|p.2|^(m-2-m/(a+2))+|p.2|^(2*m-3)))
    (hfV : |partialV D φ p| ≤ C*(|p.1|^(a+1)+|p.2|^(m-1)*|p.1|^(-(1 : ℝ)/2)))
    (hfVV : |partialV D (partialV D φ) p| ≤ C*(|p.1|^(2*a+2)+|p.2|^(m-2)*|p.1|^(-(1 : ℝ)/2)))
    (hfVVV : |partialV D (partialV D (partialV D φ)) p| ≤ C*(|p.1|^(3*a+3)+|p.2|^(m-3)*|p.1|^(-(1 : ℝ)/2)+|p.2|^(m-2-m/(a+2))*|p.1|^(a+1)))
    (hlV : |partialV D (fun q => Real.log (Ω q)) p| ≤ C*(|p.1|^(a+1)+|p.2|^(m-1-m/(a+2))))
    (hlVV : |partialV D (partialV D (fun q => Real.log (Ω q))) p| ≤ C*(|p.1|^(2*a+2)+|p.2|^(m-2-m/(a+2))))
    (hlVVV : |partialV D (partialV D (partialV D (fun q => Real.log (Ω q)))) p| ≤
      C*T^(-delta)*(|p.1|^(3*a+3)+|p.2|^(m-2-m/(a+2))+|p.2|^(m-3)*T^(-(1 : ℝ)/2))) :
    |partialV D (partialV D (partialV D (partialV D r))) p| ≤
      89*C^3*K^2*T^(-delta)*(|p.1|^(4*a+5)+|p.1|^(a+2)*|p.2|^(m-2-m/(a+2))+|p.2|^(m-3)+
        (|p.1|^(a+2)+|p.2|^(2*m-1))*|p.2|^(m-3)*T^(-(1 : ℝ)/2)) := by
  let U := |p.1|
  let W := |p.2|
  let V := partialV D
  let lΩ := fun q => Real.log (Ω q)
  let D0 := U^(a+2)+W^(2*m-1)
  let R2 := U^(2*a+3)+U^(a+2)*W^(m-1-m/(a+2))+W^(2*m-2)
  let R3 := U^(3*a+4)+U^(a+2)*W^(m-2-m/(a+2))+W^(2*m-3)
  let P1 := U^(a+1)+W^(m-1)*U^(-(1 : ℝ)/2)
  let P2 := U^(2*a+2)+W^(m-2)*U^(-(1 : ℝ)/2)
  let P3 := U^(3*a+3)+W^(m-3)*U^(-(1 : ℝ)/2)+W^(m-2-m/(a+2))*U^(a+1)
  let L1 := U^(a+1)+W^(m-1-m/(a+2))
  let L2 := U^(2*a+2)+W^(m-2-m/(a+2))
  let J0 := U^(3*a+3)+W^(m-2-m/(a+2))
  let Q := D0*W^(m-3)*T^(-(1 : ℝ)/2)
  let N := U^(4*a+5)+U^(a+2)*W^(m-2-m/(a+2))+W^(m-3)
  let S := R3*L1+2*R2*L2+R2*P1^2+4*D0*P1*P2+2*U*P2^2+2*U*P1*P3+D0*J0
  let M := C^3*T^(-delta)
  have hU : 0 < U := hT.trans_le hTU
  have hC0 : 0 ≤ C := by linarith only [hC]
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hQ : 0 ≤ Q := by dsimp only [Q,D0,U,W]; positivity
  have hN : 0 ≤ N := by dsimp only [N,U,W]; positivity
  have hLoss : 1 ≤ T^(-delta) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hT
    (hTU.trans hU1) (neg_nonpos.mpr hd)
  have C23 : C^2 ≤ C^3 := pow_le_pow_right₀ hC (by norm_num : 2 ≤ (3 : ℕ))
  have C3M : C^3 ≤ M := le_mul_of_one_le_right (pow_nonneg hC0 3) hLoss
  have C2M : C^2 ≤ M := C23.trans C3M
  have C2L : C^2*T^(-delta) ≤ M := mul_le_mul_of_nonneg_right C23 (by positivity)
  have bP1 : (V φ p)^2 ≤ C^2*P1^2 := by
    have H := mul_self_le_mul_self (abs_nonneg _) hfV
    simpa only [mul_pow,sq_abs,← pow_two] using H
  have bP2 : (V (V φ) p)^2 ≤ C^2*P2^2 := by
    have H := mul_self_le_mul_self (abs_nonneg _) hfVV
    simpa only [mul_pow,sq_abs,← pow_two] using H
  have E1 : |V (V (V r)) p*V lΩ p| ≤ M*(R3*L1) := by
    rw [abs_mul]
    have H := mul_le_mul hrVVV hlV (abs_nonneg _) (by positivity)
    have HC := mul_le_mul_of_nonneg_right C2M (show 0 ≤ R3*L1 by dsimp only [R3,L1,U,W]; positivity)
    nlinarith only [H,HC]
  have E2 : |2*V (V r) p*V (V lΩ) p| ≤ M*(2*R2*L2) := by
    simp only [abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have H := mul_le_mul hrVV hlVV (abs_nonneg _) (by positivity)
    have HC := mul_le_mul_of_nonneg_right C2M (show 0 ≤ 2*R2*L2 by dsimp only [R2,L2,U,W]; positivity)
    nlinarith only [H,HC]
  have E3 : |V r p*V (V (V lΩ)) p| ≤ M*(D0*J0+Q) := by
    rw [abs_mul]
    have H := mul_le_mul hrV hlVVV (abs_nonneg _) (by positivity)
    have HC := mul_le_mul_of_nonneg_right C2L (show 0 ≤ D0*(J0+W^(m-3)*T^(-(1 : ℝ)/2)) by
      dsimp only [D0,J0,U,W]; positivity)
    dsimp only [D0,J0,Q,U,W] at HC ⊢
    nlinarith only [H,HC]
  have E4 : |V (V r) p*(V φ p)^2| ≤ M*(R2*P1^2) := by
    simp only [abs_mul,abs_pow,sq_abs]
    have H := mul_le_mul hrVV bP1 (sq_nonneg _) (by positivity)
    have HC := mul_le_mul_of_nonneg_right C3M (show 0 ≤ R2*P1^2 by dsimp only [R2,P1,U,W]; positivity)
    nlinarith only [H,HC]
  have E5 : |4*V r p*V φ p*V (V φ) p| ≤ M*(4*D0*P1*P2) := by
    simp only [abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have H := mul_le_mul (mul_le_mul hrV hfV (abs_nonneg _) (by positivity)) hfVV
      (abs_nonneg _) (by positivity)
    change |V r p| *|V φ p| *|V (V φ) p| ≤ (C*D0)*(C*P1)*(C*P2) at H
    have HC := mul_le_mul_of_nonneg_right C3M (show 0 ≤ 4*D0*P1*P2 by dsimp only [D0,P1,P2,U,W]; positivity)
    nlinarith only [H,HC]
  have E6 : |2*r p*(V (V φ) p)^2| ≤ M*(2*U*P2^2) := by
    simp only [abs_mul,abs_pow,sq_abs,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have H := mul_le_mul hr bP2 (sq_nonneg _) (by positivity)
    have HC := mul_le_mul_of_nonneg_right C3M (show 0 ≤ 2*U*P2^2 by dsimp only [P2,U,W]; positivity)
    nlinarith only [H,HC]
  have E7 : |2*r p*V φ p*V (V (V φ)) p| ≤ M*(2*U*P1*P3) := by
    simp only [abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have H := mul_le_mul (mul_le_mul hr hfV (abs_nonneg _) (by positivity)) hfVVV
      (abs_nonneg _) (by positivity)
    change |r p| *|V φ p| *|V (V (V φ)) p| ≤ (C*U)*(C*P1)*(C*P3) at H
    have HC := mul_le_mul_of_nonneg_right C3M (show 0 ≤ 2*U*P1*P3 by dsimp only [P1,P3,U,W]; positivity)
    nlinarith only [H,HC]
  have HE := strip2J_radiusFourth hsol hp
  change V (V (V (V r))) p = V (V (V r)) p*V lΩ p+2*V (V r) p*V (V lΩ) p+
    V r p*V (V (V lΩ)) p-V (V r) p*(V φ p)^2-4*V r p*V φ p*V (V φ) p-
    2*r p*(V (V φ) p)^2-2*r p*V φ p*V (V (V φ)) p at HE
  have HT1 := abs_add_le (V (V (V r)) p*V lΩ p) (2*V (V r) p*V (V lΩ) p)
  have HT2 := abs_add_le (V (V (V r)) p*V lΩ p+2*V (V r) p*V (V lΩ) p) (V r p*V (V (V lΩ)) p)
  have HT3 := abs_sub (V (V (V r)) p*V lΩ p+2*V (V r) p*V (V lΩ) p+V r p*V (V (V lΩ)) p) (V (V r) p*(V φ p)^2)
  have HT4 := abs_sub (V (V (V r)) p*V lΩ p+2*V (V r) p*V (V lΩ) p+V r p*V (V (V lΩ)) p-V (V r) p*(V φ p)^2) (4*V r p*V φ p*V (V φ) p)
  have HT5 := abs_sub (V (V (V r)) p*V lΩ p+2*V (V r) p*V (V lΩ) p+V r p*V (V (V lΩ)) p-V (V r) p*(V φ p)^2-4*V r p*V φ p*V (V φ) p) (2*r p*(V (V φ) p)^2)
  have HT6 := abs_sub (V (V (V r)) p*V lΩ p+2*V (V r) p*V (V lΩ) p+V r p*V (V (V lΩ)) p-V (V r) p*(V φ p)^2-4*V r p*V φ p*V (V φ) p-2*r p*(V (V φ) p)^2) (2*r p*V φ p*V (V (V φ)) p)
  rw [← HE] at HT6
  have HS : |V (V (V (V r))) p| ≤ M*(S+Q) := by
    dsimp only [S]
    linarith only [HT1,HT2,HT3,HT4,HT5,HT6,E1,E2,E3,E4,E5,E6,E7]
  have HP : S ≤ 88*K^2*N := strip2J_fourthRadiusProducts hU hU1 (abs_nonneg p.2) hW1 hK ha hm hwidth
  have HK : 1 ≤ K^2 := one_le_pow₀ hK
  have HQ := mul_le_mul_of_nonneg_right HK hQ
  have HN := mul_nonneg (sq_nonneg K) hN
  have Hcap : S+Q ≤ 89*K^2*(N+Q) := by nlinarith only [HP,HQ,HN,hQ]
  have Hfinal := HS.trans (mul_le_mul_of_nonneg_left Hcap hM)
  convert Hfinal using 1
  dsimp only [M,N,Q,D0,U,W]
  ring

end CriticalCollapse.RrChainD

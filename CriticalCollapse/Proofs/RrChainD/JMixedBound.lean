module

public import CriticalCollapse.Proofs.RrChainD.ScalarHigherJets
public import CriticalCollapse.Proofs.RrChainD.SecondLapseAlgebra

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set Rrx294

/-- STRIP2-CLOSE section 5.2: eliminate the mixed third scalar jet
in the third-lapse transport using the actual differentiated wave equation.
Only the radius, first/second scalar and squared lapse rows enter. -/
theorem strip2J_scalarMixedThirdBound {Λ uIn uEnd wEnd : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hu : uIn < uEnd) (hw : wEnd < 0)
    (hsol : IsDoubleNullSolution 3 Λ (strip2 uIn uEnd wEnd) Ω r φ)
    {p : ℝ × ℝ} (hp : p ∈ strip2 uIn uEnd wEnd)
    {T D0 R2 P1 P2 O C : ℝ}
    (hT : 0 < T) (hD0 : 0 ≤ D0) (hR2 : 0 ≤ R2)
    (hP1 : 0 ≤ P1) (hP2 : 0 ≤ P2) (hO : 0 ≤ O) (hC : 1 ≤ C)
    (hr : 0 < r p) (hRadius : T ≤ C*r p)
    (hRu : |partialU (strip2 uIn uEnd wEnd) r p| ≤ C)
    (hRv : |partialV (strip2 uIn uEnd wEnd) r p| ≤ C*D0)
    (hRvv : |partialV (strip2 uIn uEnd wEnd) (partialV (strip2 uIn uEnd wEnd) r) p| ≤ C*R2)
    (hFu : |partialU (strip2 uIn uEnd wEnd) φ p| ≤ C*T^(-1 : ℝ))
    (hFv : |partialV (strip2 uIn uEnd wEnd) φ p| ≤ C*P1)
    (hFvv : |partialV (strip2 uIn uEnd wEnd) (partialV (strip2 uIn uEnd wEnd) φ) p| ≤ C*P2)
    (hOmega : |Ω p| ≤ C*O) :
    |partialU (strip2 uIn uEnd wEnd)
      (partialV (strip2 uIn uEnd wEnd) (partialV (strip2 uIn uEnd wEnd) φ)) p| ≤
      4*(1+|Λ|)*C^5*(O*P1+T^(-1 : ℝ)*P2+R2*T^(-2 : ℝ)+
        D0*T^(-2 : ℝ)*P1+D0^2*T^(-3 : ℝ)) := by
  let D := strip2 uIn uEnd wEnd
  let U := partialU D
  let V := partialV D
  let A := O*P1
  let B := T^(-1 : ℝ)*P2+R2*T^(-2 : ℝ)+D0*T^(-2 : ℝ)*P1+D0^2*T^(-3 : ℝ)
  let M := 4*(1+|Λ|)*C^5
  have hC0 : 0 ≤ C := by linarith only [hC]
  have hA : 0 ≤ A := mul_nonneg hO hP1
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have t1 : T*T^(-1 : ℝ) = 1 := by rw [Real.rpow_neg_one]; exact mul_inv_cancel₀ hT.ne'
  have t2 : T*T^(-2 : ℝ) = T^(-1 : ℝ) := by
    calc
      _ = T^(1 : ℝ)*T^(-2 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hT]; norm_num
  have t3 : T*T^(-3 : ℝ) = T^(-2 : ℝ) := by
    calc
      _ = T^(1 : ℝ)*T^(-3 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hT]; norm_num
  have C25 : C^2 ≤ C^5 := pow_le_pow_right₀ hC (by norm_num : 2 ≤ (5 : ℕ))
  have C35 : C^3 ≤ C^5 := pow_le_pow_right₀ hC (by norm_num : 3 ≤ (5 : ℕ))
  have c3 : C^3 ≤ 3*C^5 := by linarith only [C35,pow_nonneg hC0 5]
  have mc : 3*C^5 ≤ M := by
    dsimp only [M]
    nlinarith only [pow_nonneg hC0 5,mul_nonneg (abs_nonneg Λ) (pow_nonneg hC0 5)]
  have ma : |Λ|/2*C^2 ≤ M := by
    have H := mul_le_mul_of_nonneg_left C25 (abs_nonneg Λ)
    dsimp only [M]
    nlinarith only [H,pow_nonneg hC0 5,mul_nonneg (abs_nonneg Λ) (pow_nonneg hC0 5)]
  have Huv := strip2G_scalarMixedBound hsol hp hT hD0 hP1 hC0 hr hRadius hRu hRv hFu hFv
  have HE := strip2G_scalarMixedThird hu hw hsol hp
  change 2*r p*U (V (V φ)) p =
    -(Λ/2)*Ω p*r p*V φ p-U r p*V (V φ) p-V (V r) p*U φ p-3*V r p*U (V φ) p at HE
  have Htri : 2*r p*|U (V (V φ)) p| ≤
      |Λ|/2*|Ω p| *r p*|V φ p|+|U r p| *|V (V φ) p|+
      |V (V r) p| *|U φ p|+3*|V r p| *|U (V φ) p| := by
    have H1 := abs_sub (-(Λ/2)*Ω p*r p*V φ p) (U r p*V (V φ) p)
    have H2 := abs_sub (-(Λ/2)*Ω p*r p*V φ p-U r p*V (V φ) p) (V (V r) p*U φ p)
    have H3 := abs_sub (-(Λ/2)*Ω p*r p*V φ p-U r p*V (V φ) p-V (V r) p*U φ p)
      (3*V r p*U (V φ) p)
    rw [← HE] at H3
    simp only [abs_mul,abs_neg,abs_div,abs_of_pos hr,abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (by norm_num : (0 : ℝ) < 3)] at H1 H2 H3
    linarith only [H1,H2,H3]
  have H1 := mul_le_mul hRu hFvv (abs_nonneg _) hC0
  have H2 := mul_le_mul hRvv hFu (abs_nonneg _) (by positivity)
  have H3 := mul_le_mul hRv Huv (abs_nonneg _) (by positivity)
  have HA : |Λ|/2*|Ω p| *r p*|V φ p| ≤ |Λ|/2*C^2*r p*A := by
    have H := mul_le_mul hOmega hFv (abs_nonneg _) (by positivity)
    have H' := mul_le_mul_of_nonneg_left H (show 0 ≤ |Λ|/2*r p by positivity)
    dsimp only [A]
    nlinarith only [H']
  have HB1 : C^2*P2 ≤ C^3*r p*(T^(-1 : ℝ)*P2) := by
    have H := mul_le_mul_of_nonneg_left hRadius (show 0 ≤ C^2*T^(-1 : ℝ)*P2 by positivity)
    have E : C^2*T^(-1 : ℝ)*P2*T = C^2*P2 := by nlinarith only [congrArg (fun x => C^2*P2*x) t1]
    nlinarith only [H,E]
  have HB2 : C^2*R2*T^(-1 : ℝ) ≤ C^3*r p*(R2*T^(-2 : ℝ)) := by
    have H := mul_le_mul_of_nonneg_left hRadius (show 0 ≤ C^2*R2*T^(-2 : ℝ) by positivity)
    have E : C^2*R2*T^(-2 : ℝ)*T = C^2*R2*T^(-1 : ℝ) := by nlinarith only [congrArg (fun x => C^2*R2*x) t2]
    nlinarith only [H,E]
  have HB3 : 3*C^4*D0*T^(-1 : ℝ)*P1 ≤ 3*C^5*r p*(D0*T^(-2 : ℝ)*P1) := by
    have H := mul_le_mul_of_nonneg_left hRadius (show 0 ≤ 3*C^4*D0*T^(-2 : ℝ)*P1 by positivity)
    have E : 3*C^4*D0*T^(-2 : ℝ)*P1*T = 3*C^4*D0*T^(-1 : ℝ)*P1 := by
      nlinarith only [congrArg (fun x => 3*C^4*D0*P1*x) t2]
    nlinarith only [H,E]
  have HB4 : 3*C^4*D0^2*T^(-2 : ℝ) ≤ 3*C^5*r p*(D0^2*T^(-3 : ℝ)) := by
    have H := mul_le_mul_of_nonneg_left hRadius (show 0 ≤ 3*C^4*D0^2*T^(-3 : ℝ) by positivity)
    have E : 3*C^4*D0^2*T^(-3 : ℝ)*T = 3*C^4*D0^2*T^(-2 : ℝ) := by
      nlinarith only [congrArg (fun x => 3*C^4*D0^2*x) t3]
    nlinarith only [H,E]
  have HB1' : C^2*P2 ≤ 3*C^5*r p*(T^(-1 : ℝ)*P2) := by
    have H := mul_le_mul_of_nonneg_right c3 (show 0 ≤ r p*(T^(-1 : ℝ)*P2) by positivity)
    nlinarith only [HB1,H]
  have HB2' : C^2*R2*T^(-1 : ℝ) ≤ 3*C^5*r p*(R2*T^(-2 : ℝ)) := by
    have H := mul_le_mul_of_nonneg_right c3 (show 0 ≤ r p*(R2*T^(-2 : ℝ)) by positivity)
    nlinarith only [HB2,H]
  have HB : C^2*P2+C^2*R2*T^(-1 : ℝ)+3*C^4*D0*(T^(-1 : ℝ)*P1+D0*T^(-2 : ℝ)) ≤
      3*C^5*r p*B := by
    dsimp only [B]
    nlinarith only [HB1',HB2',HB3,HB4]
  have HB' : C^2*P2+C^2*R2*T^(-1 : ℝ)+3*C^4*D0*(T^(-1 : ℝ)*P1+D0*T^(-2 : ℝ)) ≤ M*r p*B := by
    have H := mul_le_mul_of_nonneg_right mc (mul_nonneg hr.le hB)
    nlinarith only [HB,H]
  have HA' : |Λ|/2*|Ω p| *r p*|V φ p| ≤ M*r p*A := by
    have H := mul_le_mul_of_nonneg_right ma (mul_nonneg hr.le hA)
    nlinarith only [HA,H]
  have HS : 2*r p*|U (V (V φ)) p| ≤ M*r p*(A+B) := by
    nlinarith only [Htri,H1,H2,H3,HA',HB']
  have HMbound : |U (V (V φ)) p| ≤ M*(A+B) := by
    apply (mul_le_mul_iff_left₀ (show 0 < 2*r p by positivity)).mp
    nlinarith only [HS,mul_nonneg hM (mul_nonneg hr.le (add_nonneg hA hB))]
  convert HMbound using 1
  dsimp only [M,A,B]
  ring

end CriticalCollapse.RrChainD

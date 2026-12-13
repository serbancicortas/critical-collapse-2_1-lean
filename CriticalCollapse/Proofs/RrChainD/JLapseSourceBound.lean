module

public import CriticalCollapse.Proofs.RrChainD.JMixedBound

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set Rrx294

/-- STRIP2-CLOSE section 5.2: the actual third-lapse integrand is
bounded by the complete G-row majorant. Both mixed scalar jets and the
second squared-lapse jet are derived from the frozen equations. -/
theorem strip2J_thirdLapseSourceBound {Λ uIn uEnd wEnd : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hu : uIn < uEnd) (hw : wEnd < 0)
    (hsol : IsDoubleNullSolution 3 Λ (strip2 uIn uEnd wEnd) Ω r φ)
    {p : ℝ × ℝ} (hp : p ∈ strip2 uIn uEnd wEnd)
    {T D0 R2 P1 P2 P3 O L1 L2 C : ℝ}
    (hT : 0 < T) (hD0 : 0 ≤ D0) (hR2 : 0 ≤ R2)
    (hP1 : 0 ≤ P1) (hP2 : 0 ≤ P2) (hP3 : 0 ≤ P3)
    (hO : 0 ≤ O) (hL2 : 0 ≤ L2) (hC : 1 ≤ C)
    (hr : 0 < r p) (hRadius : T ≤ C*r p)
    (hRu : |partialU (strip2 uIn uEnd wEnd) r p| ≤ C)
    (hRv : |partialV (strip2 uIn uEnd wEnd) r p| ≤ C*D0)
    (hRvv : |partialV (strip2 uIn uEnd wEnd) (partialV (strip2 uIn uEnd wEnd) r) p| ≤ C*R2)
    (hFu : |partialU (strip2 uIn uEnd wEnd) φ p| ≤ C*T^(-1 : ℝ))
    (hFv : |partialV (strip2 uIn uEnd wEnd) φ p| ≤ C*P1)
    (hFvv : |partialV (strip2 uIn uEnd wEnd) (partialV (strip2 uIn uEnd wEnd) φ) p| ≤ C*P2)
    (hFvvv : |partialV (strip2 uIn uEnd wEnd) (partialV (strip2 uIn uEnd wEnd)
      (partialV (strip2 uIn uEnd wEnd) φ)) p| ≤ C*P3)
    (hOmega : |Ω p| ≤ C*O)
    (hLapse1 : |partialV (strip2 uIn uEnd wEnd) (fun q => Real.log (Ω q)) p| ≤ C*L1)
    (hLapse2 : |partialV (strip2 uIn uEnd wEnd)
      (partialV (strip2 uIn uEnd wEnd) (fun q => Real.log (Ω q))) p| ≤ C*L2) :
    let D := strip2 uIn uEnd wEnd
    let U := partialU D
    let V := partialV D
    let lΩ := fun q => Real.log (Ω q)
    |V (V (U (V lΩ))) p| ≤ 4*(1+|Λ|)*C^6*
      ((O*P1+T^(-1 : ℝ)*P2+R2*T^(-2 : ℝ)+D0*T^(-2 : ℝ)*P1+D0^2*T^(-3 : ℝ))*P1+
        (T^(-1 : ℝ)*P1+D0*T^(-2 : ℝ))*P2+T^(-1 : ℝ)*P3+O*(L2+L1^2)) := by
  let D := strip2 uIn uEnd wEnd
  let U := partialU D
  let V := partialV D
  let lΩ := fun q => Real.log (Ω q)
  let Q := T^(-1 : ℝ)*P1+D0*T^(-2 : ℝ)
  let Q3 := O*P1+T^(-1 : ℝ)*P2+R2*T^(-2 : ℝ)+D0*T^(-2 : ℝ)*P1+D0^2*T^(-3 : ℝ)
  let M := 4*(1+|Λ|)*C^6
  have hC0 : 0 ≤ C := by linarith only [hC]
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hQ3 : 0 ≤ Q3 := by dsimp only [Q3]; positivity
  have C26 : C^2 ≤ C^6 := pow_le_pow_right₀ hC (by norm_num : 2 ≤ (6 : ℕ))
  have C36 : C^3 ≤ C^6 := pow_le_pow_right₀ hC (by norm_num : 3 ≤ (6 : ℕ))
  have C46 : C^4 ≤ C^6 := pow_le_pow_right₀ hC (by norm_num : 4 ≤ (6 : ℕ))
  have CM : C^6 ≤ M := by
    dsimp only [M]
    nlinarith only [pow_nonneg hC0 6,mul_nonneg (abs_nonneg Λ) (pow_nonneg hC0 6)]
  have C2M : C^2 ≤ M := C26.trans CM
  have C4M : 2*C^4 ≤ M := by
    dsimp only [M]
    nlinarith only [C46,pow_nonneg hC0 6,mul_nonneg (abs_nonneg Λ) (pow_nonneg hC0 6)]
  have C3M : |Λ| *C^3 ≤ M := by
    have H := mul_le_mul_of_nonneg_left C36 (abs_nonneg Λ)
    dsimp only [M]
    nlinarith only [H,pow_nonneg hC0 6,mul_nonneg (abs_nonneg Λ) (pow_nonneg hC0 6)]
  have HU := strip2G_scalarMixedBound hsol hp hT hD0 hP1 hC0 hr hRadius hRu hRv hFu hFv
  have HUU := strip2J_scalarMixedThirdBound hu hw hsol hp hT hD0 hR2 hP1 hP2 hO hC hr hRadius
    hRu hRv hRvv hFu hFv hFvv hOmega
  have E1 : |U (V (V φ)) p*V φ p| ≤ M*(Q3*P1) := by
    rw [abs_mul]
    have H := mul_le_mul HUU hFv (abs_nonneg _) (by positivity)
    dsimp only [M,Q3]
    nlinarith only [H]
  have E2 : |2*U (V φ) p*V (V φ) p| ≤ M*(Q*P2) := by
    simp only [abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have H := mul_le_mul HU hFvv (abs_nonneg _) (by positivity)
    have HC := mul_le_mul_of_nonneg_right C4M (mul_nonneg hQ hP2)
    dsimp only [Q] at HC ⊢
    nlinarith only [H,HC]
  have E3 : |U φ p*V (V (V φ)) p| ≤ M*(T^(-1 : ℝ)*P3) := by
    rw [abs_mul]
    have H := mul_le_mul hFu hFvvv (abs_nonneg _) (by positivity)
    have HC := mul_le_mul_of_nonneg_right C2M (show 0 ≤ T^(-1 : ℝ)*P3 by positivity)
    nlinarith only [H,HC]
  have Hlsq : (V lΩ p)^2 ≤ C^2*L1^2 := by
    have H := mul_self_le_mul_self (abs_nonneg _) hLapse1
    simpa only [mul_pow,sq_abs,← pow_two] using H
  have HL : |V (V lΩ) p+(V lΩ p)^2| ≤ C^2*(L2+L1^2) := by
    have HC : C ≤ C^2 := by nlinarith only [hC]
    have HC' := mul_le_mul_of_nonneg_right HC hL2
    have HT := abs_add_le (V (V lΩ) p) ((V lΩ p)^2)
    rw [abs_of_nonneg (sq_nonneg (V lΩ p))] at HT
    nlinarith only [HT,Hlsq,hLapse2,HC']
  have E4 : |(Λ/2)*Ω p*(V (V lΩ) p+(V lΩ p)^2)| ≤ M*(O*(L2+L1^2)) := by
    simp only [abs_mul,abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have H := mul_le_mul hOmega HL (abs_nonneg _) (by positivity)
    have HC := mul_le_mul_of_nonneg_right C3M (show 0 ≤ O*(L2+L1^2) by positivity)
    have H' := mul_le_mul_of_nonneg_left H (show 0 ≤ |Λ|/2 by positivity)
    have H0 : 0 ≤ |Λ| *C^3*(O*(L2+L1^2)) := by positivity
    nlinarith only [H',HC,H0]
  have HE := strip2J_lapseSource hu hw hsol hp
  change V (V (U (V lΩ))) p = -(U (V (V φ)) p*V φ p)-2*U (V φ) p*V (V φ) p-
    U φ p*V (V (V φ)) p+(Λ/2)*Ω p*(V (V lΩ) p+(V lΩ p)^2) at HE
  have HT1 := abs_sub (-(U (V (V φ)) p*V φ p)) (2*U (V φ) p*V (V φ) p)
  have HT2 := abs_sub (-(U (V (V φ)) p*V φ p)-2*U (V φ) p*V (V φ) p) (U φ p*V (V (V φ)) p)
  have HT3 := abs_add_le (-(U (V (V φ)) p*V φ p)-2*U (V φ) p*V (V φ) p-U φ p*V (V (V φ)) p)
    ((Λ/2)*Ω p*(V (V lΩ) p+(V lΩ p)^2))
  rw [abs_neg] at HT1
  rw [← HE] at HT3
  change |V (V (U (V lΩ))) p| ≤ M*(Q3*P1+Q*P2+T^(-1 : ℝ)*P3+O*(L2+L1^2))
  nlinarith only [HT1,HT2,HT3,E1,E2,E3,E4]

end CriticalCollapse.RrChainD

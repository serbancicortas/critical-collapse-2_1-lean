module

public import CriticalCollapse.Proofs.RrChainD.ScalarThirdSource
public import CriticalCollapse.Proofs.RrChainD.ScalarSecondSourceBound

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set Rrx294

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.5): the actual
third-scalar source is bounded by the complete seven reduced source
weights. Both mixed scalar jets are eliminated internally; no third
scalar bound is assumed. -/
theorem strip2G_scalarThirdSourceBound {Λ uIn uEnd wEnd : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hu : uIn < uEnd) (hw : wEnd < 0)
    (hsol : IsDoubleNullSolution 3 Λ (strip2 uIn uEnd wEnd) Ω r φ)
    (hrpos : ∀ q ∈ strip2 uIn uEnd wEnd, 0 < r q)
    {p : ℝ × ℝ} (hp : p ∈ strip2 uIn uEnd wEnd) {T D0 R2 R3 P1 P2 O C : ℝ}
    (hT : 0 < T) (hD0 : 0 ≤ D0) (hR2 : 0 ≤ R2) (hR3 : 0 ≤ R3)
    (hP1 : 0 ≤ P1) (hP2 : 0 ≤ P2) (hO : 0 ≤ O) (hC : 1 ≤ C)
    (hRadius : T ≤ C*r p)
    (hRu : |partialU (strip2 uIn uEnd wEnd) r p| ≤ C)
    (hRv : |partialV (strip2 uIn uEnd wEnd) r p| ≤ C*D0)
    (hRvv : |partialV (strip2 uIn uEnd wEnd) (partialV (strip2 uIn uEnd wEnd) r) p| ≤ C*R2)
    (hRvvv : |partialV (strip2 uIn uEnd wEnd) (partialV (strip2 uIn uEnd wEnd) (partialV (strip2 uIn uEnd wEnd) r)) p| ≤ C*R3)
    (hFu : |partialU (strip2 uIn uEnd wEnd) φ p| ≤ C*T^(-1 : ℝ))
    (hFv : |partialV (strip2 uIn uEnd wEnd) φ p| ≤ C*P1)
    (hFvv : |partialV (strip2 uIn uEnd wEnd) (partialV (strip2 uIn uEnd wEnd) φ) p| ≤ C*P2)
    (hOmega : |Ω p| ≤ C*O) :
    let D := strip2 uIn uEnd wEnd
    let U := partialU D
    let V := partialV D
    |V (V (fun q => -(V r q*U φ q)/(2*Real.sqrt (r q)))) p| ≤
      2*(1+|Λ|)*C^9*(R3*T^(-(3 : ℝ)/2)+R2*P1*T^(-(3 : ℝ)/2)+
        D0*O*P1*T^(-(1 : ℝ)/2)+D0*P2*T^(-(3 : ℝ)/2)+D0*R2*T^(-(5 : ℝ)/2)+
        D0^2*P1*T^(-(5 : ℝ)/2)+D0^3*T^(-(7 : ℝ)/2)) := by
  let D := strip2 uIn uEnd wEnd
  let U := partialU D
  let V := partialV D
  let S := Real.sqrt (r p)
  let H := 2*(1+|Λ|)*C^9
  have hC0 : 0 ≤ C := by linarith
  have hS : 0 < S := Real.sqrt_pos.mpr (hrpos p hp)
  have hsi : S⁻¹ ≤ C*T^(-(1 : ℝ)/2) := strip2G_inverseSqrtRadius hT (hrpos p hp) hC hRadius
  have t1 : T^(-1 : ℝ)*T^(-(1 : ℝ)/2) = T^(-(3 : ℝ)/2) := by rw [← Real.rpow_add hT]; norm_num
  have t3 : (T^(-(1 : ℝ)/2))^3 = T^(-(3 : ℝ)/2) := by rw [← Real.rpow_mul_natCast hT.le]; norm_num
  have t5 : (T^(-(1 : ℝ)/2))^5 = T^(-(5 : ℝ)/2) := by rw [← Real.rpow_mul_natCast hT.le]; norm_num
  have t13 : T^(-1 : ℝ)*(T^(-(1 : ℝ)/2))^3 = T^(-(5 : ℝ)/2) := by rw [t3,← Real.rpow_add hT]; norm_num
  have t15 : T^(-1 : ℝ)*(T^(-(1 : ℝ)/2))^5 = T^(-(7 : ℝ)/2) := by rw [t5,← Real.rpow_add hT]; norm_num
  have C3 : C^3 ≤ C^9 := pow_le_pow_right₀ hC (by norm_num : 3 ≤ (9 : ℕ))
  have C4 : C^4 ≤ C^9 := pow_le_pow_right₀ hC (by norm_num : 4 ≤ (9 : ℕ))
  have C6 : C^6 ≤ C^9 := pow_le_pow_right₀ hC (by norm_num : 6 ≤ (9 : ℕ))
  have H1 : |-(V (V (V r)) p*U φ p)/(2*S)| ≤ H*(R3*T^(-(3 : ℝ)/2)) := by
    have HP : |V (V (V r)) p| *|U φ p| *(S⁻¹) ≤ (C*R3)*(C*T^(-1 : ℝ))*(C*T^(-(1 : ℝ)/2)) := by
      gcongr
    have HE : |-(V (V (V r)) p*U φ p)/(2*S)| = (1/2 : ℝ)*(|V (V (V r)) p| *|U φ p| *(S⁻¹)) := by
      simp only [abs_div,abs_mul,abs_neg,abs_of_pos hS]
      norm_num
      ring
    have HM : (1/2 : ℝ)*((C*R3)*(C*T^(-1 : ℝ))*(C*T^(-(1 : ℝ)/2))) = ((1/2 : ℝ)*C^3)*(R3*T^(-(3 : ℝ)/2)) := by
      calc
        _ = ((1/2 : ℝ)*C^3)*(R3)*(T^(-1 : ℝ)*T^(-(1 : ℝ)/2)) := by ring
        _ = _ := by rw [t1]; ring
    have HC : ((1/2 : ℝ)*C^3) ≤ H := by
      dsimp only [H]
      nlinarith only [C3,C4,C6,abs_nonneg Λ,pow_nonneg hC0 9,mul_nonneg (abs_nonneg Λ) (pow_nonneg hC0 9),mul_le_mul_of_nonneg_left C4 (abs_nonneg Λ)]
    rw [HE]
    calc
      _ ≤ (1/2 : ℝ)*((C*R3)*(C*T^(-1 : ℝ))*(C*T^(-(1 : ℝ)/2))) := mul_le_mul_of_nonneg_left HP (by norm_num)
      _ = ((1/2 : ℝ)*C^3)*(R3*T^(-(3 : ℝ)/2)) := HM
      _ ≤ _ := mul_le_mul_of_nonneg_right HC (by positivity)
  have H2 : |V (V r) p*U r p*V φ p/(2*S^3)| ≤ H*(R2*P1*T^(-(3 : ℝ)/2)) := by
    have HP : |V (V r) p| *|U r p| *|V φ p| *(S⁻¹)^3 ≤ (C*R2)*C*(C*P1)*(C*T^(-(1 : ℝ)/2))^3 := by
      gcongr
    have HE : |V (V r) p*U r p*V φ p/(2*S^3)| = (1/2 : ℝ)*(|V (V r) p| *|U r p| *|V φ p| *(S⁻¹)^3) := by
      simp only [abs_div,abs_mul,abs_pow,abs_of_pos hS]
      norm_num
      ring
    have HM : (1/2 : ℝ)*((C*R2)*C*(C*P1)*(C*T^(-(1 : ℝ)/2))^3) = ((1/2 : ℝ)*C^6)*(R2*P1*T^(-(3 : ℝ)/2)) := by
      calc
        _ = ((1/2 : ℝ)*C^6)*(R2*P1)*((T^(-(1 : ℝ)/2))^3) := by ring
        _ = _ := by rw [t3]; ring
    have HC : ((1/2 : ℝ)*C^6) ≤ H := by
      dsimp only [H]
      nlinarith only [C3,C4,C6,abs_nonneg Λ,pow_nonneg hC0 9,mul_nonneg (abs_nonneg Λ) (pow_nonneg hC0 9),mul_le_mul_of_nonneg_left C4 (abs_nonneg Λ)]
    rw [HE]
    calc
      _ ≤ (1/2 : ℝ)*((C*R2)*C*(C*P1)*(C*T^(-(1 : ℝ)/2))^3) := mul_le_mul_of_nonneg_left HP (by norm_num)
      _ = ((1/2 : ℝ)*C^6)*(R2*P1*T^(-(3 : ℝ)/2)) := HM
      _ ≤ _ := mul_le_mul_of_nonneg_right HC (by positivity)
  have H3 : |Λ*V r p*Ω p*V φ p/(8*S)| ≤ H*(D0*O*P1*T^(-(1 : ℝ)/2)) := by
    have HP : |Λ| *|V r p| *|Ω p| *|V φ p| *(S⁻¹) ≤ |Λ| *(C*D0)*(C*O)*(C*P1)*(C*T^(-(1 : ℝ)/2)) := by
      gcongr
    have HE : |Λ*V r p*Ω p*V φ p/(8*S)| = (1/8 : ℝ)*(|Λ| *|V r p| *|Ω p| *|V φ p| *(S⁻¹)) := by
      simp only [abs_div,abs_mul,abs_of_pos hS]
      norm_num
      ring
    have HM : (1/8 : ℝ)*(|Λ| *(C*D0)*(C*O)*(C*P1)*(C*T^(-(1 : ℝ)/2))) = ((1/8 : ℝ)*|Λ| *C^4)*(D0*O*P1*T^(-(1 : ℝ)/2)) := by
      ring
    have HC : ((1/8 : ℝ)*|Λ| *C^4) ≤ H := by
      dsimp only [H]
      nlinarith only [C3,C4,C6,abs_nonneg Λ,pow_nonneg hC0 9,mul_nonneg (abs_nonneg Λ) (pow_nonneg hC0 9),mul_le_mul_of_nonneg_left C4 (abs_nonneg Λ)]
    rw [HE]
    calc
      _ ≤ (1/8 : ℝ)*(|Λ| *(C*D0)*(C*O)*(C*P1)*(C*T^(-(1 : ℝ)/2))) := mul_le_mul_of_nonneg_left HP (by norm_num)
      _ = ((1/8 : ℝ)*|Λ| *C^4)*(D0*O*P1*T^(-(1 : ℝ)/2)) := HM
      _ ≤ _ := mul_le_mul_of_nonneg_right HC (by positivity)
  have H4 : |V r p*U r p*V (V φ) p/(4*S^3)| ≤ H*(D0*P2*T^(-(3 : ℝ)/2)) := by
    have HP : |V r p| *|U r p| *|V (V φ) p| *(S⁻¹)^3 ≤ (C*D0)*C*(C*P2)*(C*T^(-(1 : ℝ)/2))^3 := by
      gcongr
    have HE : |V r p*U r p*V (V φ) p/(4*S^3)| = (1/4 : ℝ)*(|V r p| *|U r p| *|V (V φ) p| *(S⁻¹)^3) := by
      simp only [abs_div,abs_mul,abs_pow,abs_of_pos hS]
      norm_num
      ring
    have HM : (1/4 : ℝ)*((C*D0)*C*(C*P2)*(C*T^(-(1 : ℝ)/2))^3) = ((1/4 : ℝ)*C^6)*(D0*P2*T^(-(3 : ℝ)/2)) := by
      calc
        _ = ((1/4 : ℝ)*C^6)*(D0*P2)*((T^(-(1 : ℝ)/2))^3) := by ring
        _ = _ := by rw [t3]; ring
    have HC : ((1/4 : ℝ)*C^6) ≤ H := by
      dsimp only [H]
      nlinarith only [C3,C4,C6,abs_nonneg Λ,pow_nonneg hC0 9,mul_nonneg (abs_nonneg Λ) (pow_nonneg hC0 9),mul_le_mul_of_nonneg_left C4 (abs_nonneg Λ)]
    rw [HE]
    calc
      _ ≤ (1/4 : ℝ)*((C*D0)*C*(C*P2)*(C*T^(-(1 : ℝ)/2))^3) := mul_le_mul_of_nonneg_left HP (by norm_num)
      _ = ((1/4 : ℝ)*C^6)*(D0*P2*T^(-(3 : ℝ)/2)) := HM
      _ ≤ _ := mul_le_mul_of_nonneg_right HC (by positivity)
  have H5 : |3*V r p*V (V r) p*U φ p/(2*S^3)| ≤ H*(D0*R2*T^(-(5 : ℝ)/2)) := by
    have HP : |V r p| *|V (V r) p| *|U φ p| *(S⁻¹)^3 ≤ (C*D0)*(C*R2)*(C*T^(-1 : ℝ))*(C*T^(-(1 : ℝ)/2))^3 := by
      gcongr
    have HE : |3*V r p*V (V r) p*U φ p/(2*S^3)| = (3/2 : ℝ)*(|V r p| *|V (V r) p| *|U φ p| *(S⁻¹)^3) := by
      simp only [abs_div,abs_mul,abs_pow,abs_of_pos hS]
      norm_num
      ring
    have HM : (3/2 : ℝ)*((C*D0)*(C*R2)*(C*T^(-1 : ℝ))*(C*T^(-(1 : ℝ)/2))^3) = ((3/2 : ℝ)*C^6)*(D0*R2*T^(-(5 : ℝ)/2)) := by
      calc
        _ = ((3/2 : ℝ)*C^6)*(D0*R2)*(T^(-1 : ℝ)*(T^(-(1 : ℝ)/2))^3) := by ring
        _ = _ := by rw [t13]; ring
    have HC : ((3/2 : ℝ)*C^6) ≤ H := by
      dsimp only [H]
      nlinarith only [C3,C4,C6,abs_nonneg Λ,pow_nonneg hC0 9,mul_nonneg (abs_nonneg Λ) (pow_nonneg hC0 9),mul_le_mul_of_nonneg_left C4 (abs_nonneg Λ)]
    rw [HE]
    calc
      _ ≤ (3/2 : ℝ)*((C*D0)*(C*R2)*(C*T^(-1 : ℝ))*(C*T^(-(1 : ℝ)/2))^3) := mul_le_mul_of_nonneg_left HP (by norm_num)
      _ = ((3/2 : ℝ)*C^6)*(D0*R2*T^(-(5 : ℝ)/2)) := HM
      _ ≤ _ := mul_le_mul_of_nonneg_right HC (by positivity)
  have H6 : |5*(V r p)^2*U r p*V φ p/(8*S^5)| ≤ H*(D0^2*P1*T^(-(5 : ℝ)/2)) := by
    have HP : |V r p| ^2*|U r p| *|V φ p| *(S⁻¹)^5 ≤ (C*D0)^2*C*(C*P1)*(C*T^(-(1 : ℝ)/2))^5 := by
      gcongr
    have HE : |5*(V r p)^2*U r p*V φ p/(8*S^5)| = (5/8 : ℝ)*(|V r p| ^2*|U r p| *|V φ p| *(S⁻¹)^5) := by
      simp only [abs_div,abs_mul,abs_pow,abs_of_pos hS]
      norm_num
      ring
    have HM : (5/8 : ℝ)*((C*D0)^2*C*(C*P1)*(C*T^(-(1 : ℝ)/2))^5) = ((5/8 : ℝ)*C^9)*(D0^2*P1*T^(-(5 : ℝ)/2)) := by
      calc
        _ = ((5/8 : ℝ)*C^9)*(D0^2*P1)*((T^(-(1 : ℝ)/2))^5) := by ring
        _ = _ := by rw [t5]; ring
    have HC : ((5/8 : ℝ)*C^9) ≤ H := by
      dsimp only [H]
      nlinarith only [C3,C4,C6,abs_nonneg Λ,pow_nonneg hC0 9,mul_nonneg (abs_nonneg Λ) (pow_nonneg hC0 9),mul_le_mul_of_nonneg_left C4 (abs_nonneg Λ)]
    rw [HE]
    calc
      _ ≤ (5/8 : ℝ)*((C*D0)^2*C*(C*P1)*(C*T^(-(1 : ℝ)/2))^5) := mul_le_mul_of_nonneg_left HP (by norm_num)
      _ = ((5/8 : ℝ)*C^9)*(D0^2*P1*T^(-(5 : ℝ)/2)) := HM
      _ ≤ _ := mul_le_mul_of_nonneg_right HC (by positivity)
  have H7 : |(V r p)^3*U φ p/S^5| ≤ H*(D0^3*T^(-(7 : ℝ)/2)) := by
    have HP : |V r p| ^3*|U φ p| *(S⁻¹)^5 ≤ (C*D0)^3*(C*T^(-1 : ℝ))*(C*T^(-(1 : ℝ)/2))^5 := by
      gcongr
    have HE : |(V r p)^3*U φ p/S^5| = (1 : ℝ)*(|V r p| ^3*|U φ p| *(S⁻¹)^5) := by
      simp only [abs_div,abs_mul,abs_pow,abs_of_pos hS]
      norm_num
      ring
    have HM : (1 : ℝ)*((C*D0)^3*(C*T^(-1 : ℝ))*(C*T^(-(1 : ℝ)/2))^5) = ((1 : ℝ)*C^9)*(D0^3*T^(-(7 : ℝ)/2)) := by
      calc
        _ = ((1 : ℝ)*C^9)*(D0^3)*(T^(-1 : ℝ)*(T^(-(1 : ℝ)/2))^5) := by ring
        _ = _ := by rw [t15]; ring
    have HC : ((1 : ℝ)*C^9) ≤ H := by
      dsimp only [H]
      nlinarith only [C3,C4,C6,abs_nonneg Λ,pow_nonneg hC0 9,mul_nonneg (abs_nonneg Λ) (pow_nonneg hC0 9),mul_le_mul_of_nonneg_left C4 (abs_nonneg Λ)]
    rw [HE]
    calc
      _ ≤ (1 : ℝ)*((C*D0)^3*(C*T^(-1 : ℝ))*(C*T^(-(1 : ℝ)/2))^5) := mul_le_mul_of_nonneg_left HP (by norm_num)
      _ = ((1 : ℝ)*C^9)*(D0^3*T^(-(7 : ℝ)/2)) := HM
      _ ≤ _ := mul_le_mul_of_nonneg_right HC (by positivity)
  have E := strip2G_scalarThirdSourceReduced hu hw hsol hrpos hp
  change V (V (fun q => -(V r q*U φ q)/(2*Real.sqrt (r q)))) p = _ at E
  change |V (V (fun q => -(V r q*U φ q)/(2*Real.sqrt (r q)))) p| ≤ H*(R3*T^(-(3 : ℝ)/2)+R2*P1*T^(-(3 : ℝ)/2)+D0*O*P1*T^(-(1 : ℝ)/2)+
    D0*P2*T^(-(3 : ℝ)/2)+D0*R2*T^(-(5 : ℝ)/2)+D0^2*P1*T^(-(5 : ℝ)/2)+D0^3*T^(-(7 : ℝ)/2))
  rw [E]
  have HT : |-(V (V (V r)) p*U φ p)/(2*S)+V (V r) p*U r p*V φ p/(2*S^3)+Λ*V r p*Ω p*V φ p/(8*S)+V r p*U r p*V (V φ) p/(4*S^3)+3*V r p*V (V r) p*U φ p/(2*S^3)-5*(V r p)^2*U r p*V φ p/(8*S^5)-(V r p)^3*U φ p/S^5| ≤
      |-(V (V (V r)) p*U φ p)/(2*S)| +|V (V r) p*U r p*V φ p/(2*S^3)| +|Λ*V r p*Ω p*V φ p/(8*S)| +|V r p*U r p*V (V φ) p/(4*S^3)| +|3*V r p*V (V r) p*U φ p/(2*S^3)| +|5*(V r p)^2*U r p*V φ p/(8*S^5)| +|(V r p)^3*U φ p/S^5| := by
    grw [abs_sub,abs_sub,abs_add_le,abs_add_le,abs_add_le,abs_add_le]
  dsimp only [S,V,U,D] at HT H1 H2 H3 H4 H5 H6 H7
  have HH := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add H1 H2) H3) H4) H5) H6) H7)
  simp only [neg_mul]
  apply HT.trans
  convert HH using 1
  ring

end CriticalCollapse.RrChainD

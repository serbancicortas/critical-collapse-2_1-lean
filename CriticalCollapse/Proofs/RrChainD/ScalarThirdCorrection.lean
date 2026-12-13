module

public import CriticalCollapse.Proofs.RrChainD.ScalarThirdEndpoint
public import CriticalCollapse.Proofs.RrChainD.ScalarThirdSourceBound

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set Rrx294

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.5): all three
radius corrections in the twice differentiated square-root scalar fit
the complete G4-phi weight with a uniform coefficient. -/
theorem strip2G_scalarThirdCorrectionWeight {T W a m K : ℝ}
    (hT : 0 < T) (hT1 : T ≤ 1) (hW : 0 ≤ W) (hW1 : W ≤ 1)
    (hK : 1 ≤ K) (ha : (3 : ℝ)/4 ≤ a) (hm : 4 ≤ m)
    (hwidth : W^(m/(a+2)) ≤ K*T^((1 : ℝ)/2)) :
    let D := T^(a+2)+W^(2*m-1)
    let R2 := T^(2*a+3)+T^(a+2)*W^(m-1-m/(a+2))+W^(2*m-2)
    let P1 := T^(a+1)+W^(m-1)*T^(-(1 : ℝ)/2)
    let P2 := T^(2*a+2)+W^(m-2)*T^(-(1 : ℝ)/2)
    D*P2*T^(-(1 : ℝ)/2)+R2*P1*T^(-(1 : ℝ)/2)+D^2*P1*T^(-(3 : ℝ)/2) ≤
      40*K^5*(T^(3*a+(7 : ℝ)/2)+W^(m-3)+W^(m-2-m/(a+2))*T^(a+(3 : ℝ)/2)) := by
  let D := T^(a+2)+W^(2*m-1)
  let R2 := T^(2*a+3)+T^(a+2)*W^(m-1-m/(a+2))+W^(2*m-2)
  let R3 := T^(3*a+4)+T^(a+2)*W^(m-2-m/(a+2))+W^(2*m-3)
  let P1 := T^(a+1)+W^(m-1)*T^(-(1 : ℝ)/2)
  let P2 := T^(2*a+2)+W^(m-2)*T^(-(1 : ℝ)/2)
  let G := R3*T^(-(3 : ℝ)/2)+R2*P1*T^(-(3 : ℝ)/2)+D*T^(a-(1 : ℝ)/2)*P1+
    D*P2*T^(-(3 : ℝ)/2)+D*R2*T^(-(5 : ℝ)/2)+D^2*P1*T^(-(5 : ℝ)/2)+D^3*T^(-(7 : ℝ)/2)
  have hq : m/(a+2) ≤ m/2 := div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
  have HE := strip2G_scalarThirdPolynomial (a := a) hT hW hm hq
  change G = _ at HE
  have HP := strip2G_scalarThirdPolynomialEndpoint hT hT1 hW hW1 hK ha hm hwidth
  rw [← HE] at HP
  have HS : R2*P1*T^(-(3 : ℝ)/2)+D*P2*T^(-(3 : ℝ)/2)+D^2*P1*T^(-(5 : ℝ)/2) ≤ G := by
    have N1 : 0 ≤ R3*T^(-(3 : ℝ)/2) := by dsimp [R3]; positivity
    have N2 : 0 ≤ D*T^(a-(1 : ℝ)/2)*P1 := by dsimp [D,P1]; positivity
    have N3 : 0 ≤ D*R2*T^(-(5 : ℝ)/2) := by dsimp [D,R2]; positivity
    have N4 : 0 ≤ D^3*T^(-(7 : ℝ)/2) := by dsimp [D]; positivity
    dsimp only [G]
    linarith only [N1,N2,N3,N4]
  have shift1 (A : ℝ) : T*(A*T^(-(3 : ℝ)/2)) = A*T^(-(1 : ℝ)/2) := by
    calc
      _ = A*(T^(1 : ℝ)*T^(-(3 : ℝ)/2)) := by rw [Real.rpow_one]; ring
      _ = _ := by rw [← Real.rpow_add hT]; norm_num
  have shift2 (A : ℝ) : T*(A*T^(-(5 : ℝ)/2)) = A*T^(-(3 : ℝ)/2) := by
    calc
      _ = A*(T^(1 : ℝ)*T^(-(5 : ℝ)/2)) := by rw [Real.rpow_one]; ring
      _ = _ := by rw [← Real.rpow_add hT]; norm_num
  have H := (mul_le_mul_of_nonneg_left HS hT.le).trans HP
  rw [mul_add,mul_add,shift1,shift1,shift2] at H
  dsimp only
  change D*P2*T^(-(1 : ℝ)/2)+R2*P1*T^(-(1 : ℝ)/2)+D^2*P1*T^(-(3 : ℝ)/2) ≤ _
  linarith only [H]

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.5): the actual
radius correction in the third-scalar jet is controlled by its three
source weights, using the positive-radius comparison alone. -/
theorem strip2G_scalarThirdCorrectionBound {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (_hsol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hrpos : ∀ q ∈ D, 0 < r q) {p : ℝ × ℝ} (hp : p ∈ D)
    {T D0 R2 P1 P2 C : ℝ} (hT : 0 < T) (hC : 1 ≤ C)
    (hD0 : 0 ≤ D0) (hR2 : 0 ≤ R2) (hP1 : 0 ≤ P1) (hP2 : 0 ≤ P2)
    (hRadius : T ≤ C*r p)
    (hRv : |partialV D r p| ≤ C*D0)
    (hRvv : |partialV D (partialV D r) p| ≤ C*R2)
    (hFv : |partialV D φ p| ≤ C*P1)
    (hFvv : |partialV D (partialV D φ) p| ≤ C*P2) :
    let V := partialV D
    let S := Real.sqrt (r p)
    |V r p/S*V (V φ) p+(V (V r) p/(2*S)-(V r p)^2/(4*S^3))*V φ p| ≤
      C^6*(D0*P2*T^(-(1 : ℝ)/2)+R2*P1*T^(-(1 : ℝ)/2)+D0^2*P1*T^(-(3 : ℝ)/2)) := by
  let V := partialV D
  let S := Real.sqrt (r p)
  have hC0 : 0 ≤ C := by linarith
  have hS : 0 < S := Real.sqrt_pos.mpr (hrpos p hp)
  have hsi : S⁻¹ ≤ C*T^(-(1 : ℝ)/2) := strip2G_inverseSqrtRadius hT (hrpos p hp) hC hRadius
  have C3 : C^3 ≤ C^6 := pow_le_pow_right₀ hC (by norm_num : 3 ≤ (6 : ℕ))
  have H1 : |V r p/S*V (V φ) p| ≤ C^6*(D0*P2*T^(-(1 : ℝ)/2)) := by
    have HP : |V r p| *|V (V φ) p| *S⁻¹ ≤ (C*D0)*(C*P2)*(C*T^(-(1 : ℝ)/2)) := by
      gcongr
    have HE : |V r p/S*V (V φ) p| = (1 : ℝ)*(|V r p| *|V (V φ) p| *S⁻¹) := by
      simp only [abs_div,abs_mul,abs_of_pos hS]
      norm_num
      ring
    have HM : (1 : ℝ)*((C*D0)*(C*P2)*(C*T^(-(1 : ℝ)/2))) = ((1 : ℝ)*C^3)*(D0*P2*T^(-(1 : ℝ)/2)) := by
      ring
    have HC : (1 : ℝ)*C^3 ≤ C^6 := by nlinarith only [C3,pow_nonneg hC0 6]
    rw [HE]
    calc
      _ ≤ (1 : ℝ)*((C*D0)*(C*P2)*(C*T^(-(1 : ℝ)/2))) := mul_le_mul_of_nonneg_left HP (by norm_num)
      _ = ((1 : ℝ)*C^3)*(D0*P2*T^(-(1 : ℝ)/2)) := HM
      _ ≤ _ := mul_le_mul_of_nonneg_right HC (by positivity)
  have H2 : |V (V r) p/(2*S)*V φ p| ≤ C^6*(R2*P1*T^(-(1 : ℝ)/2)) := by
    have HP : |V (V r) p| *|V φ p| *S⁻¹ ≤ (C*R2)*(C*P1)*(C*T^(-(1 : ℝ)/2)) := by
      gcongr
    have HE : |V (V r) p/(2*S)*V φ p| = (1/2 : ℝ)*(|V (V r) p| *|V φ p| *S⁻¹) := by
      simp only [abs_div,abs_mul,abs_of_pos hS]
      norm_num
      ring
    have HM : (1/2 : ℝ)*((C*R2)*(C*P1)*(C*T^(-(1 : ℝ)/2))) = ((1/2 : ℝ)*C^3)*(R2*P1*T^(-(1 : ℝ)/2)) := by
      ring
    have HC : (1/2 : ℝ)*C^3 ≤ C^6 := by nlinarith only [C3,pow_nonneg hC0 6]
    rw [HE]
    calc
      _ ≤ (1/2 : ℝ)*((C*R2)*(C*P1)*(C*T^(-(1 : ℝ)/2))) := mul_le_mul_of_nonneg_left HP (by norm_num)
      _ = ((1/2 : ℝ)*C^3)*(R2*P1*T^(-(1 : ℝ)/2)) := HM
      _ ≤ _ := mul_le_mul_of_nonneg_right HC (by positivity)
  have H3 : |(V r p)^2/(4*S^3)*V φ p| ≤ C^6*(D0^2*P1*T^(-(3 : ℝ)/2)) := by
    have HP : |V r p| ^2*|V φ p| *(S⁻¹)^3 ≤ (C*D0)^2*(C*P1)*(C*T^(-(1 : ℝ)/2))^3 := by
      gcongr
    have HE : |(V r p)^2/(4*S^3)*V φ p| = (1/4 : ℝ)*(|V r p| ^2*|V φ p| *(S⁻¹)^3) := by
      simp only [abs_div,abs_mul,abs_pow,abs_of_pos hS]
      norm_num
      ring
    have HM : (1/4 : ℝ)*((C*D0)^2*(C*P1)*(C*T^(-(1 : ℝ)/2))^3) = ((1/4 : ℝ)*C^6)*(D0^2*P1*T^(-(3 : ℝ)/2)) := by
      have t3 : (T^(-(1 : ℝ)/2))^3 = T^(-(3 : ℝ)/2) := by
        rw [← Real.rpow_mul_natCast hT.le]; norm_num
      calc
        _ = ((1/4 : ℝ)*C^6)*(D0^2*P1)*(T^(-(1 : ℝ)/2))^3 := by ring
        _ = _ := by rw [t3]; ring
    have HC : (1/4 : ℝ)*C^6 ≤ C^6 := by nlinarith only [C3,pow_nonneg hC0 6]
    rw [HE]
    calc
      _ ≤ (1/4 : ℝ)*((C*D0)^2*(C*P1)*(C*T^(-(1 : ℝ)/2))^3) := mul_le_mul_of_nonneg_left HP (by norm_num)
      _ = ((1/4 : ℝ)*C^6)*(D0^2*P1*T^(-(3 : ℝ)/2)) := HM
      _ ≤ _ := mul_le_mul_of_nonneg_right HC (by positivity)
  dsimp only
  change |V r p/S*V (V φ) p+(V (V r) p/(2*S)-(V r p)^2/(4*S^3))*V φ p| ≤ _
  rw [show V r p/S*V (V φ) p+(V (V r) p/(2*S)-(V r p)^2/(4*S^3))*V φ p =
    V r p/S*V (V φ) p+V (V r) p/(2*S)*V φ p-(V r p)^2/(4*S^3)*V φ p by ring]
  have HT := (abs_sub (V r p/S*V (V φ) p+V (V r) p/(2*S)*V φ p)
    ((V r p)^2/(4*S^3)*V φ p)).trans (add_le_add (abs_add_le _ _) le_rfl)
  apply HT.trans
  convert add_le_add (add_le_add H1 H2) H3 using 1
  ring

end CriticalCollapse.RrChainD

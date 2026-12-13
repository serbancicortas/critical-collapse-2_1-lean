module

public import CriticalCollapse.Proofs.RrChainD.ScalarHigherJets
public import CriticalCollapse.Proofs.RrChainD.SecondLapseAlgebra

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set Rrx294

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.4): comparison of
positive radius and ingoing time controls the inverse square root, with
a coefficient independent of either cone scale. -/
theorem strip2G_inverseSqrtRadius {U r C : ℝ} (hU : 0 < U) (hr : 0 < r)
    (hC : 1 ≤ C) (hRadius : U ≤ C*r) :
    (Real.sqrt r)⁻¹ ≤ C*U^(-(1 : ℝ)/2) := by
  have hC0 : 0 ≤ C := by linarith
  have hs : Real.sqrt U ≤ C*Real.sqrt r := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt hr.le]
    have H := mul_le_mul_of_nonneg_right (show C ≤ C^2 by nlinarith only [hC]) hr.le
    exact hRadius.trans H
  have huS : 0 < Real.sqrt U := Real.sqrt_pos.mpr hU
  have hrS : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  rw [show -(1 : ℝ)/2 = -((1 : ℝ)/2) by ring,
    Real.rpow_neg hU.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv, ← one_div]
  exact (div_le_div_iff₀ hrS huS).mpr (by simpa only [one_mul] using hs)

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.4): the complete
actual differentiated scalar source is bounded by its three source
weights. Its mixed scalar derivative is derived internally from the
wave equation; no second scalar estimate is assumed. -/
theorem strip2G_scalarSecondSourceBound {Λ uIn uEnd wEnd : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hu : uIn < uEnd) (hw : wEnd < 0)
    (hsol : IsDoubleNullSolution 3 Λ (strip2 uIn uEnd wEnd) Ω r φ)
    (hrpos : ∀ q ∈ strip2 uIn uEnd wEnd, 0 < r q)
    {p : ℝ × ℝ} (hp : p ∈ strip2 uIn uEnd wEnd) {T D0 R2 P1 C : ℝ}
    (hT : 0 < T) (hD0 : 0 ≤ D0) (hR2 : 0 ≤ R2) (hP1 : 0 ≤ P1)
    (hC : 1 ≤ C) (hRadius : T ≤ C*r p)
    (hRu : |partialU (strip2 uIn uEnd wEnd) r p| ≤ C)
    (hRv : |partialV (strip2 uIn uEnd wEnd) r p| ≤ C*D0)
    (hRvv : |partialV (strip2 uIn uEnd wEnd) (partialV (strip2 uIn uEnd wEnd) r) p| ≤ C*R2)
    (hFu : |partialU (strip2 uIn uEnd wEnd) φ p| ≤ C*T^(-1 : ℝ))
    (hFv : |partialV (strip2 uIn uEnd wEnd) φ p| ≤ C*P1) :
    let D := strip2 uIn uEnd wEnd
    let U := partialU D
    let V := partialV D
    |V (fun q => -(V r q*U φ q)/(2*Real.sqrt (r q))) p| ≤
      3*C^6*(R2*T^(-(3 : ℝ)/2)+D0*T^(-(3 : ℝ)/2)*P1+D0^2*T^(-(5 : ℝ)/2)) := by
  let D := strip2 uIn uEnd wEnd
  let U := partialU D
  let V := partialV D
  let S := Real.sqrt (r p)
  let A := R2*T^(-(3 : ℝ)/2)
  let B := D0*T^(-(3 : ℝ)/2)*P1
  let E := D0^2*T^(-(5 : ℝ)/2)
  have hC0 : 0 ≤ C := by linarith
  have hS : 0 < S := Real.sqrt_pos.mpr (hrpos p hp)
  have hsi : S⁻¹ ≤ C*T^(-(1 : ℝ)/2) := strip2G_inverseSqrtRadius hT (hrpos p hp) hC hRadius
  have hmixed := strip2G_scalarMixedBound hsol hp hT hD0 hP1 hC0
    (hrpos p hp) hRadius hRu hRv hFu hFv
  have t1 : T^(-1 : ℝ)*T^(-(1 : ℝ)/2) = T^(-(3 : ℝ)/2) := by
    rw [← Real.rpow_add hT]; norm_num
  have t2 : T^(-2 : ℝ)*T^(-(1 : ℝ)/2) = T^(-(5 : ℝ)/2) := by
    rw [← Real.rpow_add hT]; norm_num
  have t3 : T^(-1 : ℝ)*(T^(-(1 : ℝ)/2))^3 = T^(-(5 : ℝ)/2) := by
    rw [← Real.rpow_mul_natCast hT.le, ← Real.rpow_add hT]; norm_num
  have C3 : C^3 ≤ C^6 := pow_le_pow_right₀ hC (by norm_num : 3 ≤ (6 : ℕ))
  have C5 : C^5 ≤ C^6 := pow_le_pow_right₀ hC (by norm_num : 5 ≤ (6 : ℕ))
  have NA : 0 ≤ A := by dsimp [A]; positivity
  have NB : 0 ≤ B := by dsimp [B]; positivity
  have NE : 0 ≤ E := by dsimp [E]; positivity
  have H1 : |-(V (V r) p*U φ p)/(2*S)| ≤ C^6*A := by
    have H := mul_le_mul (mul_le_mul hRvv hFu (abs_nonneg _) (by positivity)) hsi
      (inv_nonneg.mpr hS.le) (by positivity)
    have HT : |V (V r) p| * |U φ p| * S⁻¹ ≤ C^3*A := by
      calc
        _ ≤ ((C*R2)*(C*T^(-1 : ℝ)))*(C*T^(-(1 : ℝ)/2)) := H
        _ = C^3*R2*(T^(-1 : ℝ)*T^(-(1 : ℝ)/2)) := by ring
        _ = _ := by rw [t1]; dsimp [A]; ring
    have HD : |-(V (V r) p*U φ p)/(2*S)| ≤ |V (V r) p| * |U φ p| * S⁻¹ := by
      simp only [abs_div,abs_neg,abs_mul,abs_of_pos hS,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [div_mul_eq_div_div,div_eq_mul_inv]
      nlinarith only [mul_nonneg (mul_nonneg (abs_nonneg (V (V r) p)) (abs_nonneg (U φ p))) (inv_nonneg.mpr hS.le)]
    exact HD.trans (HT.trans (mul_le_mul_of_nonneg_right C3 NA))
  have H2 : |V r p*U (V φ) p/(2*S)| ≤ C^6*(B+E) := by
    have H := mul_le_mul (mul_le_mul hRv hmixed (abs_nonneg _) (by positivity)) hsi
      (inv_nonneg.mpr hS.le) (by positivity)
    have HT : |V r p| * |U (V φ) p| * S⁻¹ ≤ C^5*(B+E) := by
      calc
        _ ≤ ((C*D0)*(C^3*(T^(-1 : ℝ)*P1+D0*T^(-2 : ℝ))))*(C*T^(-(1 : ℝ)/2)) := H
        _ = C^5*(D0*P1*(T^(-1 : ℝ)*T^(-(1 : ℝ)/2))+D0^2*(T^(-2 : ℝ)*T^(-(1 : ℝ)/2))) := by ring
        _ = _ := by rw [t1,t2]; dsimp [B,E]; ring
    have HD : |V r p*U (V φ) p/(2*S)| ≤ |V r p| * |U (V φ) p| * S⁻¹ := by
      simp only [abs_div,abs_mul,abs_of_pos hS,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [div_mul_eq_div_div,div_eq_mul_inv]
      nlinarith only [mul_nonneg (mul_nonneg (abs_nonneg (V r p)) (abs_nonneg (U (V φ) p))) (inv_nonneg.mpr hS.le)]
    exact HD.trans (HT.trans (mul_le_mul_of_nonneg_right C5 (add_nonneg NB NE)))
  have H3 : |(V r p)^2*U φ p/(4*S^3)| ≤ C^6*E := by
    have hrv2 : (V r p)^2 ≤ C^2*D0^2 := by
      have H := mul_self_le_mul_self (abs_nonneg (V r p)) hRv
      simpa only [mul_pow,sq_abs,← pow_two] using H
    have hsi3 : (S⁻¹)^3 ≤ (C*T^(-(1 : ℝ)/2))^3 :=
      pow_le_pow_left₀ (inv_nonneg.mpr hS.le) hsi 3
    have H := mul_le_mul (mul_le_mul hrv2 hFu (abs_nonneg _) (by positivity)) hsi3
      (by positivity) (by positivity)
    have HT : (V r p)^2*|U φ p| *(S⁻¹)^3 ≤ C^6*E := by
      calc
        _ ≤ (C^2*D0^2*(C*T^(-1 : ℝ)))*(C*T^(-(1 : ℝ)/2))^3 := H
        _ = C^6*D0^2*(T^(-1 : ℝ)*(T^(-(1 : ℝ)/2))^3) := by ring
        _ = _ := by rw [t3]; dsimp [E]; ring
    have HD : |(V r p)^2*U φ p/(4*S^3)| ≤ (V r p)^2*|U φ p| *(S⁻¹)^3 := by
      simp only [abs_div,abs_mul,abs_pow,sq_abs,abs_of_pos hS]
      rw [div_mul_eq_div_div,div_eq_mul_inv,inv_pow]
      nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg (V r p)) (abs_nonneg (U φ p))) (by positivity : 0 ≤ (S^3)⁻¹)]
    exact HD.trans HT
  have HS := strip2G_scalarSecondSource hu hw hsol hrpos hp
  change V (fun q => -(V r q*U φ q)/(2*Real.sqrt (r q))) p =
    -(V (V r) p*U φ p)/(2*S)-V r p*U (V φ) p/(2*S)+(V r p)^2*U φ p/(4*S^3) at HS
  change |V (fun q => -(V r q*U φ q)/(2*Real.sqrt (r q))) p| ≤ 3*C^6*(A+B+E)
  rw [HS]
  have HT := abs_add_le (-(V (V r) p*U φ p)/(2*S)-V r p*U (V φ) p/(2*S)) ((V r p)^2*U φ p/(4*S^3))
  have HT2 := abs_sub (-(V (V r) p*U φ p)/(2*S)) (V r p*U (V φ) p/(2*S))
  change _ ≤ 3*C^6*(A+B+E)
  have HA := mul_nonneg (pow_nonneg hC0 6) NA
  have HB := mul_nonneg (pow_nonneg hC0 6) NB
  have HE := mul_nonneg (pow_nonneg hC0 6) NE
  nlinarith only [H1,H2,H3,HT,HT2,HA,HB,HE]

end CriticalCollapse.RrChainD

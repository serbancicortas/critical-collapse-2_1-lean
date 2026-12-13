module

public import CriticalCollapse.Proofs.RrChainD.ScalarThirdCorrection

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set Rrx294

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.5): the scalar G4
weight multiplied by the square root of time equals exactly the norm
used in its restarted transport, including the mixed width/time term. -/
theorem strip2G_scalarThirdWeightIdentity {T W a m : ℝ} (hT : 0 < T) :
    Real.sqrt T*(T^(3*a+3)+W^(m-3)*T^(-(1 : ℝ)/2)+
      W^(m-2-m/(a+2))*T^(a+1)) =
      T^(3*a+(7 : ℝ)/2)+W^(m-3)+W^(m-2-m/(a+2))*T^(a+(3 : ℝ)/2) := by
  rw [Real.sqrt_eq_rpow,mul_add,mul_add]
  have H1 : T^((1 : ℝ)/2)*T^(3*a+3) = T^(3*a+(7 : ℝ)/2) := by
    rw [← Real.rpow_add hT]; congr 1; ring
  have H2 : T^((1 : ℝ)/2)*T^(-(1 : ℝ)/2) = 1 := by
    rw [← Real.rpow_add hT]; norm_num
  have H3 : T^((1 : ℝ)/2)*T^(a+1) = T^(a+(3 : ℝ)/2) := by
    rw [← Real.rpow_add hT]; congr 1; ring
  calc
    _ = T^((1 : ℝ)/2)*T^(3*a+3)+W^(m-3)*(T^((1 : ℝ)/2)*T^(-(1 : ℝ)/2))+
      W^(m-2-m/(a+2))*(T^((1 : ℝ)/2)*T^(a+1)) := by ring
    _ = _ := by rw [H1,H2,H3]; ring

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.5): the actual
third-scalar radius correction is bounded by the complete square-root
weight at either cone scale, with a coefficient fixed before both. -/
theorem strip2G_scalarThirdCorrection {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hrpos : ∀ q ∈ D, 0 < r q) {p : ℝ × ℝ} (hp : p ∈ D)
    {T W a m K C : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hW : 0 ≤ W) (hW1 : W ≤ 1) (hK : 1 ≤ K) (hC : 1 ≤ C)
    (ha : (3 : ℝ)/4 ≤ a) (hm : 4 ≤ m)
    (hwidth : W^(m/(a+2)) ≤ K*T^((1 : ℝ)/2))
    (hRadius : T ≤ C*r p)
    (hRv : |partialV D r p| ≤ C*(T^(a+2)+W^(2*m-1)))
    (hRvv : |partialV D (partialV D r) p| ≤
      C*(T^(2*a+3)+T^(a+2)*W^(m-1-m/(a+2))+W^(2*m-2)))
    (hFv : |partialV D φ p| ≤ C*(T^(a+1)+W^(m-1)*T^(-(1 : ℝ)/2)))
    (hFvv : |partialV D (partialV D φ) p| ≤ C*(T^(2*a+2)+W^(m-2)*T^(-(1 : ℝ)/2))) :
    let V := partialV D
    let S := Real.sqrt (r p)
    |V r p/S*V (V φ) p+(V (V r) p/(2*S)-(V r p)^2/(4*S^3))*V φ p| ≤
      40*C^6*K^5*(T^(3*a+(7 : ℝ)/2)+W^(m-3)+W^(m-2-m/(a+2))*T^(a+(3 : ℝ)/2)) := by
  have H := strip2G_scalarThirdCorrectionBound hsol hrpos hp hT hC
    (by positivity) (by positivity) (by positivity) (by positivity) hRadius hRv hRvv hFv hFvv
  have HP := strip2G_scalarThirdCorrectionWeight hT hT1 hW hW1 hK ha hm hwidth
  dsimp only at H HP ⊢
  have HH := H.trans (mul_le_mul_of_nonneg_left HP (pow_nonneg (by linarith : 0 ≤ C) 6))
  convert HH using 1
  ring

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.5): the allowed
outgoing third scalar datum and the lower-order rows supply the full
twice differentiated square-root datum. All radius corrections are
derived, and no square-root datum is an additional premise. -/
theorem strip2G_scalarThirdDatum {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hrpos : ∀ q ∈ D, 0 < r q) {p : ℝ × ℝ} (hp : p ∈ D)
    {T W a m K C : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hW : 0 ≤ W) (hW1 : W ≤ 1) (hK : 1 ≤ K) (hC : 1 ≤ C)
    (ha : (3 : ℝ)/4 ≤ a) (hm : 4 ≤ m)
    (hwidth : W^(m/(a+2)) ≤ K*T^((1 : ℝ)/2))
    (hRadius : T ≤ C*r p) (hrsize : r p ≤ C*T)
    (hRv : |partialV D r p| ≤ C*(T^(a+2)+W^(2*m-1)))
    (hRvv : |partialV D (partialV D r) p| ≤
      C*(T^(2*a+3)+T^(a+2)*W^(m-1-m/(a+2))+W^(2*m-2)))
    (hFv : |partialV D φ p| ≤ C*(T^(a+1)+W^(m-1)*T^(-(1 : ℝ)/2)))
    (hFvv : |partialV D (partialV D φ) p| ≤ C*(T^(2*a+2)+W^(m-2)*T^(-(1 : ℝ)/2)))
    (hFvvv : |partialV D (partialV D (partialV D φ)) p| ≤
      C*(T^(3*a+3)+W^(m-3)*T^(-(1 : ℝ)/2)+W^(m-2-m/(a+2))*T^(a+1))) :
    |partialV D (partialV D (fun q => Real.sqrt (r q)*partialV D φ q)) p| ≤
      (C^2+40*C^6*K^5)*(T^(3*a+(7 : ℝ)/2)+W^(m-3)+W^(m-2-m/(a+2))*T^(a+(3 : ℝ)/2)) := by
  let V := partialV D
  let S := Real.sqrt (r p)
  let N := T^(3*a+(7 : ℝ)/2)+W^(m-3)+W^(m-2-m/(a+2))*T^(a+(3 : ℝ)/2)
  have hC0 : 0 ≤ C := by linarith
  have hS : 0 < S := Real.sqrt_pos.mpr (hrpos p hp)
  have hSUp : S ≤ C*Real.sqrt T := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt hT.le]
    exact hrsize.trans (mul_le_mul_of_nonneg_right (by nlinarith only [hC] : C ≤ C^2) hT.le)
  have Hleading : |S*V (V (V φ)) p| ≤ C^2*N := by
    rw [abs_mul,abs_of_pos hS]
    have H := mul_le_mul hSUp hFvvv (abs_nonneg _) (by positivity)
    have HW := strip2G_scalarThirdWeightIdentity (W := W) (a := a) (m := m) hT
    calc
      _ ≤ (C*Real.sqrt T)*(C*(T^(3*a+3)+W^(m-3)*T^(-(1 : ℝ)/2)+W^(m-2-m/(a+2))*T^(a+1))) := H
      _ = C^2*(Real.sqrt T*(T^(3*a+3)+W^(m-3)*T^(-(1 : ℝ)/2)+W^(m-2-m/(a+2))*T^(a+1))) := by ring
      _ = _ := by rw [HW]
  have Hcorr := strip2G_scalarThirdCorrection hsol hrpos hp hT hT1 hW hW1 hK hC ha hm hwidth
    hRadius hRv hRvv hFv hFvv
  have Hjet := strip2G_scalarThirdJet hsol hrpos hp
  change V (V (fun q => Real.sqrt (r q)*V φ q)) p =
    S*V (V (V φ)) p+V r p/S*V (V φ) p+(V (V r) p/(2*S)-(V r p)^2/(4*S^3))*V φ p at Hjet
  change |V (V (fun q => Real.sqrt (r q)*V φ q)) p| ≤ (C^2+40*C^6*K^5)*N
  rw [Hjet]
  have HT : |S*V (V (V φ)) p+V r p/S*V (V φ) p+(V (V r) p/(2*S)-(V r p)^2/(4*S^3))*V φ p| ≤
    |S*V (V (V φ)) p| +|V r p/S*V (V φ) p+(V (V r) p/(2*S)-(V r p)^2/(4*S^3))*V φ p| := by
    rw [add_assoc]
    exact abs_add_le _ _
  dsimp only [V,S,N] at HT Hleading
  dsimp only at Hcorr
  apply HT.trans
  convert add_le_add Hleading Hcorr using 1
  ring

end CriticalCollapse.RrChainD

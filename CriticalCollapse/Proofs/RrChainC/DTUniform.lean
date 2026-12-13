module

public import CriticalCollapse.Proofs.RrChainC.DTEndpoint

@[expose] public section
namespace CriticalCollapse.RrChainC

/-- Graph node STRIP2-DT (STRIP2-CLOSE §3.3 and §4.4): a single
constant for all ten checked products and the second lapse product,
chosen before the cone size, outgoing point and exponent parameters.
The result includes W=0 and every integer n>=4 as a special case. -/
theorem strip2Dt_uniformPowerProducts {K : ℝ} (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T W a m : ℝ},
      0 < T → T ≤ 1 → 0 ≤ W → W ≤ 1 → (3/4 : ℝ) ≤ a → 4 ≤ m →
      W^(m/(a+2)) ≤ K*T^((1 : ℝ)/2) →
      let D := T^(a+2)+W^(2*m-1)
      let P1 := T^(a+1)+W^(m-1)*T^(-(1 : ℝ)/2)
      let R2 := T^(2*a+3)+T^(a+2)*W^(m-1-m/(a+2))+W^(2*m-2)
      let P2 := T^(2*a+2)+W^(m-2)*T^(-(1 : ℝ)/2)
      let R3 := T^(3*a+4)+T^(a+2)*W^(m-2-m/(a+2))+W^(2*m-3)
      let P3 := T^(3*a+3)+W^(m-3)*T^(-(1 : ℝ)/2)+W^(m-2-m/(a+2))*T^(a+1)
      T*P1^2 ≤ C*R2 ∧
      T*P1^3/D ≤ C*P2 ∧
      D*P1^2 ≤ C*R3 ∧
      T*P1*P2 ≤ C*R3 ∧
      T*P1^2*R2/D ≤ C*R3 ∧
      T^2*P1^4/D ≤ C*R3 ∧
      P1^3 ≤ C*P3 ∧
      T*P1^2*P2/D ≤ C*P3 ∧
      T*P1^3*R2/D^2 ≤ C*P3 ∧
      T^2*P1^5/D^2 ≤ C*P3 ∧
      T*P1^2*(T^(a+1)+W^(m-1-m/(a+2)))/D ≤
        C*(T^(2*a+2)+W^(m-2-m/(a+2))) := by
  have hK0 : 0 < K := by linarith only [hK]
  have hK2 : K^2 ≤ K^6 := pow_le_pow_right₀ hK (by norm_num : 2 ≤ (6 : ℕ))
  have hK4 : K^4 ≤ K^6 := pow_le_pow_right₀ hK (by norm_num : 4 ≤ (6 : ℕ))
  refine ⟨24*K^6,by positivity,?_⟩
  intro T W a m hT hT1 hW hW1 ha hm hwidth
  have H := strip2Dt_powerProducts_closed hK hT hT1 hW hW1 ha hm hwidth
  obtain ⟨H1,H2,H3,H4,H5,H6,H7,H8,H9,H10,H11⟩ := H
  have C2_2 : 2*K^2 ≤ 24*K^6 := by
    have hp : 0 ≤ K^6 := by positivity
    linarith only [hK2,hp]
  have C4_4 : 4*K^4 ≤ 24*K^6 := by
    have hp : 0 ≤ K^6 := by positivity
    linarith only [hK4,hp]
  have C6_4 : 6*K^4 ≤ 24*K^6 := by
    have hp : 0 ≤ K^6 := by positivity
    linarith only [hK4,hp]
  have C2_4 : 2*K^4 ≤ 24*K^6 := by
    have hp : 0 ≤ K^6 := by positivity
    linarith only [hK4,hp]
  have C16_4 : 16*K^4 ≤ 24*K^6 := by
    have hp : 0 ≤ K^6 := by positivity
    linarith only [hK4,hp]
  have C4_6 : 4*K^6 ≤ 24*K^6 := by
    have hp : 0 ≤ K^6 := by positivity
    linarith only [hp]
  have C6_6 : 6*K^6 ≤ 24*K^6 := by
    have hp : 0 ≤ K^6 := by positivity
    linarith only [hp]
  have C20_6 : 20*K^6 ≤ 24*K^6 := by
    have hp : 0 ≤ K^6 := by positivity
    linarith only [hp]
  have C24_6 : 24*K^6 ≤ 24*K^6 := by
    have hp : 0 ≤ K^6 := by positivity
    linarith only [hp]
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact H1.trans (mul_le_mul_of_nonneg_right C2_2 (by positivity))
  · exact H2.trans (mul_le_mul_of_nonneg_right C4_4 (by positivity))
  · exact H3.trans (mul_le_mul_of_nonneg_right C6_4 (by positivity))
  · exact H4.trans (mul_le_mul_of_nonneg_right C2_4 (by positivity))
  · exact H5.trans (mul_le_mul_of_nonneg_right C6_4 (by positivity))
  · exact H6.trans (mul_le_mul_of_nonneg_right C16_4 (by positivity))
  · exact H7.trans (mul_le_mul_of_nonneg_right C4_6 (by positivity))
  · exact H8.trans (mul_le_mul_of_nonneg_right C6_6 (by positivity))
  · exact H9.trans (mul_le_mul_of_nonneg_right C20_6 (by positivity))
  · exact H10.trans (mul_le_mul_of_nonneg_right C24_6 (by positivity))
  · exact H11.trans (mul_le_mul_of_nonneg_right C6_4 (by positivity))

end CriticalCollapse.RrChainC

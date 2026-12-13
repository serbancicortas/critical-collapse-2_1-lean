module

public import CriticalCollapse.Proofs.RrChainC.DTPowers

@[expose] public section
namespace CriticalCollapse.RrChainC

/-- STRIP2-CLOSE §3.3: the ten products and second lapse product at the
closed outgoing endpoint, where all positive outgoing power weights vanish. -/
private theorem zeroProducts {K T x : ℝ} (hK : 1 ≤ K) (hT : 0 < T) (hx : 0 < x) :
    T*x^2 ≤ 2*K^2*(T*x^2) ∧
    T*x^3/(T*x) ≤ 4*K^4*x^2 ∧
    (T*x)*x^2 ≤ 6*K^4*(T*x^3) ∧
    T*x*x^2 ≤ 2*K^4*(T*x^3) ∧
    T*x^2*(T*x^2)/(T*x) ≤ 6*K^4*(T*x^3) ∧
    T^2*x^4/(T*x) ≤ 16*K^4*(T*x^3) ∧
    x^3 ≤ 4*K^6*x^3 ∧
    T*x^2*x^2/(T*x) ≤ 6*K^6*x^3 ∧
    T*x^3*(T*x^2)/(T*x)^2 ≤ 20*K^6*x^3 ∧
    T^2*x^5/(T*x)^2 ≤ 24*K^6*x^3 ∧
    T*x^2*x/(T*x) ≤ 6*K^4*x^2 := by
  have hK2 : 1 ≤ K^2 := one_le_pow₀ hK
  have hK4 : 1 ≤ K^4 := one_le_pow₀ hK
  have hK6 : 1 ≤ K^6 := one_le_pow₀ hK
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact le_mul_of_one_le_left (by positivity : 0 ≤ T*x^2)
      (by linarith only [hK2] : 1 ≤ 2*K^2)
  · convert le_mul_of_one_le_left (by positivity : 0 ≤ x^2)
      (by linarith only [hK4] : 1 ≤ 4*K^4) using 1; field_simp
  · convert le_mul_of_one_le_left (by positivity : 0 ≤ T*x^3)
      (by linarith only [hK4] : 1 ≤ 6*K^4) using 1; field_simp
  · convert le_mul_of_one_le_left (by positivity : 0 ≤ T*x^3)
      (by linarith only [hK4] : 1 ≤ 2*K^4) using 1; field_simp
  · convert le_mul_of_one_le_left (by positivity : 0 ≤ T*x^3)
      (by linarith only [hK4] : 1 ≤ 6*K^4) using 1; field_simp
  · convert le_mul_of_one_le_left (by positivity : 0 ≤ T*x^3)
      (by linarith only [hK4] : 1 ≤ 16*K^4) using 1; field_simp
  · exact le_mul_of_one_le_left (by positivity : 0 ≤ x^3)
      (by linarith only [hK6] : 1 ≤ 4*K^6)
  · convert le_mul_of_one_le_left (by positivity : 0 ≤ x^3)
      (by linarith only [hK6] : 1 ≤ 6*K^6) using 1; field_simp
  · convert le_mul_of_one_le_left (by positivity : 0 ≤ x^3)
      (by linarith only [hK6] : 1 ≤ 20*K^6) using 1; field_simp
  · convert le_mul_of_one_le_left (by positivity : 0 ≤ x^3)
      (by linarith only [hK6] : 1 ≤ 24*K^6) using 1; field_simp
  · convert le_mul_of_one_le_left (by positivity : 0 ≤ x^2)
      (by linarith only [hK4] : 1 ≤ 6*K^4) using 1; field_simp

/-- Graph node STRIP2-DT (STRIP2-CLOSE §3.3 and §4.4): all ten source
products and the second lapse quotient on the full closed outgoing interval,
including W=0. The source background has a>=3/4 and m=n>=4. -/
theorem strip2Dt_powerProducts_closed {K T W a m : ℝ}
    (hK : 1 ≤ K) (hT : 0 < T) (hT1 : T ≤ 1)
    (hW : 0 ≤ W) (hW1 : W ≤ 1) (ha : (3/4 : ℝ) ≤ a) (hm : 4 ≤ m)
    (hwidth : W^(m/(a+2)) ≤ K*T^((1 : ℝ)/2)) :
    let D := T^(a+2)+W^(2*m-1)
    let P1 := T^(a+1)+W^(m-1)*T^(-(1 : ℝ)/2)
    let R2 := T^(2*a+3)+T^(a+2)*W^(m-1-m/(a+2))+W^(2*m-2)
    let P2 := T^(2*a+2)+W^(m-2)*T^(-(1 : ℝ)/2)
    let R3 := T^(3*a+4)+T^(a+2)*W^(m-2-m/(a+2))+W^(2*m-3)
    let P3 := T^(3*a+3)+W^(m-3)*T^(-(1 : ℝ)/2)+W^(m-2-m/(a+2))*T^(a+1)
    T*P1^2 ≤ 2*K^2*R2 ∧
    T*P1^3/D ≤ 4*K^4*P2 ∧
    D*P1^2 ≤ 6*K^4*R3 ∧
    T*P1*P2 ≤ 2*K^4*R3 ∧
    T*P1^2*R2/D ≤ 6*K^4*R3 ∧
    T^2*P1^4/D ≤ 16*K^4*R3 ∧
    P1^3 ≤ 4*K^6*P3 ∧
    T*P1^2*P2/D ≤ 6*K^6*P3 ∧
    T*P1^3*R2/D^2 ≤ 20*K^6*P3 ∧
    T^2*P1^5/D^2 ≤ 24*K^6*P3 ∧
    T*P1^2*(T^(a+1)+W^(m-1-m/(a+2)))/D ≤
      6*K^4*(T^(2*a+2)+W^(m-2-m/(a+2))) := by
  rcases eq_or_lt_of_le hW with hW0 | hWpos
  · subst W
    have hq : m/(a+2) < m-2 := by
      rw [div_lt_iff₀ (by linarith : 0 < a+2)]
      have hp := mul_nonneg (by linarith : 0 ≤ m-4) (by linarith : 0 ≤ a+1)
      nlinarith only [hp,ha]
    have hz1 : m-1-m/(a+2) ≠ 0 := by linarith
    have hz2 : m-2-m/(a+2) ≠ 0 := by linarith
    dsimp only
    simp only [Real.zero_rpow (by linarith : 2*m-1 ≠ 0),
      Real.zero_rpow (by linarith : m-1 ≠ 0),
      Real.zero_rpow (by linarith : 2*m-2 ≠ 0),
      Real.zero_rpow (by linarith : m-2 ≠ 0),
      Real.zero_rpow (by linarith : 2*m-3 ≠ 0),
      Real.zero_rpow (by linarith : m-3 ≠ 0),
      Real.zero_rpow hz1,Real.zero_rpow hz2,zero_mul,mul_zero,add_zero]
    let x := T^(a+1)
    have hx : 0 < x := Real.rpow_pos_of_pos hT _
    have hp : ∀ k : ℕ, T*x^k = T^((a+1)*k+1) := by
      intro k
      dsimp [x]
      rw [← Real.rpow_mul_natCast hT.le]
      conv_lhs => lhs; rw [← Real.rpow_one T]
      rw [← Real.rpow_add hT]
      congr 1
      ring
    have hTx : T*x = T^(a+2) := by
      convert hp 1 using 1; congr 1; norm_num; ring
    have hTx2 : T*x^2 = T^(2*a+3) := by
      convert hp 2 using 1; congr 1; norm_num; ring
    have hTx3 : T*x^3 = T^(3*a+4) := by
      convert hp 3 using 1; congr 1; norm_num; ring
    have hx2 : x^2 = T^(2*a+2) := by
      dsimp [x]
      rw [← Real.rpow_mul_natCast hT.le]
      congr 1
      ring
    have hx3 : x^3 = T^(3*a+3) := by
      dsimp [x]
      rw [← Real.rpow_mul_natCast hT.le]
      congr 1
      ring
    have H := zeroProducts hK hT hx
    rw [hTx2,hTx3,hTx,hx2,hx3] at H
    dsimp only [x] at H hTx hTx2 hTx3 hx2 hx3
    rw [hTx2,hTx3,hTx,hx2,hx3]
    exact H
  · exact strip2Dt_powerProducts hK hT hT1 hWpos hW1 (by linarith) hm hwidth

end CriticalCollapse.RrChainC

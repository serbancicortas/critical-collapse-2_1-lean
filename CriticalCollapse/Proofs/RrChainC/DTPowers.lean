module

public import CriticalCollapse.Proofs.RrChainC.DTRescaling

@[expose] public section
namespace CriticalCollapse.RrChainC

/-- STRIP2-CLOSE §3.3, L.178-L.184: normalize a repeated T weight. -/
private theorem mulPower {T : ℝ} (hT : 0 < T) (p : ℝ) (k : ℕ) :
    T*(T^p)^k = T^(p*k+1) := by
  rw [← Real.rpow_mul_natCast hT.le]
  conv_lhs => lhs; rw [← Real.rpow_one T]
  rw [← Real.rpow_add hT]
  congr 1
  ring

/-- STRIP2-CLOSE §3.3, L.178-L.184: normalize a divided outgoing weight. -/
private theorem divPower {W : ℝ} (hW : 0 < W) (p : ℝ) (k : ℕ) :
    W^p/W^k = W^(p-k) := by
  rw [← Real.rpow_natCast,← Real.rpow_sub hW]

/-- Graph node STRIP2-DT (STRIP2-CLOSE §3.1–3.3 and §4.4): every
checked product, including the second lapse quotient, for the literal
source power weights. The width coefficient K is fixed before T, and no
integer enumeration or estimate of the isolated gamma quotient is used. -/
theorem strip2Dt_powerProducts {K T W a m : ℝ}
    (hK : 1 ≤ K) (hT : 0 < T) (hT1 : T ≤ 1)
    (hW : 0 < W) (hW1 : W ≤ 1) (ha : 0 ≤ a) (hm : 4 ≤ m)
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
  let x := T^(a+1)
  let y := W^(m-1)*T^(-(1 : ℝ)/2)
  let z := W^(m-1-m/(a+2))
  have hx : 0 < x := Real.rpow_pos_of_pos hT _
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hz : 0 ≤ z := Real.rpow_nonneg hW.le _
  have hx1 : x ≤ 1 := Real.rpow_le_one hT.le hT1 (by linarith)
  have hxW : x*W ≤ 1 := by
    calc
      _ ≤ 1*1 := mul_le_mul hx1 hW1 hW.le (by norm_num)
      _ = 1 := by ring
  have hzW : z*W ≤ 1 := by
    have heq : z*W = W^(m-m/(a+2)) := by
      dsimp [z]
      conv_lhs => rhs; rw [← Real.rpow_one W]
      rw [← Real.rpow_add hW]
      congr 1
      ring
    rw [heq]
    apply Real.rpow_le_one hW.le hW1
    have hq : m/(a+2) ≤ m := (div_le_self (by linarith : 0 ≤ m) (by linarith))
    linarith
  have hyz : y ≤ K*z := by
    have heq : y = z*W^(m/(a+2))*T^(-(1 : ℝ)/2) := by
      dsimp [y,z]
      rw [← Real.rpow_add hW]
      congr 2
      ring
    rw [heq]
    calc
      _ ≤ z*(K*T^((1 : ℝ)/2))*T^(-(1 : ℝ)/2) := by gcongr
      _ = K*z := by
        have he : T^((1 : ℝ)/2)*T^(-(1 : ℝ)/2) = 1 := by
          rw [← Real.rpow_add hT]; norm_num
        calc
          _ = K*z*(T^((1 : ℝ)/2)*T^(-(1 : ℝ)/2)) := by ring
          _ = _ := by rw [he]; ring
  have hTx : T*x = T^(a+2) := by
    dsimp [x]
    conv_lhs => lhs; rw [← Real.rpow_one T]
    rw [← Real.rpow_add hT]
    congr 1
    ring
  have hTy : T*y^2 = W^(2*m-2) := by
    dsimp [y]
    rw [mul_pow]
    calc
      _ = W^((m-1)*2)*(T*(T^(-(1 : ℝ)/2))^2) := by
        rw [← Real.rpow_mul_natCast hW.le]
        ring
      _ = W^(2*m-2) := by
        rw [mulPower hT]
        norm_num
        congr 1
        ring
  have hDy : T*y^2*W = W^(2*m-1) := by
    rw [hTy]
    conv_lhs => rhs; rw [← Real.rpow_one W]
    rw [← Real.rpow_add hW]
    congr 1
    ring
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
  have hTx2 : T*x^2 = T^(2*a+3) := by
    dsimp [x]
    rw [mulPower hT]
    congr 1
    ring
  have hTx3 : T*x^3 = T^(3*a+4) := by
    dsimp [x]
    rw [mulPower hT]
    congr 1
    ring
  have hy1 : y/W = W^(m-2)*T^(-(1 : ℝ)/2) := by
    dsimp [y]
    rw [mul_div_right_comm,← Real.rpow_sub_one hW.ne']
    congr 2
    ring
  have hy2 : y/W^2 = W^(m-3)*T^(-(1 : ℝ)/2) := by
    dsimp [y]
    rw [mul_div_right_comm,divPower hW]
    congr 2
    ring
  have hz1 : z/W = W^(m-2-m/(a+2)) := by
    dsimp [z]
    rw [← Real.rpow_sub_one hW.ne']
    congr 1
    ring
  have hTy1 : T*y^2/W = W^(2*m-3) := by
    rw [hTy,← Real.rpow_sub_one hW.ne']
    congr 1
    ring
  have H := strip2Dt_productsWithWidth hK hT hW hx hy hxW hyz hzW hz
  dsimp only at H ⊢
  have hR2 : T*x^2+T*x*z+T*y^2 =
      T^(2*a+3)+T^(a+2)*W^(m-1-m/(a+2))+W^(2*m-2) := by rw [hTx2,hTx,hTy]
  have hR3 : T*x^3+T*x*z/W+T*y^2/W =
      T^(3*a+4)+T^(a+2)*W^(m-2-m/(a+2))+W^(2*m-3) := by
    rw [hTx3,hTy1,mul_div_assoc,hz1,hTx]
  have hP3 : x^3+y/W^2+x*z/W =
      T^(3*a+3)+W^(m-3)*T^(-(1 : ℝ)/2)+W^(m-2-m/(a+2))*T^(a+1) := by
    rw [hx3,hy2,mul_div_assoc,hz1,mul_comm x]
  rw [hR2,hR3,hP3,hDy,hTx,hx2,hy1,hz1] at H
  exact H

end CriticalCollapse.RrChainC

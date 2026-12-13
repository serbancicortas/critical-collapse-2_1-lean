module

public import CriticalCollapse.Proofs.RrChainD.JDataScales
public import CriticalCollapse.Proofs.RrChainD.JDataTransition

@[expose] public section
namespace CriticalCollapse.RrChainD

/-- STRIP2-J (STRIP2-CLOSE section 5.2): the five outgoing data
products with the literal source weights and the exact loss
T^(-1/(4*m-2)), for every m>=4. The smallness condition is the
dimensionless outgoing width, rather than an isolated quotient bound. -/
theorem strip2J_dataPowerProducts {T W a m : ℝ}
    (hT : 0 < T) (hT1 : T ≤ 1) (hW : 0 < W) (hW1 : W ≤ 1)
    (ha : (3/4 : ℝ) ≤ a) (hm : 4 ≤ m)
    (hsmall : W^m*T^(-(1 : ℝ)/2) ≤ 1) :
    let D := T^(a+2)+W^(2*m-1)
    let P1 := T^(a+1)+W^(m-1)*T^(-(1 : ℝ)/2)
    let P2 := T^(2*a+2)+W^(m-2)*T^(-(1 : ℝ)/2)
    let R2 := T^(2*a+3)+T^(a+2)*W^(m-1-m/(a+2))+W^(2*m-2)
    let L1 := T^(a+1)+W^(m-1-m/(a+2))
    let L2 := T^(2*a+2)+W^(m-2-m/(a+2))
    let Q := T^(-(1/(4*m-2)))*
      (T^(3*a+3)+W^(m-2-m/(a+2))+W^(m-3)*T^(-(1 : ℝ)/2))
    P1^2*L1 ≤ 24*Q ∧ T*P1*P2*L1/D ≤ 24*Q ∧
    T*P1^2*R2*L1/D^2 ≤ 24*Q ∧ T*P1^2*L2/D ≤ 24*Q ∧
    T^2*P1^4*L1/D^2 ≤ 24*Q := by
  let x := T^(a+1)
  let y := W^(m-1)*T^(-(1 : ℝ)/2)
  let z := W^(m-1-m/(a+2))
  have hx : 0 < x := Real.rpow_pos_of_pos hT _
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hx1 : x ≤ 1 := Real.rpow_le_one hT.le hT1 (by linarith only [ha])
  have hxW : x*W ≤ 1 := by
    exact (mul_le_mul hx1 hW1 hW.le (by norm_num)).trans_eq (one_mul _)
  have hyW : y*W = W^m*T^(-(1 : ℝ)/2) := by
    dsimp [y]
    calc
      _ = (W^(m-1)*W)*T^(-(1 : ℝ)/2) := by ring
      _ = _ := by
        congr 1
        conv_lhs => rhs; rw [← Real.rpow_one W]
        rw [← Real.rpow_add hW]
        congr 1
        ring
  have hzW : z*W = W^(m-m/(a+2)) := by
    dsimp [z]
    conv_lhs => rhs; rw [← Real.rpow_one W]
    rw [← Real.rpow_add hW]
    congr 1
    ring
  have hz1 : z*W ≤ 1 := by
    rw [hzW]
    apply Real.rpow_le_one hW.le hW1
    have H := div_le_self (by linarith only [hm] : 0 ≤ m)
      (by linarith only [ha] : 1 ≤ a+2)
    linarith only [H]
  have hTx : T*x = T^(a+2) := by
    dsimp [x]
    conv_lhs => lhs; rw [← Real.rpow_one T]
    rw [← Real.rpow_add hT]
    congr 1
    ring
  have hTy : T*y^2 = W^(2*m-2) := by
    dsimp [y]
    rw [mul_pow,← Real.rpow_mul_natCast hW.le,← Real.rpow_mul_natCast hT.le]
    norm_num only [Nat.cast_ofNat]
    rw [Real.rpow_neg_one]
    field_simp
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
    rw [hx2]
    conv_lhs => lhs; rw [← Real.rpow_one T]
    rw [← Real.rpow_add hT]
    congr 1
    ring
  have hy1 : y/W = W^(m-2)*T^(-(1 : ℝ)/2) := by
    dsimp [y]
    rw [mul_div_right_comm,← Real.rpow_sub_one hW.ne']
    congr 2
    ring
  have hy2 : y/W^2 = W^(m-3)*T^(-(1 : ℝ)/2) := by
    dsimp [y]
    rw [mul_div_right_comm,← Real.rpow_natCast,← Real.rpow_sub hW]
    congr 2
    norm_num
    ring
  have hzdiv : z/W = W^(m-2-m/(a+2)) := by
    dsimp [z]
    rw [← Real.rpow_sub_one hW.ne']
    congr 1
    ring
  have hloss : 1 ≤ T^(-(1/(4*m-2))) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hT hT1
      (neg_nonpos.mpr (le_of_lt (one_div_pos.mpr (by linarith only [hm]))))
  have H := strip2J_dataProductsOfScales hT hW hx hx1 hy hz hxW
    (hyW.symm ▸ hsmall) hz1
    hloss
    (by rw [hDy,hTx,hzW,hyW]; exact strip2J_dataTransition hT hW (by linarith only [ha]) hm)
  have hR2 : T*x^2+T*x*z+T*y^2 =
      T^(2*a+3)+T^(a+2)*W^(m-1-m/(a+2))+W^(2*m-2) := by rw [hTx2,hTx,hTy]
  dsimp only at H ⊢
  rw [hR2,hDy,hTx,hx2,hx3,hy1,hy2,hzdiv] at H
  simpa only [mul_assoc] using H

/-- STRIP2-CLOSE section 5.2: all five products at the closed zero edge. -/
private theorem zeroDataProducts {T x loss : ℝ} (hT : 0 < T)
    (hx : 0 < x) (hloss : 1 ≤ loss) :
    x^2*x ≤ 24*loss*x^3 ∧ T*x*x^2*x/(T*x) ≤ 24*loss*x^3 ∧
    T*x^2*(T*x^2)*x/(T*x)^2 ≤ 24*loss*x^3 ∧
    T*x^2*x^2/(T*x) ≤ 24*loss*x^3 ∧
    T^2*x^4*x/(T*x)^2 ≤ 24*loss*x^3 := by
  have liftBound {b : ℝ} (hb : b = x^3) : b ≤ 24*loss*x^3 := by
    rw [hb]
    exact le_mul_of_one_le_left (by positivity) (by linarith only [hloss])
  refine ⟨liftBound ?_,liftBound ?_,liftBound ?_,liftBound ?_,liftBound ?_⟩
  all_goals field_simp

/-- STRIP2-J data products (STRIP2-CLOSE section 5.2): the same
five estimates include the closed outgoing edge W=0. All outgoing
exponents vanish continuously there and no denominator is discarded. -/
theorem strip2J_dataPowerProducts_closed {T W a m : ℝ}
    (hT : 0 < T) (hT1 : T ≤ 1) (hW : 0 ≤ W) (hW1 : W ≤ 1)
    (ha : (3/4 : ℝ) ≤ a) (hm : 4 ≤ m)
    (hsmall : W^m*T^(-(1 : ℝ)/2) ≤ 1) :
    let D := T^(a+2)+W^(2*m-1)
    let P1 := T^(a+1)+W^(m-1)*T^(-(1 : ℝ)/2)
    let P2 := T^(2*a+2)+W^(m-2)*T^(-(1 : ℝ)/2)
    let R2 := T^(2*a+3)+T^(a+2)*W^(m-1-m/(a+2))+W^(2*m-2)
    let L1 := T^(a+1)+W^(m-1-m/(a+2))
    let L2 := T^(2*a+2)+W^(m-2-m/(a+2))
    let Q := T^(-(1/(4*m-2)))*
      (T^(3*a+3)+W^(m-2-m/(a+2))+W^(m-3)*T^(-(1 : ℝ)/2))
    P1^2*L1 ≤ 24*Q ∧ T*P1*P2*L1/D ≤ 24*Q ∧
    T*P1^2*R2*L1/D^2 ≤ 24*Q ∧ T*P1^2*L2/D ≤ 24*Q ∧
    T^2*P1^4*L1/D^2 ≤ 24*Q := by
  rcases eq_or_lt_of_le hW with hW0 | hWpos
  · subst W
    have hq : m/(a+2) < m-2 := by
      rw [div_lt_iff₀ (by linarith only [ha] : 0 < a+2)]
      have H := mul_nonneg (by linarith only [hm] : 0 ≤ m-4)
        (by linarith only [ha] : 0 ≤ a+1)
      nlinarith only [H,ha]
    dsimp only
    simp only [Real.zero_rpow (by linarith only [hm] : 2*m-1 ≠ 0),
      Real.zero_rpow (by linarith only [hm] : m-1 ≠ 0),
      Real.zero_rpow (by linarith only [hm] : m-2 ≠ 0),
      Real.zero_rpow (by linarith only [hm] : m-3 ≠ 0),
      Real.zero_rpow (by linarith only [hm] : 2*m-2 ≠ 0),
      Real.zero_rpow (by linarith only [hq] : m-1-m/(a+2) ≠ 0),
      Real.zero_rpow (by linarith only [hq] : m-2-m/(a+2) ≠ 0),
      zero_mul,mul_zero,add_zero]
    let x := T^(a+1)
    have hx : 0 < x := Real.rpow_pos_of_pos hT _
    have hx2 : x^2 = T^(2*a+2) := by
      dsimp [x]; rw [← Real.rpow_mul_natCast hT.le]; congr 1; ring
    have hx3 : x^3 = T^(3*a+3) := by
      dsimp [x]; rw [← Real.rpow_mul_natCast hT.le]; congr 1; ring
    have hTx : T*x = T^(a+2) := by
      dsimp [x]
      conv_lhs => lhs; rw [← Real.rpow_one T]
      rw [← Real.rpow_add hT]; congr 1; ring
    have hTx2 : T*x^2 = T^(2*a+3) := by
      rw [hx2]
      conv_lhs => lhs; rw [← Real.rpow_one T]
      rw [← Real.rpow_add hT]; congr 1; ring
    have hloss : 1 ≤ T^(-(1/(4*m-2))) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hT hT1
        (neg_nonpos.mpr (le_of_lt (one_div_pos.mpr (by linarith only [hm]))))
    have H := zeroDataProducts hT hx hloss
    rw [hTx2,hTx,hx2,hx3] at H
    dsimp only [x] at H hTx hTx2 hx2 hx3
    rw [hTx2,hTx,hx2]
    simpa only [mul_assoc] using H
  · exact strip2J_dataPowerProducts hT hT1 hWpos hW1 ha hm hsmall

end CriticalCollapse.RrChainD

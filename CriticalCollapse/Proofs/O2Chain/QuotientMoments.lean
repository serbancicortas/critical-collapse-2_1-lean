module

public import CriticalCollapse.Proofs.O2Chain.ThetaSourceIntegral

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set MeasureTheory

/-- Graph node O2-D2 (RR-63D-64C1 §3.6): a convergent positive
power moment is bounded at the upper endpoint, with its exact coefficient. -/
theorem o2D2_positiveMoment {a x p : ℝ} (ha : 0 < a) (hp : -1 < p) :
    (∫ s in a..x, s ^ p) ≤ x ^ (p + 1) / (p + 1) := by
  rw [integral_rpow (Or.inl hp)]
  exact div_le_div_of_nonneg_right (sub_le_self _ (Real.rpow_nonneg ha.le _)) (by linarith)

/-- Graph node O2-D2 (RR-63D-64C1 §3.6): a negative power moment
is bounded at the matching endpoint, with its exact coefficient. -/
theorem o2D2_negativeMoment {a x p : ℝ} (ha : 0 < a) (hax : a ≤ x) (hp : p < -1) :
    (∫ s in a..x, s ^ p) ≤ a ^ (p + 1) / (-(p + 1)) := by
  have hzero : (0 : ℝ) ∉ uIcc a x := by
    rw [uIcc_of_le hax]
    exact fun h => (not_le.mpr ha) h.1
  rw [integral_rpow (Or.inr ⟨by linarith, hzero⟩)]
  have hx : 0 < x := ha.trans_le hax
  have hid : (x ^ (p + 1) - a ^ (p + 1)) / (p + 1) =
      (a ^ (p + 1) - x ^ (p + 1)) / (-(p + 1)) := by rw [div_neg, ← neg_div, neg_sub]
  rw [hid]
  exact div_le_div_of_nonneg_right (sub_le_self _ (Real.rpow_nonneg hx.le _)) (by linarith)

/-- Graph node O2-D2 (RR-63D-64C1 §3.6): integrate a monomial
whose upper-endpoint powers have a strict V margin. The constant precedes
the matching endpoint and both spacetime coordinates. -/
theorem o2D2_upperMomentCost (A e p : ℝ) (hp : -1 < p)
    (hA : -9 ≤ A + (p + 1)) (he : 1 ≤ e) :
    ∃ C > 0, ∀ a x y : ℝ, 0 < a → a ≤ x → x ≤ 1 → 0 < y → y ≤ 1 →
      x ^ A * y ^ e * (∫ s in a..x, s ^ p) ≤ C * y * x ^ (-(9 : ℝ)) := by
  have hp0 : 0 < p + 1 := by linarith
  refine ⟨1 / (p + 1), by positivity, ?_⟩
  intro a x y ha hax hx1 hy hy1
  have hx : 0 < x := ha.trans_le hax
  have hxp : x ^ (A + (p + 1)) ≤ x ^ (-(9 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge hx hx1 hA
  have hyp : y ^ e ≤ y := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hy hy1 he
  calc
    _ ≤ x ^ A * y ^ e * (x ^ (p + 1) / (p + 1)) := by
      gcongr
      exact o2D2_positiveMoment ha hp
    _ = (1 / (p + 1)) * y ^ e * x ^ (A + (p + 1)) := by
      rw [Real.rpow_add hx A (p + 1)]
      ring
    _ ≤ _ := by gcongr

/-- Graph node O2-D2 (RR-63D-64C1 §3.6): integrate a monomial
whose negative moment is paid for by the matching-curve V power. The
comparison constant and all powers are fixed before the endpoints. -/
theorem o2D2_lowerMomentCost (A e p b K : ℝ) (hp : p < -1)
    (hA : -9 ≤ A) (he : 1 ≤ e + b * (p + 1)) (hK : 0 < K) :
    ∃ C > 0, ∀ a x y : ℝ, 0 < a → a ≤ x → x ≤ 1 → 0 < y → y ≤ 1 →
      K * y ^ b ≤ a →
      x ^ A * y ^ e * (∫ s in a..x, s ^ p) ≤ C * y * x ^ (-(9 : ℝ)) := by
  let C := K ^ (p + 1) / (-(p + 1))
  have hp0 : 0 < -(p + 1) := by linarith
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro a x y ha hax hx1 hy hy1 hmatch
  have hx : 0 < x := ha.trans_le hax
  have haPow : a ^ (p + 1) ≤ K ^ (p + 1) * y ^ (b * (p + 1)) := by
    have hh := Real.rpow_le_rpow_of_nonpos
      (mul_pos hK (Real.rpow_pos_of_pos hy _)) hmatch (by linarith : p + 1 ≤ 0)
    rwa [Real.mul_rpow hK.le (Real.rpow_nonneg hy.le _), ← Real.rpow_mul hy.le] at hh
  have hxPow : x ^ A ≤ x ^ (-(9 : ℝ)) := Real.rpow_le_rpow_of_exponent_ge hx hx1 hA
  have hyPow : y ^ (e + b * (p + 1)) ≤ y := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hy hy1 he
  calc
    _ ≤ x ^ A * y ^ e * (a ^ (p + 1) / (-(p + 1))) := by
      gcongr
      exact o2D2_negativeMoment ha hax hp
    _ ≤ x ^ A * y ^ e * ((K ^ (p + 1) * y ^ (b * (p + 1))) / (-(p + 1))) := by
      gcongr
    _ = C * y ^ (e + b * (p + 1)) * x ^ A := by
      rw [Real.rpow_add hy e (b * (p + 1))]
      dsimp [C]
      ring
    _ ≤ _ := by gcongr

end CriticalCollapse.O2Chain

module

public import CriticalCollapse.Proofs.Rrx294.Parameters

@[expose] public section
namespace CriticalCollapse.Rrx294
open Elem

/-- Graph node STRIP2-J:
the nontrivial outgoing exponent is greater than one half for every n at least four. -/
theorem strip2J_exponentMargin {n : ℕ} (hn : 4 ≤ n) {a : ℝ}
    (ha : (7 / 8 : ℝ) ≤ a) :
    (1 / 2 : ℝ) < (n : ℝ) - 2 - (n : ℝ) / (a + 2) := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hden : 0 < a + 2 := by linarith
  have hfrac : (n : ℝ) / (a + 2) ≤ 8 * (n : ℝ) / 23 := by
    rw [div_le_iff₀ hden]
    nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) by positivity) (show 0 ≤ a - 7 / 8 by linarith)]
  linarith

/-- Graph node STRIP2-J:
the sum of both T losses is n/(2n-1), bounded by 4/7 uniformly in n. -/
theorem strip2J_totalLoss {n : ℕ} (hn : 4 ≤ n) :
    1 / (4 * (n : ℝ) - 2) + 1 / 2 = (n : ℝ) / (2 * (n : ℝ) - 1) ∧
    (n : ℝ) / (2 * (n : ℝ) - 1) ≤ 4 / 7 := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < 2 * (n : ℝ) - 1 := by linarith
  constructor
  · rw [show 4 * (n : ℝ) - 2 = 2 * (2 * (n : ℝ) - 1) by ring]
    field_simp [hd.ne']
    ring
  · rw [div_le_iff₀ hd]
    linarith

/-- Graph node STRIP2-J:
the exact compact-epsilon factor, with the corrected admissible lower endpoint. -/
theorem strip2J_compactLoss {n : ℕ} (hn : 4 ≤ n) {eps epsA : ℝ}
    (heA : 0 < epsA) (he : epsA ≤ eps) :
    |uEps eps| ^ (-(1 / (4 * (n : ℝ) - 2))) * |uEps eps| ^ (-(1 / 2 : ℝ)) ≤
      (2 : ℝ) ^ ((n : ℝ) / ((2 * (n : ℝ) - 1) * epsA)) ∧
    (2 : ℝ) ^ ((n : ℝ) / ((2 * (n : ℝ) - 1) * epsA)) ≤
      (2 : ℝ) ^ (4 / (7 * epsA)) := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have heps : 0 < eps := heA.trans_le he
  have hd : 0 < 2 * (n : ℝ) - 1 := by linarith
  have hT : 0 < |uEps eps| := abs_pos.mpr (uEps_neg heps).ne
  have hsum : -(1 / (4 * (n : ℝ) - 2)) + -(1 / 2 : ℝ) =
      -((n : ℝ) / (2 * (n : ℝ) - 1)) := by linarith [(strip2J_totalLoss hn).1]
  rw [← Real.rpow_add hT, hsum, bn01_abs_rpow]
  have hpow : -(-((n : ℝ) / (2 * (n : ℝ) - 1)) / eps) =
      (n : ℝ) / ((2 * (n : ℝ) - 1) * eps) := by
    simp only [neg_div, neg_neg, div_div]
  rw [hpow]
  constructor
  · apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    apply div_le_div_of_nonneg_left (by positivity) (mul_pos hd heA)
    exact mul_le_mul_of_nonneg_left he hd.le
  · apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    calc
      (n : ℝ) / ((2 * (n : ℝ) - 1) * epsA) =
          ((n : ℝ) / (2 * (n : ℝ) - 1)) / epsA := by rw [div_div]
      _ ≤ (4 / 7) / epsA := div_le_div_of_nonneg_right (strip2J_totalLoss hn).2 heA.le
      _ = _ := by ring

end CriticalCollapse.Rrx294

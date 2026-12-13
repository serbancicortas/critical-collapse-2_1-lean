module

public import Mathlib

@[expose] public section

namespace CriticalCollapse.Ready141

/-- The flat two-step factor from GT-CENTRE-THEOREM L.799-L.803. -/
noncomputable def gtCtAxc2bFlatFactor : ℝ := 1 - 1 / Real.sqrt 2

/-- The flat factor in GT-CT-AXC2b is strictly between zero and one. -/
theorem gtCtAxc2bFlatFactor_bounds :
    0 < gtCtAxc2bFlatFactor ∧ gtCtAxc2bFlatFactor < 1 := by
  have hs0 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : 1 < Real.sqrt 2 := by nlinarith [hs2]
  have hi : 0 < 1 / Real.sqrt 2 := div_pos zero_lt_one hs0
  have hmul : (1 / Real.sqrt 2) * Real.sqrt 2 = 1 := by
    field_simp [ne_of_gt hs0]
  have hrec : 1 / Real.sqrt 2 < 1 := by
    calc
      1 / Real.sqrt 2 = (1 / Real.sqrt 2) * 1 := by ring
      _ < (1 / Real.sqrt 2) * Real.sqrt 2 := mul_lt_mul_of_pos_left hs hi
      _ = 1 := hmul
  constructor
  · unfold gtCtAxc2bFlatFactor
    linarith
  · unfold gtCtAxc2bFlatFactor
    linarith

end CriticalCollapse.Ready141

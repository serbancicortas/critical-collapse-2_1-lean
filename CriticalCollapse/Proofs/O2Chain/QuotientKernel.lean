module

public import CriticalCollapse.Proofs.O2Chain.DampedWeight

@[expose] public section

namespace CriticalCollapse.O2Chain

/-- Graph node O2-D2 (RR-63D-64C1 §3.6, J1): the squared kernel
numerator splits into the saturated and nonsaturated monomials. -/
theorem o2D2_kernelSquare (T Y : ℝ) : (T + Y) ^ 2 ≤ 2 * T ^ 2 + 2 * Y ^ 2 := by
  nlinarith [sq_nonneg (T - Y)]

/-- Graph node O2-D2 (RR-63D-64C1 §3.6, J2): cancel the single
minimum against the squared kernel numerator on both source regimes. -/
theorem o2D2_kernelLinearMin {T Y : ℝ} (hT : 0 < T) (hY : 0 ≤ Y) :
    (T + Y) ^ 2 * min 1 (Y / T) ≤ 2 * (T * Y + Y ^ 2) := by
  by_cases h : T ≤ Y
  · calc
      _ ≤ (T + Y) ^ 2 * 1 := by gcongr; exact min_le_left _ _
      _ ≤ _ := by nlinarith [mul_nonneg (show 0 ≤ Y - T by linarith) (show 0 ≤ T + Y by positivity)]
  · have hYT : Y ≤ T := (not_le.mp h).le
    calc
      _ ≤ (T + Y) ^ 2 * (Y / T) := by gcongr; exact min_le_right _ _
      _ = (T + Y) * Y * ((T + Y) / T) := by field_simp
      _ ≤ (T + Y) * Y * 2 := by
        gcongr
        exact (div_le_iff₀ hT).mpr (by linarith)
      _ = _ := by ring

/-- Graph node O2-D2 (RR-63D-64C1 §3.6, J3): the full cubic
minimum and the gamma r^2 factor cancel the dangerous kernel numerator.
The global estimate avoids replacing the cubic by a sharp indicator. -/
theorem o2D2_kernelCubicMin {T Y : ℝ} (hT : 0 < T) (hY : 0 ≤ Y) :
    (T + Y) * T * (min 1 (Y / T)) ^ 3 ≤ 2 * Y ^ 2 := by
  have hm : 0 ≤ min 1 (Y / T) := le_min zero_le_one (div_nonneg hY hT.le)
  have hm1 : min 1 (Y / T) ≤ 1 := min_le_left _ _
  have hm2 : (min 1 (Y / T)) ^ 2 ≤ min 1 ((Y / T) ^ 2) := by
    apply le_min
    · nlinarith
    · exact pow_le_pow_left₀ hm (min_le_right _ _) 2
  have hm3 : (min 1 (Y / T)) ^ 3 ≤ min 1 ((Y / T) ^ 2) := by
    calc
      _ = (min 1 (Y / T)) ^ 2 * min 1 (Y / T) := by ring
      _ ≤ (min 1 (Y / T)) ^ 2 * 1 := by gcongr
      _ ≤ _ := by simpa using hm2
  exact (mul_le_mul_of_nonneg_left hm3 (by positivity)).trans
    (o2D2_dampingWeight_min hT hY)

/-- Graph node O2-D2 (RR-63D-64C1 §3.6, J4): the corrected squared
minimum cancels the squared transport numerator on the whole segment. -/
theorem o2D2_kernelQuadraticMin {T Y : ℝ} (hT : 0 < T) (hY : 0 ≤ Y) :
    (T + Y) ^ 2 * min 1 ((Y / T) ^ 2) ≤ 4 * Y ^ 2 := by
  by_cases h : T ≤ Y
  · calc
      _ ≤ (T + Y) ^ 2 * 1 := by gcongr; exact min_le_left _ _
      _ ≤ _ := by nlinarith [sq_nonneg (Y - T), mul_nonneg (show 0 ≤ Y - T by linarith) hY]
  · have hYT : Y ≤ T := (not_le.mp h).le
    calc
      _ ≤ (T + Y) ^ 2 * (Y / T) ^ 2 := by gcongr; exact min_le_right _ _
      _ = ((T + Y) / T) ^ 2 * Y ^ 2 := by field_simp
      _ ≤ 2 ^ 2 * Y ^ 2 := by
        gcongr
        exact (div_le_iff₀ hT).mpr (by linarith)
      _ = _ := by ring

/-- Graph node O2-D2 (RR-63D-64C1 §3.6, J4): on the strict
saturated support of R_II its inverse-square factor cancels completely. -/
theorem o2D2_kernelRemainder {T Y : ℝ} (hT : 0 < T) (hY : 0 ≤ Y) :
    (T + Y) ^ 2 * (if Y < T then T⁻¹ ^ 2 else 0) ≤ 4 := by
  split_ifs with h
  · calc
      _ = ((T + Y) / T) ^ 2 := by field_simp
      _ ≤ 2 ^ 2 := by
        gcongr
        exact (div_le_iff₀ hT).mpr (by linarith)
      _ = _ := by norm_num
  · simp

end CriticalCollapse.O2Chain

module

public import Mathlib

@[expose] public section

namespace CriticalCollapse.RiiOwnerC

/-- Algebra helper for RII-R3 (RII-MAIN-GAPS §7.3): the u differentiated
radius source has the stated X-to-the-c-squared bound. The constant depends
only on the common input constant and the cosmological constant. -/
theorem radius_uuv_coefficient_bound {Λ Ω r lu ru X A C : ℝ}
    (hX : 0 < X) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hΩ : |Ω| ≤ C * A) (hr : |r| ≤ C * X)
    (hlu : |lu| ≤ C / X) (hru : |ru| ≤ C) :
    |(Λ / 2) * Ω * (r * lu + ru)| ≤
      (|Λ| / 2 * C * (C * C + C)) * A := by
  have hi : |r * lu + ru| ≤ C * C + C := by
    calc |r * lu + ru| ≤ |r * lu| + |ru| := abs_add_le _ _
      _ = |r| * |lu| + |ru| := by rw [abs_mul]
      _ ≤ (C * X) * (C / X) + C :=
        add_le_add (mul_le_mul hr hlu (abs_nonneg _) (mul_nonneg hC hX.le)) hru
      _ = C * C + C := by field_simp
  rw [abs_mul, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc |Λ| / 2 * |Ω| * |r * lu + ru| ≤
        (|Λ| / 2 * (C * A)) * (C * C + C) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hΩ (by positivity)) hi
        (abs_nonneg _) (by positivity)
    _ = (|Λ| / 2 * C * (C * C + C)) * A := by ring

/-- Algebra helper for RII-R3 (RII-MAIN-GAPS §7.3): after the curve
comparison bounds the outgoing radius term by X times M, the second mixed
source is bounded by X-to-the-(2c-squared+2) plus M times X-to-the-(c-squared+1).
Here A denotes X-to-the-c-squared, without changing the source constant. -/
theorem radius_uvv_coefficient_bound {Λ Ω r lv rv X A M C : ℝ}
    (hX : 0 ≤ X) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hΩ : |Ω| ≤ C * A) (hr : |r| ≤ C * X)
    (hlv : |lv| ≤ C * (A * X + M))
    (hrv : |rv| ≤ C * (A * X ^ 2 + X * M)) :
    |(Λ / 2) * Ω * (r * lv + rv)| ≤
      (|Λ| / 2 * C * (C * C + C)) * (A ^ 2 * X ^ 2 + A * X * M) := by
  have hi : |r * lv + rv| ≤ (C * C + C) * (A * X ^ 2 + X * M) := by
    calc |r * lv + rv| ≤ |r * lv| + |rv| := abs_add_le _ _
      _ = |r| * |lv| + |rv| := by rw [abs_mul]
      _ ≤ (C * X) * (C * (A * X + M)) + C * (A * X ^ 2 + X * M) :=
        add_le_add (mul_le_mul hr hlv (abs_nonneg _) (mul_nonneg hC hX)) hrv
      _ = (C * C + C) * (A * X ^ 2 + X * M) := by ring
  rw [abs_mul, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc |Λ| / 2 * |Ω| * |r * lv + rv| ≤
        (|Λ| / 2 * (C * A)) * ((C * C + C) * (A * X ^ 2 + X * M)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hΩ (by positivity)) hi
        (abs_nonneg _) (by positivity)
    _ = (|Λ| / 2 * C * (C * C + C)) * (A ^ 2 * X ^ 2 + A * X * M) := by ring

/-- Algebra helper for #lapse-second-derivatives (arXiv v1 L.1806–1808):
the logarithmic lapse wave source is controlled by the C0 lapse bound and
the first scalar derivative bounds, with a uniform explicit constant. -/
theorem lapse_uv_coefficient_bound {Λ Ω pu pv X A B C : ℝ}
    (hX : 0 < X) (hC : 0 ≤ C)
    (hΩ : |Ω| ≤ C * A) (hpu : |pu| ≤ C / X)
    (hpv : |pv| ≤ C * (B + A * X)) :
    |(Λ / 2) * Ω - pu * pv| ≤
      (|Λ| / 2 * C + C ^ 2) * A + C ^ 2 * B / X := by
  calc |(Λ / 2) * Ω - pu * pv| ≤ |(Λ / 2) * Ω| + |pu * pv| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le ((Λ / 2) * Ω) (-(pu * pv))
    _ = (|Λ| / 2) * |Ω| + |pu| * |pv| := by
      rw [abs_mul, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ (|Λ| / 2) * (C * A) + (C / X) * (C * (B + A * X)) :=
      add_le_add (mul_le_mul_of_nonneg_left hΩ (by positivity))
        (mul_le_mul hpu hpv (abs_nonneg _) (by positivity))
    _ = (|Λ| / 2 * C + C ^ 2) * A + C ^ 2 * B / X := by field_simp; ring

end CriticalCollapse.RiiOwnerC

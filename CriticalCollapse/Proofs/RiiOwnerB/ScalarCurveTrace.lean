module

public import Mathlib

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

/-- Graph node RII-DVPHI-B (RII-MAIN-GAPS §5.4): the complete curve datum
for the outgoing scalar derivative, the source radius bound and UC2 give the
vanishing weighted trace with a point-independent coefficient. -/
theorem weighted_scalar_curve_trace {Y m r v c A α N K : ℝ}
    (hY : 0 < Y) (hm : 0 < m) (hm1 : m ≤ 1) (hrm : r ≤ m)
    (hc : |c| ≤ 1) (hα : α ≤ 2) (hA : 0 ≤ A) (hN : 0 ≤ N)
    (hdata : |v - c / (Y ^ (2 * N) + Real.sqrt (m * Y ^ (2 * N)))| ≤
      A * m ^ (1 - α))
    (hcurve : Y ^ N * m ^ (-(1 / 2) : ℝ) ≤ K) :
    |Real.sqrt r * (2 * N * Y ^ (2 * N - 1) * v)| ≤
      (2 * N * (1 + A * K)) * Y ^ (N - 1) := by
  have hs := Real.sqrt_pos.mpr hm
  have hYN := Real.rpow_pos_of_pos hY N
  have hroot : Real.sqrt (m * Y ^ (2 * N)) = Real.sqrt m * Y ^ N := by
    rw [Real.sqrt_mul hm.le]
    simp only [Real.sqrt_eq_rpow]
    rw [← Real.rpow_mul hY.le]
    congr 2
    ring
  have hden : 0 < Y ^ (2 * N) + Real.sqrt m * Y ^ N := by positivity
  have hleading : |c / (Y ^ (2 * N) + Real.sqrt (m * Y ^ (2 * N)))| ≤
      1 / (Real.sqrt m * Y ^ N) := by
    rw [abs_div, hroot, abs_of_pos hden]
    calc
      _ ≤ 1 / (Y ^ (2 * N) + Real.sqrt m * Y ^ N) :=
        div_le_div_of_nonneg_right hc hden.le
      _ ≤ _ := one_div_le_one_div_of_le (mul_pos hs hYN)
        (le_add_of_nonneg_left (Real.rpow_nonneg hY.le _))
  have herror : m ^ (1 - α) ≤ m ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hm hm1 (by linarith)
  have hv : |v| ≤ 1 / (Real.sqrt m * Y ^ N) + A * m ^ (-1 : ℝ) := by
    have ht := abs_add_le (v - c / (Y ^ (2 * N) + Real.sqrt (m * Y ^ (2 * N))))
      (c / (Y ^ (2 * N) + Real.sqrt (m * Y ^ (2 * N))))
    simp only [sub_add_cancel] at ht
    exact ht.trans (by linarith [mul_le_mul_of_nonneg_left herror hA])
  have hJ : 0 ≤ 2 * N * Y ^ (2 * N - 1) := by positivity
  have hsr : Real.sqrt r ≤ Real.sqrt m := Real.sqrt_le_sqrt hrm
  have hYP : Y ^ (2 * N - 1) = Y ^ (N - 1) * Y ^ N := by
    rw [← Real.rpow_add hY]
    congr 1
    ring
  have hmP : Real.sqrt m * m ^ (-1 : ℝ) = m ^ (-(1 / 2) : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hm]
    norm_num
  have hraw : Real.sqrt m * (2 * N * Y ^ (2 * N - 1) *
      (1 / (Real.sqrt m * Y ^ N) + A * m ^ (-1 : ℝ))) =
      2 * N * (Y ^ (N - 1) + A * Y ^ (N - 1) *
        (Y ^ N * m ^ (-(1 / 2) : ℝ))) := by
    calc
      _ = 2 * N * (Y ^ (2 * N - 1) / Y ^ N +
          A * Y ^ (2 * N - 1) * (Real.sqrt m * m ^ (-1 : ℝ))) := by
        field_simp
      _ = _ := by rw [hmP, hYP]; field_simp
  rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg r), abs_of_nonneg hJ]
  calc
    Real.sqrt r * ((2 * N * Y ^ (2 * N - 1)) * |v|) ≤
        Real.sqrt m * ((2 * N * Y ^ (2 * N - 1)) *
          (1 / (Real.sqrt m * Y ^ N) + A * m ^ (-1 : ℝ))) :=
      mul_le_mul hsr (mul_le_mul_of_nonneg_left hv hJ) (by positivity) (Real.sqrt_nonneg m)
    _ = _ := hraw
    _ ≤ (2 * N * (1 + A * K)) * Y ^ (N - 1) := by
      have H := mul_le_mul_of_nonneg_left hcurve
        (by positivity : 0 ≤ A * Y ^ (N - 1))
      have H' := mul_le_mul_of_nonneg_left (add_le_add_left H (Y ^ (N - 1)))
        (by positivity : 0 ≤ 2 * N)
      nlinarith only [H']

end CriticalCollapse.RiiOwnerB

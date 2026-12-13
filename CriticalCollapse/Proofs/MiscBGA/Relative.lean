module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.MiscBGA

/-- Algebraic helper for Graph node BG-CEPS-B1P:
the exact relative factor has an error bounded by sixteen times the common
small error. This is a helper, not a substitute for deriving the three
relative errors from the full Region I predecessor on the enlarged domain. -/
theorem bgCepsB1p_relativeFactor {a1 a2 a3 t : ℝ}
    (ht : 0 ≤ t) (ht1 : t ≤ 1 / 4)
    (h1 : |a1| ≤ t) (h2 : |a2| ≤ t) (h3 : |a3| ≤ t) :
    |(1 + a2) * (1 + a1) ^ 2 / (1 + a3) - 1| ≤ 16 * t := by
  have ha1 := abs_le.mp h1
  have ha3 := abs_le.mp h3
  have hden : 0 < 1 + a3 := by linarith
  have hsq : |(1 + a1) ^ 2| ≤ 4 := by
    rw [abs_pow, sq_abs]
    nlinarith
  have hlin : |2 + a1| ≤ 3 := by
    rw [abs_le]
    constructor <;> linarith
  have hsqdiff : |(1 + a1) ^ 2 - 1| ≤ 3 * t := by
    calc
      |(1 + a1) ^ 2 - 1| = |a1 * (2 + a1)| := by congr 1; ring
      _ = |a1| * |2 + a1| := abs_mul _ _
      _ ≤ t * 3 := mul_le_mul h1 hlin (abs_nonneg _) ht
      _ = 3 * t := by ring
  have hnum : |(1 + a2) * (1 + a1) ^ 2 - (1 + a3)| ≤ 8 * t := by
    calc
      |(1 + a2) * (1 + a1) ^ 2 - (1 + a3)| =
          |a2 * (1 + a1) ^ 2 + ((1 + a1) ^ 2 - 1) - a3| := by congr 1; ring
      _ ≤ |a2 * (1 + a1) ^ 2 + ((1 + a1) ^ 2 - 1)| + |a3| := abs_sub _ _
      _ ≤ |a2 * (1 + a1) ^ 2| + |(1 + a1) ^ 2 - 1| + |a3| :=
        by linarith only [abs_add_le (a2 * (1 + a1) ^ 2) ((1 + a1) ^ 2 - 1)]
      _ ≤ 4 * t + 3 * t + t := by
        rw [abs_mul]
        exact add_le_add (add_le_add (by
          nlinarith [mul_le_mul h2 hsq (abs_nonneg _) ht]) hsqdiff) h3
      _ = 8 * t := by ring
  rw [div_sub_one hden.ne', abs_div, abs_of_pos hden, div_le_iff₀ hden]
  nlinarith

/-- Algebraic helper for Graph node BG-CEPS-B1P:
the Raychaudhuri identity and the exact three perturbation factors give the
source decomposition, including at the centre where the leading factor is zero. -/
theorem bgCepsB1p_decomposition {r rG phiV phiVG rV dlog a1 a2 a3 : ℝ}
    (hRay : dlog = r * phiV ^ 2 / rV)
    (hr : r = rG * (1 + a2)) (hp : phiV = phiVG * (1 + a1))
    (hv : rV = (1 / 2) * (1 + a3)) :
    dlog = (rG * phiVG ^ 2 / (1 / 2)) *
      ((1 + a2) * (1 + a1) ^ 2 / (1 + a3)) := by
  rw [hRay, hr, hp, hv]
  by_cases hd : 1 + a3 = 0
  · simp [hd]
  · field_simp

/-- Helper for Graph node BG-CEPS: turn the
relative estimate with the Garfinkle factor into B1 on a comparison curve.
The final constant depends only on the two input constants E and S. -/
theorem bgCeps_B1_of_relative {dlog c2 v s e t E S : ℝ}
    (hc : 0 ≤ c2) (hc1 : c2 ≤ 1) (hv : 0 < v) (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hE : 0 ≤ E) (hS : 0 ≤ S)
    (he : |e| ≤ E * t) (hsb : s ≤ S * t)
    (hid : dlog = (c2 / v) * ((1 - s) / (1 + s)) * (1 + e)) :
    |dlog - c2 / v| ≤ (E + 2 * S) * t / v := by
  have hd : 0 < 1 + s := by linarith
  have hratio : |(1 - s) / (1 + s)| ≤ 1 := by
    rw [abs_div, abs_of_pos hd, div_le_one hd]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hdiff : |(1 - s) / (1 + s) - 1| ≤ 2 * s := by
    rw [div_sub_one hd.ne', show 1 - s - (1 + s) = -(2 * s) by ring,
      abs_div, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 2 * s), abs_of_pos hd,
      div_le_iff₀ hd]
    nlinarith
  have heq : dlog - c2 / v = (c2 / v) *
      (((1 - s) / (1 + s)) * e + ((1 - s) / (1 + s) - 1)) := by rw [hid]; ring
  have hb : |((1 - s) / (1 + s)) * e + ((1 - s) / (1 + s) - 1)| ≤
      (E + 2 * S) * t := by
    calc
      _ ≤ |((1 - s) / (1 + s)) * e| + |(1 - s) / (1 + s) - 1| := abs_add_le _ _
      _ ≤ 1 * (E * t) + 2 * s := by rw [abs_mul]; gcongr
      _ ≤ (E + 2 * S) * t := by nlinarith
  rw [heq, abs_mul, abs_of_nonneg (div_nonneg hc hv.le)]
  calc
    _ ≤ (c2 / v) * ((E + 2 * S) * t) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ ≤ (E + 2 * S) * t / v := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hv]
      nlinarith [mul_nonneg (show 0 ≤ E + 2 * S by positivity) ht]

end CriticalCollapse.MiscBGA

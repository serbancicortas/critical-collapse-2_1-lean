module

public import Mathlib

@[expose] public section

namespace CriticalCollapse.RiiX2

/-- α=c²(c²+1), with q=c²; RII-MAIN-GAPS §0 L.15. -/
def regionAlpha (q : ℝ) : ℝ := q * (q + 1)

/-- K=4^z |Λ|^(1/c²), z=-2-1/(2c²); RII-MAIN-GAPS §0 L.16. -/
noncomputable def curveK (L q : ℝ) : ℝ :=
  (4 : ℝ) ^ (-2 - 1 / (2 * q)) * L ^ (1 / q)

/-- The exact inverse C-curve, RII-MAIN-GAPS §0 L.16:
u_C(v)=-(|v|/K)^(1/(c²+2)). This is defined for real parameters. -/
noncomputable def curveU (L q v : ℝ) : ℝ :=
  -(|v| / curveK L q) ^ (1 / (q + 2))

/-- Graph node RII-R42B (§0 L.16): the curve constant is strictly positive. -/
theorem curveK_pos {L q : ℝ} (hL : 0 < L) : 0 < curveK L q :=
  mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos hL _)

/-- Graph node RII-R42B (§0 L.16): every admissible negative v has a
strictly negative curve endpoint. -/
theorem curveU_neg {L q v : ℝ} (hL : 0 < L) (hv : v < 0) : curveU L q v < 0 :=
  neg_neg_of_pos (Real.rpow_pos_of_pos
    (div_pos (abs_pos.mpr (ne_of_lt hv)) (curveK_pos hL)) _)

/-- Graph node RII-R42B (K1, §0 L.17): the defining K power simplifies
with the source value of z. -/
theorem curveK_rpow {L q : ℝ} (hL : 0 < L) (hq : 0 < q) :
    curveK L q ^ q = (4 : ℝ) ^ (-2 * q - 1 / 2) * L := by
  unfold curveK
  rw [Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hL.le _),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4), ← Real.rpow_mul hL.le,
    show 1 / q * q = 1 by field_simp, Real.rpow_one]
  congr 2
  field_simp

/-- Graph node RII-R42B (K1, §0 L.17 and §2.2 L.81): the exact curve
identity gives the prefactor 4^(2c²-1/2), with no extra curve premise. -/
theorem curveU_coefficient {L q v : ℝ} (hL : 0 < L) (hq : 0 < q) (hv : v < 0) :
    L / 4 * |curveU L q v| ^ (q + regionAlpha q) =
      (4 : ℝ) ^ (2 * q - 1 / 2) * |v| ^ q := by
  have hK := curveK_pos (q := q) hL
  have hvabs : 0 < |v| := abs_pos.mpr (ne_of_lt hv)
  have hbase : 0 < |v| / curveK L q := div_pos hvabs hK
  have hpow : |curveU L q v| ^ (q + regionAlpha q) = |v| ^ q / curveK L q ^ q := by
    unfold curveU
    rw [abs_neg, abs_of_pos (Real.rpow_pos_of_pos hbase _), ← Real.rpow_mul hbase.le]
    have he : 1 / (q + 2) * (q + regionAlpha q) = q := by
      unfold regionAlpha
      field_simp
      ring
    rw [he, Real.div_rpow hvabs.le hK.le]
  rw [hpow, curveK_rpow hL hq]
  have h4 : (4 : ℝ) ^ (2 * q - 1 / 2) * (4 : ℝ) ^ (-2 * q - 1 / 2) = 1 / 4 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 4),
      show 2 * q - 1 / 2 + (-2 * q - 1 / 2) = -1 by ring]
    norm_num
  have hn : (4 : ℝ) ^ (-2 * q - 1 / 2) ≠ 0 :=
    ne_of_gt (Real.rpow_pos_of_pos (by norm_num) _)
  have hcoef : L / 4 / ((4 : ℝ) ^ (-2 * q - 1 / 2) * L) =
      (4 : ℝ) ^ (2 * q - 1 / 2) := by
    apply (div_eq_iff (mul_ne_zero hn (ne_of_gt hL))).2
    calc
      L / 4 = L * (1 / 4) := by ring
      _ = L * ((4 : ℝ) ^ (2 * q - 1 / 2) * (4 : ℝ) ^ (-2 * q - 1 / 2)) := by rw [h4]
      _ = _ := by ring
  calc
    _ = (L / 4 / ((4 : ℝ) ^ (-2 * q - 1 / 2) * L)) * |v| ^ q := by ring
    _ = _ := by rw [hcoef]

/-- Graph node RII-R42B (§0 L.15): the source parameter range entails
α<2, so the explicit factor's denominator is nonzero. -/
theorem regionAlpha_lt_two {q : ℝ} (hq : 0 < q) (hq1 : q < 1) : regionAlpha q < 2 := by
  unfold regionAlpha
  nlinarith [mul_pos hq (sub_pos.mpr hq1)]

end CriticalCollapse.RiiX2

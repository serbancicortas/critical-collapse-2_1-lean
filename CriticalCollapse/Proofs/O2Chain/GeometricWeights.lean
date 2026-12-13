module

public import CriticalCollapse.Proofs.O2Chain.LogBounds

@[expose] public section

namespace CriticalCollapse.O2Chain

/-- Graph node O2-M2, geometric logarithmic weight (RR-O2 §0, fact F-b;
§5.3): suppressing the smaller of the two positive scales controls the
otherwise large logarithm by the logarithm of the larger scale. -/
theorem o2M2_minLogWeight (X Y : ℝ) (hX : 0 < X) (hX1 : X ≤ 1)
    (hY : 0 < Y) (hY1 : Y ≤ 1) :
    min 1 (Y / X) * Real.log (1 / Y) ≤ Real.log (1 / X) + 1 := by
  have hlogX : 0 ≤ Real.log (1 / X) :=
    Real.log_nonneg ((le_div_iff₀ hX).mpr (by simpa using hX1))
  by_cases hXY : X ≤ Y
  · have hratio : 1 ≤ Y / X := (le_div_iff₀ hX).mpr (by simpa using hXY)
    rw [min_eq_left hratio, one_mul]
    have hlog := Real.log_le_log (by positivity : 0 < 1 / Y)
      (one_div_le_one_div_of_le hX hXY)
    linarith
  · have hYX : Y ≤ X := (not_le.mp hXY).le
    have ht0 : 0 < Y / X := div_pos hY hX
    have ht1 : Y / X ≤ 1 := (div_le_one hX).mpr hYX
    have hlogt : (Y / X) * Real.log (1 / (Y / X)) ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 / (Y / X))
      have h' := mul_le_mul_of_nonneg_left h ht0.le
      have heq : (Y / X) * (1 / (Y / X) - 1) = 1 - Y / X := by field_simp
      rw [heq] at h'
      linarith
    have hsplit : Real.log (1 / Y) = Real.log (1 / X) + Real.log (1 / (Y / X)) := by
      simp only [one_div, Real.log_inv, Real.log_div hY.ne' hX.ne']
      ring
    rw [min_eq_right ht1, hsplit, mul_add]
    have hfirst : (Y / X) * Real.log (1 / X) ≤ Real.log (1 / X) := by
      simpa using mul_le_mul_of_nonneg_right ht1 hlogX
    linarith

/-- Graph nodes O2-M2 and O2-A3, F-b in source variables (RR-O2 §0;
§5.3; §6.2): `min(1,Y/X) L <= 8 ε ell_u` with
`X=x^(q+2)`, `Y=y^q` and `q=c²`. The constant is independent of both scales. -/
theorem o2M2_geometricLogLoss (x y q ε : ℝ)
    (hx : 0 < x) (hx1 : x ≤ 1) (hy : 0 < y) (hy1 : y ≤ 1)
    (hq : 0 < q) (hq1 : q ≤ 1) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) :
    min 1 (y ^ q / x ^ (q + 2)) * (ε * (2 - ε) * q * Real.log (1 / y)) ≤
      8 * ε * (1 + Real.log (1 / x)) := by
  have hq2 : 0 ≤ q + 2 := by linarith
  have h := o2M2_minLogWeight (x ^ (q + 2)) (y ^ q)
    (Real.rpow_pos_of_pos hx _) (Real.rpow_le_one hx.le hx1 hq2)
    (Real.rpow_pos_of_pos hy _) (Real.rpow_le_one hy.le hy1 hq.le)
  have hlogY : Real.log (1 / y ^ q) = q * Real.log (1 / y) := by
    simp only [one_div, Real.log_inv, Real.log_rpow hy]
    ring
  have hlogX : Real.log (1 / x ^ (q + 2)) = (q + 2) * Real.log (1 / x) := by
    simp only [one_div, Real.log_inv, Real.log_rpow hx]
    ring
  rw [hlogY, hlogX] at h
  have hlog0 : 0 ≤ Real.log (1 / x) :=
    Real.log_nonneg ((le_div_iff₀ hx).mpr (by simpa using hx1))
  have hε2 : 0 ≤ ε * (2 - ε) := mul_nonneg hε (by linarith)
  have hscale : ε * (2 - ε) ≤ 2 * ε := by nlinarith
  calc
    _ = (ε * (2 - ε)) *
        (min 1 (y ^ q / x ^ (q + 2)) * (q * Real.log (1 / y))) := by ring
    _ ≤ (ε * (2 - ε)) * ((q + 2) * Real.log (1 / x) + 1) :=
      mul_le_mul_of_nonneg_left h hε2
    _ ≤ (2 * ε) * (3 * (1 + Real.log (1 / x))) := by
      gcongr
      nlinarith [mul_le_mul_of_nonneg_right hq1 hlog0]
    _ ≤ _ := by nlinarith [mul_nonneg hε (by linarith : 0 ≤ 1 + Real.log (1 / x))]

/-- Graph node O2-M2, saturation weight (RR-O2 §5.3, L.274–276):
the exact outgoing-radius representation and its two-scale bounds imply
`1/(1+x) <= C min(1,Y/X)`. The constant is uniform in the two scales. -/
theorem o2M2_saturationWeight (x X Y d dC a b H S : ℝ)
    (hx : 0 ≤ x) (hX : 0 < X) (hY : 0 < Y)
    (ha : 0 < a) (hb : 0 ≤ b) (hdC : 0 < dC)
    (hd : a * (X + Y) ≤ d) (hboundary : dC ≤ b * Y)
    (hH : H ≤ S) (hid : 1 + x = (d / dC) * Real.exp (-H)) :
    1 / (1 + x) ≤ max 1 (b / a * Real.exp S) * min 1 (Y / X) := by
  have hd0 : 0 < d := (mul_pos ha (by linarith : 0 < X + Y)).trans_le hd
  have hxa : 0 < 1 + x := by linarith
  have hid' : 1 / (1 + x) = dC * Real.exp H / d := by
    rw [hid, Real.exp_neg]
    field_simp
  have hratio : 1 / (1 + x) ≤ (b / a * Real.exp S) * (Y / X) := by
    calc
      _ = dC * Real.exp H / d := hid'
      _ ≤ (b * Y) * Real.exp S / (a * X) := by
        gcongr
        nlinarith [mul_pos ha hY]
      _ = _ := by ring
  by_cases hYX : Y / X ≤ 1
  · rw [min_eq_right hYX]
    exact hratio.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (div_pos hY hX).le)
  · rw [min_eq_left (not_le.mp hYX).le, mul_one]
    exact ((div_le_one hxa).mpr (by linarith : (1 : ℝ) ≤ 1 + x)).trans (le_max_left _ _)

/-- Graph node O2-M2, geometric cancellation assembly (RR-O2 §5.3,
L.263–280): combining the exact RR-G cancellation with the geometric F-b
bound leaves only an `epsilon ell_u` error. The representation weight bound
is supplied separately by `o2M2_saturationWeight`. -/
theorem o2M2_geometricCancellation (x y q ε z ρ S A K : ℝ)
    (hx : 0 < x) (hx1 : x ≤ 1) (hy : 0 < y) (hy1 : y ≤ 1)
    (hq : 0 < q) (hq1 : q ≤ 1) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hz : 0 ≤ z) (hS : 0 ≤ S) (hK : 0 ≤ K)
    (hs : |-(ε * (2 - ε) * q * Real.log (1 / y)) + ρ| ≤ S)
    (hρ : |ρ| ≤ A * ε * (1 + Real.log (1 / x)))
    (hweight : 1 / (1 + z) ≤ K * min 1 (y ^ q / x ^ (q + 2))) :
    |ε * (2 - ε) * q * Real.log (1 / y) +
      Real.log ((1 + z * Real.exp (-(ε * (2 - ε) * q * Real.log (1 / y)) + ρ)) /
        (1 + z))| ≤
      (A + Real.exp (2 * S) * (8 * K + A)) * ε * (1 + Real.log (1 / x)) := by
  have hL : 0 ≤ ε * (2 - ε) * q * Real.log (1 / y) := by
    have hlog : 0 ≤ Real.log (1 / y) :=
      Real.log_nonneg ((le_div_iff₀ hy).mpr (by simpa using hy1))
    exact mul_nonneg (mul_nonneg (mul_nonneg hε (by linarith)) hq.le) hlog
  have hsplit : 1 - z / (1 + z) = 1 / (1 + z) := by
    field_simp
    <;> ring
  have hweighted : (1 - z / (1 + z)) * (ε * (2 - ε) * q * Real.log (1 / y)) ≤
      8 * K * ε * (1 + Real.log (1 / x)) := by
    rw [hsplit]
    calc
      _ ≤ (K * min 1 (y ^ q / x ^ (q + 2))) *
          (ε * (2 - ε) * q * Real.log (1 / y)) :=
        mul_le_mul_of_nonneg_right hweight hL
      _ = K * (min 1 (y ^ q / x ^ (q + 2)) *
          (ε * (2 - ε) * q * Real.log (1 / y))) := by ring
      _ ≤ K * (8 * ε * (1 + Real.log (1 / x))) :=
        mul_le_mul_of_nonneg_left
          (o2M2_geometricLogLoss x y q ε hx hx1 hy hy1 hq hq1 hε hε1) hK
      _ = _ := by ring
  have h := o2M2_cancelledBound z (ε * (2 - ε) * q * Real.log (1 / y)) ρ S
    (A * ε * (1 + Real.log (1 / x))) (8 * K * ε * (1 + Real.log (1 / x)))
    hz hL hS hs hρ hweighted
  convert h using 1 <;> ring

end CriticalCollapse.O2Chain

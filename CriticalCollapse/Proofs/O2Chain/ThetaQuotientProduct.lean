module

public import CriticalCollapse.Proofs.O2Chain.CubicSourceIntegral
public import CriticalCollapse.Proofs.O2Chain.OrdinarySourceIntegral

@[expose] public section

namespace CriticalCollapse.O2Chain

/-- Graph node O2-D2 (RR-63D-64C1 §3.6, J4): both corrected
remainder terms retain a full V power after the matching endpoint and
the two refined losses. -/
theorem o2D2_thetaQuotientMargins {N q η : ℝ} (hN : 4 ≤ N)
    (hq : (7 / 8 : ℝ) ≤ q) (hη1 : η ≤ 1 / 16) :
    1 ≤ N - 2 - η ∧
    1 ≤ N - 1 - η - N / (q + 2) ∧
    1 ≤ 2 * N - 2 - η - N / (q + 2) := by
  have hp : 0 < q + 2 := by linarith
  have hqN : (23 / 8 : ℝ) * (N - 2 - η) ≤ (q + 2) * (N - 2 - η) := by
    gcongr <;> linarith
  have hh : N / (q + 2) ≤ N - 2 - η :=
    (div_le_iff₀ hp).mpr (by nlinarith only [hqN, hN, hη1])
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Graph node O2-D2 (RR-63D-64C1 §3.6, J4): the full squared
minimum source has a global positive-moment majorant, with both losses. -/
theorem o2D2_thetaQuotientQuadratic {x s y q N η : ℝ}
    (hx : 0 < x) (hs : 0 < s) (hs1 : s ≤ 1)
    (hy : 0 < y) (hy1 : y ≤ 1) (hη : 0 ≤ η) :
    let X := x ^ (q + 2)
    let T := s ^ (q + 2)
    let Y := y ^ (2 * N - 1)
    (Real.sqrt (s / x) * ((T + Y) / (X + Y)) ^ 2) * s ^ q *
      s ^ (-(1 / 2 : ℝ)) * y ^ (-3 * N) * min 1 ((Y / T) ^ 2) *
      (s ^ (-η) + y ^ (-η)) ≤
      8 * x ^ (-(2 * q + 9 / 2)) * y ^ (N - 2 - η) * s ^ (q - η) := by
  intro X T Y
  have hX : 0 < X := Real.rpow_pos_of_pos hx _
  have hT : 0 < T := Real.rpow_pos_of_pos hs _
  have hY : 0 < Y := Real.rpow_pos_of_pos hy _
  have hsPow : 1 ≤ s ^ (-η) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hs hs1 (by linarith)
  have hyPow : 1 ≤ y ^ (-η) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hy hy1 (by linarith)
  have hlos : s ^ (-η) + y ^ (-η) ≤ 2 * s ^ (-η) * y ^ (-η) := by
    nlinarith [mul_le_mul_of_nonneg_left hsPow (Real.rpow_nonneg hy.le (-η)),
      mul_le_mul_of_nonneg_right hyPow (Real.rpow_nonneg hs.le (-η))]
  have hroot : Real.sqrt (s / x) = s ^ (1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.div_rpow hs.le hx.le, Real.rpow_neg hx.le, div_eq_mul_inv]
  have hsEq : s ^ (1 / 2 : ℝ) * s ^ q * s ^ (-(1 / 2 : ℝ)) = s ^ q := by
    rw [← Real.rpow_add hs, ← Real.rpow_add hs]; congr 1; ring
  have hnum : (Real.sqrt (s / x) * ((T + Y) / (X + Y)) ^ 2) * s ^ q *
      s ^ (-(1 / 2 : ℝ)) * y ^ (-3 * N) * min 1 ((Y / T) ^ 2) =
      (x ^ (-(1 / 2 : ℝ)) / (X + Y) ^ 2 * y ^ (-3 * N) * s ^ q) *
        ((T + Y) ^ 2 * min 1 ((Y / T) ^ 2)) := by
    rw [hroot]
    calc
      _ = (x ^ (-(1 / 2 : ℝ)) / (X + Y) ^ 2 * y ^ (-3 * N) *
          (s ^ (1 / 2 : ℝ) * s ^ q * s ^ (-(1 / 2 : ℝ)))) *
            ((T + Y) ^ 2 * min 1 ((Y / T) ^ 2)) := by field_simp
      _ = _ := by rw [hsEq]
  have hsimple :
      (x ^ (-(1 / 2 : ℝ)) / (X + Y) ^ 2 * y ^ (-3 * N) * s ^ q) *
        ((T + Y) ^ 2 * min 1 ((Y / T) ^ 2)) ≤
      (x ^ (-(1 / 2 : ℝ)) / X ^ 2 * y ^ (-3 * N) * s ^ q) * (4 * Y ^ 2) := by
    apply mul_le_mul
    · gcongr; linarith
    · exact o2D2_kernelQuadraticMin hT hY.le
    · positivity
    · positivity
  have hxEq : x ^ (-(1 / 2 : ℝ)) / X ^ 2 = x ^ (-(2 * q + 9 / 2)) := by
    dsimp [X]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, ← Real.rpow_sub hx]
    congr 1; ring
  have hyEq : Y ^ 2 * y ^ (-3 * N) * y ^ (-η) = y ^ (N - 2 - η) := by
    dsimp [Y]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le, ← Real.rpow_add hy,
      ← Real.rpow_add hy]; congr 1; ring
  have hsEq2 : s ^ q * s ^ (-η) = s ^ (q - η) := by
    rw [← Real.rpow_add hs]; congr 1
  rw [hnum]
  calc
    _ ≤ ((x ^ (-(1 / 2 : ℝ)) / X ^ 2 * y ^ (-3 * N) * s ^ q) * (4 * Y ^ 2)) *
        (2 * s ^ (-η) * y ^ (-η)) := mul_le_mul hsimple hlos (by positivity) (by positivity)
    _ = 8 * (x ^ (-(1 / 2 : ℝ)) / X ^ 2) *
        (Y ^ 2 * y ^ (-3 * N) * y ^ (-η)) * (s ^ q * s ^ (-η)) := by ring
    _ = _ := by rw [hxEq, hyEq, hsEq2]

/-- Graph node O2-D2 (RR-63D-64C1 §3.6, J4): cancel the strict
Region-II remainder against the squared numerator before integration.
The endpoint factor a^(-1/2) and both losses are retained. -/
theorem o2D2_thetaQuotientRemainder {x s a y q N η : ℝ}
    (hx : 0 < x) (hs : 0 < s) (hs1 : s ≤ 1) (ha : 0 < a)
    (hy : 0 < y) (hy1 : y ≤ 1) (hη : 0 ≤ η) :
    let X := x ^ (q + 2)
    let T := s ^ (q + 2)
    let Y := y ^ (2 * N - 1)
    (Real.sqrt (s / x) * ((T + Y) / (X + Y)) ^ 2) * s ^ q *
      (if Y < T then T⁻¹ ^ 2 * a ^ (-(1 / 2 : ℝ)) * y ^ (N - 1) *
        (s ^ (q + 1) + s ^ (-(1 / 2 : ℝ)) * y ^ (N - 1)) else 0) *
      (s ^ (-η) + y ^ (-η)) ≤
      8 * x ^ (-(2 * q + 9 / 2)) * a ^ (-(1 / 2 : ℝ)) *
        (y ^ (N - 1 - η) * s ^ (2 * q + 3 / 2 - η) +
          y ^ (2 * N - 2 - η) * s ^ (q - η)) := by
  intro X T Y
  have hX : 0 < X := Real.rpow_pos_of_pos hx _
  have hT : 0 < T := Real.rpow_pos_of_pos hs _
  have hY : 0 < Y := Real.rpow_pos_of_pos hy _
  have hsPow : 1 ≤ s ^ (-η) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hs hs1 (by linarith)
  have hyPow : 1 ≤ y ^ (-η) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hy hy1 (by linarith)
  have hlos : s ^ (-η) + y ^ (-η) ≤ 2 * s ^ (-η) * y ^ (-η) := by
    nlinarith [mul_le_mul_of_nonneg_left hsPow (Real.rpow_nonneg hy.le (-η)),
      mul_le_mul_of_nonneg_right hyPow (Real.rpow_nonneg hs.le (-η))]
  have hroot : Real.sqrt (s / x) = s ^ (1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.div_rpow hs.le hx.le, Real.rpow_neg hx.le, div_eq_mul_inv]
  have hind : (if Y < T then T⁻¹ ^ 2 * a ^ (-(1 / 2 : ℝ)) * y ^ (N - 1) *
        (s ^ (q + 1) + s ^ (-(1 / 2 : ℝ)) * y ^ (N - 1)) else 0) =
      (if Y < T then T⁻¹ ^ 2 else 0) * a ^ (-(1 / 2 : ℝ)) * y ^ (N - 1) *
        (s ^ (q + 1) + s ^ (-(1 / 2 : ℝ)) * y ^ (N - 1)) := by split_ifs <;> ring
  have hnum : (Real.sqrt (s / x) * ((T + Y) / (X + Y)) ^ 2) * s ^ q *
      (if Y < T then T⁻¹ ^ 2 * a ^ (-(1 / 2 : ℝ)) * y ^ (N - 1) *
        (s ^ (q + 1) + s ^ (-(1 / 2 : ℝ)) * y ^ (N - 1)) else 0) =
      (x ^ (-(1 / 2 : ℝ)) / (X + Y) ^ 2 * s ^ (q + 1 / 2) *
        a ^ (-(1 / 2 : ℝ)) * y ^ (N - 1) *
        (s ^ (q + 1) + s ^ (-(1 / 2 : ℝ)) * y ^ (N - 1))) *
        ((T + Y) ^ 2 * (if Y < T then T⁻¹ ^ 2 else 0)) := by
    rw [hind, hroot, show q + 1 / 2 = (1 / 2 : ℝ) + q by ring, Real.rpow_add hs]
    field_simp
    rw [← Real.rpow_add hs]
    rw [show (1 / 2 : ℝ) + q = (1 + 2 * q) / 2 by ring]
    ring
  have hsimple :
      (x ^ (-(1 / 2 : ℝ)) / (X + Y) ^ 2 * s ^ (q + 1 / 2) *
        a ^ (-(1 / 2 : ℝ)) * y ^ (N - 1) *
        (s ^ (q + 1) + s ^ (-(1 / 2 : ℝ)) * y ^ (N - 1))) *
        ((T + Y) ^ 2 * (if Y < T then T⁻¹ ^ 2 else 0)) ≤
      (x ^ (-(1 / 2 : ℝ)) / X ^ 2 * s ^ (q + 1 / 2) *
        a ^ (-(1 / 2 : ℝ)) * y ^ (N - 1) *
        (s ^ (q + 1) + s ^ (-(1 / 2 : ℝ)) * y ^ (N - 1))) * 4 := by
    apply mul_le_mul
    · gcongr; linarith
    · exact o2D2_kernelRemainder hT hY.le
    · positivity
    · positivity
  have hxEq : x ^ (-(1 / 2 : ℝ)) / X ^ 2 = x ^ (-(2 * q + 9 / 2)) := by
    dsimp [X]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, ← Real.rpow_sub hx]
    congr 1; ring
  have hyEq : y ^ (N - 1) * y ^ (-η) = y ^ (N - 1 - η) := by
    rw [← Real.rpow_add hy]; congr 1
  have hyEq2 : y ^ (N - 1) * y ^ (N - 1) * y ^ (-η) = y ^ (2 * N - 2 - η) := by
    rw [← Real.rpow_add hy, ← Real.rpow_add hy]; congr 1; ring
  have hsEq : s ^ (q + 1 / 2) * s ^ (q + 1) * s ^ (-η) = s ^ (2 * q + 3 / 2 - η) := by
    rw [← Real.rpow_add hs, ← Real.rpow_add hs]; congr 1; ring
  have hsEq2 : s ^ (q + 1 / 2) * s ^ (-(1 / 2 : ℝ)) * s ^ (-η) = s ^ (q - η) := by
    rw [← Real.rpow_add hs, ← Real.rpow_add hs]; congr 1; ring
  rw [hnum]
  calc
    _ ≤ ((x ^ (-(1 / 2 : ℝ)) / X ^ 2 * s ^ (q + 1 / 2) *
        a ^ (-(1 / 2 : ℝ)) * y ^ (N - 1) *
        (s ^ (q + 1) + s ^ (-(1 / 2 : ℝ)) * y ^ (N - 1))) * 4) *
        (2 * s ^ (-η) * y ^ (-η)) := mul_le_mul hsimple hlos (by positivity) (by positivity)
    _ = 8 * (x ^ (-(1 / 2 : ℝ)) / X ^ 2) * a ^ (-(1 / 2 : ℝ)) *
        ((y ^ (N - 1) * y ^ (-η)) * (s ^ (q + 1 / 2) * s ^ (q + 1) * s ^ (-η)) +
          (y ^ (N - 1) * y ^ (N - 1) * y ^ (-η)) *
            (s ^ (q + 1 / 2) * s ^ (-(1 / 2 : ℝ)) * s ^ (-η))) := by ring
    _ = _ := by rw [hxEq, hyEq, hyEq2, hsEq, hsEq2]

end CriticalCollapse.O2Chain

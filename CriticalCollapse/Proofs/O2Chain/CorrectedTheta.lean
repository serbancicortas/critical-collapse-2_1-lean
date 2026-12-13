module

public import CriticalCollapse.Proofs.O2Chain.DampedWeight
public import CriticalCollapse.Proofs.O2Chain.ExponentMargins

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set MeasureTheory

/-- Graph node O2-D2 (BTHETA-RERUN §§1–4): multiply the full corrected
BTheta-prime envelope by the source damping majorant, including the radius
square-root ratio. The result has four explicit monomials, on the entire
integration interval. The source minimum and strict indicator are retained
until the cancellation; the false sharp BTheta indicator is never used. -/
theorem o2D2_correctedThetaProduct {x s a y q N : ℝ}
    (hx : 0 < x) (hs : 0 < s) (ha : 0 < a) (hy : 0 < y)
    (hsx : s ≤ x) (hp : 0 ≤ q + 2) :
    let X := x ^ (q + 2)
    let T := s ^ (q + 2)
    let Y := y ^ (2 * N - 1)
    Real.sqrt (s / x) * ((T + Y) * T / ((X + Y) ^ 2 * s)) *
      (s ^ (-(2 : ℝ)) + s ^ (-(1 / 2 : ℝ)) * y ^ (-3 * N) * min 1 ((Y / T) ^ 2) +
        (if Y < T then T⁻¹ ^ 2 * a ^ (-(1 / 2 : ℝ)) * y ^ (N - 1) *
          (s ^ (q + 1) + s ^ (-(1 / 2 : ℝ)) * y ^ (N - 1)) else 0)) ≤
      (x ^ (-(1 / 2 : ℝ)) / X) * s ^ (q - 1 / 2) +
      (2 * x ^ (-(1 / 2 : ℝ)) / X ^ 2 * y ^ (N - 2)) * s⁻¹ +
      (2 * x ^ (-(1 / 2 : ℝ)) / X ^ 2 * a ^ (-(1 / 2 : ℝ)) * y ^ (N - 1)) * s ^ (q + 1 / 2) +
      (2 * x ^ (-(1 / 2 : ℝ)) / X ^ 2 * a ^ (-(1 / 2 : ℝ)) * y ^ (2 * N - 2)) * s⁻¹ := by
  intro X T Y
  have hX : 0 < X := Real.rpow_pos_of_pos hx _
  have hT : 0 < T := Real.rpow_pos_of_pos hs _
  have hY : 0 < Y := Real.rpow_pos_of_pos hy _
  have hTX : T ≤ X := Real.rpow_le_rpow hs.le hsx hp
  have hroot : Real.sqrt (s / x) = s ^ (1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.div_rpow hs.le hx.le, Real.rpow_neg hx.le, div_eq_mul_inv]
  have hsA : s ^ (1 / 2 : ℝ) * T * s⁻¹ * s ^ (-(2 : ℝ)) = s ^ (q - 1 / 2) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hs, ← Real.rpow_add hs, ← Real.rpow_add hs]
    congr 1
    ring
  have hsB : s ^ (1 / 2 : ℝ) * s⁻¹ * s ^ (-(1 / 2 : ℝ)) = s⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hs, ← Real.rpow_add hs]
    norm_num
  have hsC : s ^ (1 / 2 : ℝ) * s⁻¹ * s ^ (q + 1) = s ^ (q + 1 / 2) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hs, ← Real.rpow_add hs]
    congr 1
    ring
  have hyB : Y ^ 2 * y ^ (-3 * N) = y ^ (N - 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le, ← Real.rpow_add hy]
    congr 1
    ring
  have hyC : y ^ (N - 1) * y ^ (N - 1) = y ^ (2 * N - 2) := by
    rw [← Real.rpow_add hy]
    congr 1
    ring
  have hnum := o2D2_correctedThetaWeight hX hY.le hT hTX hs
    (A := s ^ (-(2 : ℝ))) (B := s ^ (-(1 / 2 : ℝ)) * y ^ (-3 * N))
    (R := a ^ (-(1 / 2 : ℝ)) * y ^ (N - 1) *
      (s ^ (q + 1) + s ^ (-(1 / 2 : ℝ)) * y ^ (N - 1)))
    (by positivity) (by positivity) (by positivity)
  have hind : (if Y < T then T⁻¹ ^ 2 *
      (a ^ (-(1 / 2 : ℝ)) * y ^ (N - 1) *
        (s ^ (q + 1) + s ^ (-(1 / 2 : ℝ)) * y ^ (N - 1))) else 0) =
      (if Y < T then T⁻¹ ^ 2 * a ^ (-(1 / 2 : ℝ)) * y ^ (N - 1) *
        (s ^ (q + 1) + s ^ (-(1 / 2 : ℝ)) * y ^ (N - 1)) else 0) := by
    split_ifs <;> ring
  rw [hind] at hnum
  have hbound := mul_le_mul_of_nonneg_left hnum (Real.sqrt_nonneg (s / x))
  rw [hroot] at hbound
  calc
    _ ≤ (s ^ (1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ))) *
      (T / (X * s) * s ^ (-(2 : ℝ)) +
        2 * Y ^ 2 / (X ^ 2 * s) * (s ^ (-(1 / 2 : ℝ)) * y ^ (-3 * N)) +
        2 / (X ^ 2 * s) * (a ^ (-(1 / 2 : ℝ)) * y ^ (N - 1) *
          (s ^ (q + 1) + s ^ (-(1 / 2 : ℝ)) * y ^ (N - 1)))) := by
      simpa only [hroot, mul_assoc] using hbound
    _ = (x ^ (-(1 / 2 : ℝ)) / X) * (s ^ (1 / 2 : ℝ) * T * s⁻¹ * s ^ (-(2 : ℝ))) +
      (2 * x ^ (-(1 / 2 : ℝ)) / X ^ 2 * (Y ^ 2 * y ^ (-3 * N))) *
        (s ^ (1 / 2 : ℝ) * s⁻¹ * s ^ (-(1 / 2 : ℝ))) +
      (2 * x ^ (-(1 / 2 : ℝ)) / X ^ 2 * a ^ (-(1 / 2 : ℝ)) * y ^ (N - 1)) *
        (s ^ (1 / 2 : ℝ) * s⁻¹ * s ^ (q + 1)) +
      (2 * x ^ (-(1 / 2 : ℝ)) / X ^ 2 * a ^ (-(1 / 2 : ℝ)) *
        (y ^ (N - 1) * y ^ (N - 1))) *
        (s ^ (1 / 2 : ℝ) * s⁻¹ * s ^ (-(1 / 2 : ℝ))) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = _ := by rw [hsA, hsB, hsC, hyB, hyC]

/-- Graph node O2-D2 (BTHETA-RERUN §§3–4): all three spare V powers
are at least one uniformly for n>=4 and the full source similarity range.
The x exponents, including the allowed logarithmic loss, stay below nine. -/
theorem o2D2_correctedThetaMargins {N q θ : ℝ}
    (hN : 4 ≤ N) (hq : (7 / 8 : ℝ) ≤ q) (hq1 : q ≤ 1)
    (hθ1 : θ ≤ 1 / 3) :
    1 ≤ N - 2 - 2 * N * θ / (q + 2) ∧
    1 ≤ N - 1 - N / (q + 2) ∧
    1 ≤ 2 * N - 2 - (1 + 2 * θ) * N / (q + 2) ∧
    2 * q + 9 / 2 ≤ 9 ∧ q + 3 + θ ≤ 9 := by
  have hp : 0 < q + 2 := by linarith
  have hN0 : 0 ≤ N := by linarith
  have hNt := mul_le_mul_of_nonneg_left hθ1 hN0
  have hqN : (23 / 8 : ℝ) * (N - 3) ≤ (q + 2) * (N - 3) := by gcongr <;> linarith
  have hqN2 : (23 / 8 : ℝ) * (N - 2) ≤ (q + 2) * (N - 2) := by gcongr <;> linarith
  have hqN3 : (23 / 8 : ℝ) * (2 * N - 3) ≤ (q + 2) * (2 * N - 3) := by gcongr <;> linarith
  refine ⟨?_, ?_, ?_, by linarith, by linarith⟩
  · have h : 2 * N * θ / (q + 2) ≤ N - 3 :=
      (div_le_iff₀ hp).mpr (by nlinarith only [hNt, hqN, hN])
    linarith
  · have h : N / (q + 2) ≤ N - 2 :=
      (div_le_iff₀ hp).mpr (by nlinarith only [hqN2, hN])
    linarith
  · have h : (1 + 2 * θ) * N / (q + 2) ≤ 2 * N - 3 :=
      (div_le_iff₀ hp).mpr (by nlinarith only [hNt, hqN3, hN])
    linarith

end CriticalCollapse.O2Chain

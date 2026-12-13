module

public import Mathlib

@[expose] public section

namespace CriticalCollapse
namespace Alg30

/-- Source: and the amended RR-BDL contract. These are the
pointwise null derivatives used by the two Bondi conversion formulas. -/
structure RRBDLJet where
  fv : ℝ
  fev : ℝ
  rv : ℝ
  rev : ℝ
  fvv : ℝ
  fevv : ℝ
  rvv : ℝ
  revv : ℝ

/-- First area-radius derivative from the source conversion formula (P63 L.896). -/
noncomputable def rrDr (f1 b : ℝ) : ℝ := f1 / b

/-- Second area-radius derivative from the source conversion formula (P63 L.897). -/
noncomputable def rrDr2 (f1 f2 r2 b : ℝ) : ℝ := f2 / b ^ 2 - r2 * f1 / b ^ 3

/-- Graph node RR-BDL: exact first derivative
quotient difference for arbitrary nonzero radial derivatives. -/
theorem rrBdl_identity1 (x : RRBDLJet) (hb : x.rv ≠ 0) (he : x.rev ≠ 0) :
    rrDr x.fev x.rev - rrDr x.fv x.rv =
      (x.fev - x.fv) / x.rev - x.fv * (x.rev - x.rv) / (x.rv * x.rev) := by
  simp only [rrDr]
  field_simp
  ring

/-- Graph node RR-BDL: exact second derivative
quotient difference for arbitrary nonzero radial derivatives. -/
theorem rrBdl_identity2 (x : RRBDLJet) (hb : x.rv ≠ 0) (he : x.rev ≠ 0) :
    rrDr2 x.fev x.fevv x.revv x.rev - rrDr2 x.fv x.fvv x.rvv x.rv =
      (x.fevv - x.fvv) / x.rev ^ 2
      - x.fvv * (x.rev - x.rv) * (x.rv + x.rev) / (x.rv ^ 2 * x.rev ^ 2)
      - (x.revv - x.rvv) * x.fev / x.rev ^ 3
      - x.rvv * (x.fev - x.fv) / x.rev ^ 3
      + x.rvv * x.fv * (x.rev - x.rv) * (x.rv ^ 2 + x.rv * x.rev + x.rev ^ 2) /
        (x.rv ^ 3 * x.rev ^ 3) := by
  simp only [rrDr2]
  field_simp
  ring

/-- Graph node RR-BDL: the first derivative bound
with the source's absolute constants. -/
theorem rrBdl_bound1 (x : RRBDLJet) (hb : 1 / 4 ≤ x.rv) (he : 1 / 4 ≤ x.rev) :
    |rrDr x.fev x.rev - rrDr x.fv x.rv| ≤
      4 * |x.fev - x.fv| + 16 * |x.fv| * |x.rev - x.rv| := by
  have hr : 0 < x.rv := by linarith
  have hs : 0 < x.rev := by linarith
  rw [rrBdl_identity1 x (ne_of_gt hr) (ne_of_gt hs)]
  have ih : x.rev⁻¹ ≤ 4 := by
    rw [← one_div]
    exact (div_le_iff₀ hs).2 (by nlinarith [he])
  have ir : x.rv⁻¹ ≤ 4 := by
    rw [← one_div]
    exact (div_le_iff₀ hr).2 (by nlinarith [hb])
  have ih0 : 0 ≤ x.rev⁻¹ := inv_nonneg.mpr (le_of_lt hs)
  have ir0 : 0 ≤ x.rv⁻¹ := inv_nonneg.mpr (le_of_lt hr)
  rw [show (x.fev - x.fv) / x.rev = (x.fev - x.fv) * x.rev⁻¹ by ring,
      show x.fv * (x.rev - x.rv) / (x.rv * x.rev) =
        x.fv * (x.rev - x.rv) * x.rv⁻¹ * x.rev⁻¹ by field_simp]
  calc
    |(x.fev - x.fv) * x.rev⁻¹ - x.fv * (x.rev - x.rv) * x.rv⁻¹ * x.rev⁻¹|
      ≤ |(x.fev - x.fv) * x.rev⁻¹| + |x.fv * (x.rev - x.rv) * x.rv⁻¹ * x.rev⁻¹| := abs_sub _ _
    _ = |x.fev - x.fv| * x.rev⁻¹ +
        |x.fv| * |x.rev - x.rv| * x.rv⁻¹ * x.rev⁻¹ := by
      simp [abs_mul, abs_of_nonneg ih0, abs_of_nonneg ir0]
    _ ≤ 4 * |x.fev - x.fv| + 16 * |x.fv| * |x.rev - x.rv| := by
      have h1 := mul_le_mul_of_nonneg_left ih (abs_nonneg (x.fev - x.fv))
      have h2 := mul_le_mul_of_nonneg_left ir (abs_nonneg x.fv)
      have h3 := mul_le_mul_of_nonneg_left ih
        (mul_nonneg (abs_nonneg x.fv) (abs_nonneg (x.rev - x.rv)))
      nlinarith [mul_nonneg (abs_nonneg x.fv) (abs_nonneg (x.rev - x.rv))]

/-- Graph node RR-BDL: the second derivative
absolute bound with constants 16, 128, 64, 64 and 768. -/
theorem rrBdl_bound2 (x : RRBDLJet) (hb : 1 / 4 ≤ x.rv) (he : 1 / 4 ≤ x.rev) :
    |rrDr2 x.fev x.fevv x.revv x.rev - rrDr2 x.fv x.fvv x.rvv x.rv| ≤
      16 * |x.fevv - x.fvv| + 128 * |x.fvv| * |x.rev - x.rv|
        + 64 * |x.revv - x.rvv| * |x.fev| + 64 * |x.rvv| * |x.fev - x.fv|
        + 768 * |x.rvv| * |x.fv| * |x.rev - x.rv| := by
  have hr : 0 < x.rv := by linarith
  have hs : 0 < x.rev := by linarith
  have ir : x.rv⁻¹ ≤ 4 := by
    rw [← one_div]
    exact (div_le_iff₀ hr).2 (by nlinarith [hb])
  have is : x.rev⁻¹ ≤ 4 := by
    rw [← one_div]
    exact (div_le_iff₀ hs).2 (by nlinarith [he])
  have ir0 : 0 ≤ x.rv⁻¹ := inv_nonneg.mpr (le_of_lt hr)
  have is0 : 0 ≤ x.rev⁻¹ := inv_nonneg.mpr (le_of_lt hs)
  have ir2 : (x.rv⁻¹)^2 ≤ 16 := by nlinarith [sq_nonneg (4 - x.rv⁻¹)]
  have is2 : (x.rev⁻¹)^2 ≤ 16 := by nlinarith [sq_nonneg (4 - x.rev⁻¹)]
  have ir3 : (x.rv⁻¹)^3 ≤ 64 := by
    have h := mul_le_mul_of_nonneg_right ir2 ir0
    nlinarith
  have is3 : (x.rev⁻¹)^3 ≤ 64 := by
    have h := mul_le_mul_of_nonneg_right is2 is0
    nlinarith
  have hcoef2 : (x.rv + x.rev) / (x.rv^2 * x.rev^2) ≤ 128 := by
    have heq : (x.rv + x.rev) / (x.rv^2 * x.rev^2) =
        x.rv⁻¹ * (x.rev⁻¹)^2 + (x.rv⁻¹)^2 * x.rev⁻¹ := by
      field_simp
    rw [heq]
    have h1 := mul_le_mul_of_nonneg_left is2 ir0
    have h2 := mul_le_mul_of_nonneg_left ir2 is0
    nlinarith
  have hcoef5 : (x.rv^2 + x.rv*x.rev + x.rev^2) / (x.rv^3*x.rev^3) ≤ 768 := by
    have heq : (x.rv^2 + x.rv*x.rev + x.rev^2) / (x.rv^3*x.rev^3) =
        x.rv⁻¹*(x.rev⁻¹)^3 + (x.rv⁻¹)^2*(x.rev⁻¹)^2 + (x.rv⁻¹)^3*x.rev⁻¹ := by
      field_simp
    rw [heq]
    have h1 := mul_le_mul_of_nonneg_left is3 ir0
    have h2 := mul_le_mul_of_nonneg_left ir2 (sq_nonneg (x.rev⁻¹))
    have h3 := mul_le_mul_of_nonneg_left ir3 is0
    nlinarith
  let A := (x.fevv - x.fvv) / x.rev^2
  let B := x.fvv * (x.rev - x.rv) * (x.rv + x.rev) / (x.rv^2 * x.rev^2)
  let C := (x.revv - x.rvv) * x.fev / x.rev^3
  let D := x.rvv * (x.fev - x.fv) / x.rev^3
  let E := x.rvv * x.fv * (x.rev - x.rv) *
    (x.rv^2 + x.rv*x.rev + x.rev^2) / (x.rv^3 * x.rev^3)
  have hA : |A| ≤ 16 * |x.fevv - x.fvv| := by
    dsimp [A]
    rw [abs_div, abs_of_pos (pow_pos hs _)]
    have hcoef : 1 / x.rev^2 ≤ 16 := by
      rw [one_div, ← inv_pow]
      exact is2
    have hp := mul_le_mul_of_nonneg_left hcoef (abs_nonneg (x.fevv - x.fvv))
    calc
      |x.fevv - x.fvv| / x.rev^2 = (1 / x.rev^2) * |x.fevv - x.fvv| := by ring
      _ ≤ 16 * |x.fevv - x.fvv| := by nlinarith
  have hB : |B| ≤ 128 * |x.fvv| * |x.rev - x.rv| := by
    dsimp [B]
    rw [abs_div, abs_of_pos (mul_pos (pow_pos hr _) (pow_pos hs _)), abs_mul, abs_mul,
      abs_of_pos (add_pos hr hs)]
    have hprod : 0 ≤ |x.fvv| * |x.rev - x.rv| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    have hp := mul_le_mul_of_nonneg_left hcoef2 hprod
    calc
      |x.fvv| * |x.rev - x.rv| * (x.rv+x.rev) / (x.rv^2*x.rev^2) =
        |x.fvv| * |x.rev-x.rv| * ((x.rv+x.rev)/(x.rv^2*x.rev^2)) := by ring
      _ ≤ 128 * |x.fvv| * |x.rev-x.rv| := by nlinarith
  have hC : |C| ≤ 64 * |x.revv-x.rvv| * |x.fev| := by
    dsimp [C]
    rw [abs_div, abs_of_pos (pow_pos hs _), abs_mul]
    have hcoef : 1 / x.rev^3 ≤ 64 := by
      rw [one_div, ← inv_pow]
      -- Expand the cube as inverse times inverse squared.
      calc
        (x.rev⁻¹)^2 * x.rev⁻¹ ≤ 16 * 4 := mul_le_mul is2 is is0 (by norm_num)
        _ = 64 := by norm_num
    have hprod := mul_nonneg (abs_nonneg (x.revv-x.rvv)) (abs_nonneg x.fev)
    have hp := mul_le_mul_of_nonneg_left hcoef hprod
    calc
      |x.revv-x.rvv| * |x.fev| / x.rev^3 =
        (1/x.rev^3) * (|x.revv-x.rvv| * |x.fev|) := by ring
      _ ≤ 64 * |x.revv-x.rvv| * |x.fev| := by nlinarith
  have hD : |D| ≤ 64 * |x.rvv| * |x.fev-x.fv| := by
    dsimp [D]
    rw [abs_div, abs_of_pos (pow_pos hs _), abs_mul]
    have hcoef : 1 / x.rev^3 ≤ 64 := by
      rw [one_div, ← inv_pow]
      calc
        (x.rev⁻¹)^2 * x.rev⁻¹ ≤ 16 * 4 := mul_le_mul is2 is is0 (by norm_num)
        _ = 64 := by norm_num
    have hprod := mul_nonneg (abs_nonneg x.rvv) (abs_nonneg (x.fev-x.fv))
    have hp := mul_le_mul_of_nonneg_left hcoef hprod
    calc
      |x.rvv| * |x.fev-x.fv| / x.rev^3 =
        (1/x.rev^3) * (|x.rvv| * |x.fev-x.fv|) := by ring
      _ ≤ 64 * |x.rvv| * |x.fev-x.fv| := by nlinarith
  have hE : |E| ≤ 768 * |x.rvv| * |x.fv| * |x.rev-x.rv| := by
    dsimp [E]
    rw [abs_div, abs_of_pos (mul_pos (pow_pos hr _) (pow_pos hs _)), abs_mul, abs_mul, abs_mul]
    have hpoli : 0 ≤ x.rv^2 + x.rv*x.rev + x.rev^2 := by positivity
    rw [abs_of_nonneg hpoli]
    have hprod : 0 ≤ |x.rvv| * |x.fv| * |x.rev-x.rv| := by positivity
    have hp := mul_le_mul_of_nonneg_left hcoef5 hprod
    calc
      |x.rvv| * |x.fv| * |x.rev-x.rv| *
        (x.rv^2+x.rv*x.rev+x.rev^2) / (x.rv^3*x.rev^3) =
        |x.rvv| * |x.fv| * |x.rev-x.rv| *
          ((x.rv^2+x.rv*x.rev+x.rev^2)/(x.rv^3*x.rev^3)) := by ring
      _ ≤ 768 * |x.rvv| * |x.fv| * |x.rev-x.rv| := by nlinarith
  have absAdd (a b : ℝ) : |a+b| ≤ |a|+|b| := by
    simpa [sub_eq_add_neg] using (abs_sub a (-b))
  have htriangle : |A-B-C-D+E| ≤ |A|+|B|+|C|+|D|+|E| := by
    have h1 : |A-B| ≤ |A|+|B| := by simpa [sub_eq_add_neg, abs_neg] using absAdd A (-B)
    have h2 : |A-B-C| ≤ |A-B|+|C| := by simpa [sub_eq_add_neg, abs_neg] using absAdd (A-B) (-C)
    have h3 : |A-B-C-D| ≤ |A-B-C|+|D| := by simpa [sub_eq_add_neg, abs_neg] using absAdd (A-B-C) (-D)
    have h4 : |A-B-C-D+E| ≤ |A-B-C-D|+|E| := absAdd (A-B-C-D) E
    nlinarith
  rw [rrBdl_identity2 x (ne_of_gt hr) (ne_of_gt hs)]
  change |A-B-C-D+E| ≤ _
  calc
    |A-B-C-D+E| ≤ |A|+|B|+|C|+|D|+|E| := htriangle
    _ ≤ _ := by nlinarith [hA,hB,hC,hD,hE]

end Alg30
end CriticalCollapse

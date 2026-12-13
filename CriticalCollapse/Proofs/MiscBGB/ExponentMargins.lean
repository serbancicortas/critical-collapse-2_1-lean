module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

@[expose] public section

namespace CriticalCollapse.MiscBGB

/-- S2-K20 proof intermediate: the exact
uniform exponent margins after writing t=1/n. The eight monomial
weights attain their worst bounds at n=4. -/
theorem s2K20_monomialMargins {t : ℝ} (ht : 0 ≤ t) (ht4 : t ≤ 1 / 4) :
    let a := 1 - t / 2
    7 / 8 ≤ a ∧ a ≤ 1 ∧
    (69 / 64 : ℝ) ≤ (1 - t) * (a + 2) / 2 ∧
    (23 / 32 : ℝ) ≤ (1 - 2 * t) * (a + 2) / 2 ∧
    (23 / 64 : ℝ) ≤ (1 - 3 * t) * (a + 2) / 2 ∧
    (161 / 64 : ℝ) ≤ (2 - t) * (a + 2) / 2 ∧
    (69 / 32 : ℝ) ≤ (2 - 2 * t) * (a + 2) / 2 ∧
    (115 / 64 : ℝ) ≤ (2 - 3 * t) * (a + 2) / 2 ∧
    (37 / 64 : ℝ) ≤ (1 - t) * (a + 2) / 2 - 1 / 2 ∧
    (7 / 32 : ℝ) ≤ (1 - 2 * t) * (a + 2) / 2 - 1 / 2 := by
  dsimp only
  have hsq := sq_nonneg (t - 1 / 4)
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor <;> nlinarith

/-- S2-K20 proof intermediate: exact
rational bookkeeping for the worst gamma, scalar and gamma-bar slopes.
The gamma exponent is -705/64, and all three exceed -12. -/
theorem s2K20_sharpArithmetic :
    let phi1 : ℝ := 37 / 64
    let phi2 : ℝ := 7 / 32
    let phi3 : ℝ := -9 / 64
    let r1 : ℝ := 161 / 64
    let r2 : ℝ := 69 / 32
    let r3 : ℝ := 115 / 64
    let drPhi := phi1 - 3
    let dr2Phi := min (phi2 - 6) (phi1 + r2 - 9)
    let dr3Phi := min (phi3 - 9)
      (min (phi2 + r2 - 12) (min (phi1 + r3 - 12) (phi1 + 2 * r2 - 15)))
    let B := 1 + 2 * drPhi
    let B1 := min (2 * drPhi) (1 + drPhi + dr2Phi)
    let B2 := min (drPhi + dr2Phi)
      (min (1 + 2 * dr2Phi) (1 + drPhi + dr3Phi))
    let drGamma := -2 + B
    let dr2Gamma := -2 + min (2 * B) B1
    let dr3Gamma := -2 + min (3 * B) (min (B + B1) B2)
    dr3Gamma + r1 = -705 / 64 ∧
    dr3Phi + r1 = -243 / 32 ∧
    min drGamma (1 + dr2Gamma) + r1 = -395 / 64 ∧
    -12 ≤ dr3Gamma + r1 ∧ -12 ≤ dr3Phi + r1 ∧
    -12 ≤ min drGamma (1 + dr2Gamma) + r1 := by
  norm_num

/-- S2-K20 proof intermediate: once
the required slope is bounded by U^(-12), both advertised exponents
20 and 100 follow with the same constant on 0<U<=1. -/
theorem s2K20_weakenPowers {U C x : ℝ} (hU : 0 < U) (hU1 : U ≤ 1)
    (hC : 0 ≤ C) (hx : |x| ≤ C * U ^ (-12 : ℝ)) :
    |x| ≤ C * U ^ (-20 : ℝ) ∧ |x| ≤ C * U ^ (-100 : ℝ) := by
  constructor
  · exact hx.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hU hU1 (by norm_num)) hC)
  · exact hx.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hU hU1 (by norm_num)) hC)

end CriticalCollapse.MiscBGB

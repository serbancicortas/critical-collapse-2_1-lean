module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.MiscBGA

/-- Helper for Graph node BTHETA:
the all-range weight bound, with no restriction on which side of X'=Y
contains the point. -/
theorem btheta_weight_all {X Xp Y s : ℝ}
    (hX : 0 < X) (hXp : 0 ≤ Xp) (hY : 0 ≤ Y) (hs : 0 < s) (hXpX : Xp ≤ X) :
    (Xp + Y) * Xp / ((X + Y) ^ 2 * s) ≤ Xp / (X * s) := by
  have hXY : 0 < X + Y := by linarith
  calc
    _ ≤ (X + Y) * Xp / ((X + Y) ^ 2 * s) := by
      gcongr
    _ = Xp / ((X + Y) * s) := by field_simp
    _ ≤ Xp / (X * s) := by gcongr; linarith

/-- Helper for Graph node BTHETA:
on the saturated range the weight is bounded by 2X'²/(X²s), which
also gives the source's weaker coefficient four. -/
theorem btheta_weight_saturated {X Xp Y s : ℝ}
    (hX : 0 < X) (hXp : 0 ≤ Xp) (hY : 0 ≤ Y) (hs : 0 < s) (hsat : Y ≤ Xp) :
    (Xp + Y) * Xp / ((X + Y) ^ 2 * s) ≤ 2 * Xp ^ 2 / (X ^ 2 * s) := by
  have hn : (Xp + Y) * Xp ≤ 2 * Xp ^ 2 := by nlinarith
  have hXY : 0 < X + Y := by linarith
  calc
    _ ≤ (2 * Xp ^ 2) / ((X + Y) ^ 2 * s) := by gcongr
    _ ≤ (2 * Xp ^ 2) / (X ^ 2 * s) := by gcongr; linarith

/-- Helper for Graph node BTHETA:
the spare powers of V are strictly positive for every allowed n,c²,theta.
This verifies the margins independently of epsilon or the initial cone. -/
theorem btheta_exponentMargins {n d theta : ℝ}
    (hn : 4 ≤ n) (hd0 : 7 / 8 ≤ d) (hd1 : d < 1) (ht : theta ≤ 1 / 3) :
    1 ≤ n - 2 - 2 * n * theta / (d + 2) ∧
    1 < n - 1 - n / (d + 2) ∧
    1 ≤ 2 * n - 2 - (1 + 2 * theta) * n / (d + 2) ∧
    2 * d + 9 / 2 < 9 ∧
    -(13 / 2 : ℝ) ≤ d + 3 / 2 - 5 * n * (d + 2) / (2 * n - 1) := by
  have hden : 0 < d + 2 := by linarith
  have htheta : 2 * n * theta ≤ 2 * n / 3 := by
    nlinarith [mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ 2 * n)]
  have h1 : 2 * n * theta ≤ (n - 3) * (d + 2) := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ n - 3) (sub_nonneg.mpr hd0)]
  have h1' := (div_le_iff₀ hden).mpr h1
  have h2 : n < (n - 2) * (d + 2) := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ n - 2) (sub_nonneg.mpr hd0)]
  have h2' := (div_lt_iff₀ hden).mpr h2
  have h3 : (1 + 2 * theta) * n ≤ (2 * n - 3) * (d + 2) := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ 2 * n - 3) (sub_nonneg.mpr hd0)]
  have h3' := (div_le_iff₀ hden).mpr h3
  have h5 : 5 * n * (d + 2) ≤ (d + 8) * (2 * n - 1) := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - d) (by linarith : 0 ≤ 3 * n + 1)]
  have h5' := (div_le_iff₀ (by linarith : 0 < 2 * n - 1)).mpr h5
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Helper for Graph node BTHETA:
absorb every remaining spare positive V power and weaker u singularity
into V u^(-9), with coefficient one. -/
theorem btheta_absorbPowers {U V p A : ℝ}
    (hU : 0 < U) (hU1 : U ≤ 1) (hV : 0 < V) (hV1 : V ≤ 1)
    (hp : 1 ≤ p) (hA : A ≤ 9) :
    V ^ p * U ^ (-A) ≤ V * U ^ (-9 : ℝ) := by
  have hvp : V ^ p ≤ V := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hV hV1 hp
  have hua : U ^ (-A) ≤ U ^ (-9 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hU hU1 (by linarith)
  exact mul_le_mul hvp hua (Real.rpow_nonneg hU.le _) hV.le

end CriticalCollapse.MiscBGA

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

@[expose] public section
namespace CriticalCollapse.P66ExtB
open Set

/-- Graph node P66-JAC (P66-CLOSE §2.2, Step 4): the sharp coefficient
22 in the third inverse-coordinate derivative, from the two background
log-gamma derivative bounds. This is the numerical estimate in J3. -/
theorem jacobianThird_bound {ε κ A t J p q : ℝ}
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hκ : 0 ≤ κ)
    (hJ : |J| ≤ κ) (hp : |p| ≤ 2 * A ^ 2 * t)
    (hq : |q| ≤ 3 * A ^ 4 * t ^ 2) :
    |ε * (2 - ε) * J ^ 3 * (2 * (ε * (2 - ε)) * p ^ 2 + q)| ≤
      22 * ε * κ ^ 3 * A ^ 4 * t ^ 2 := by
  have hs : 0 ≤ ε * (2 - ε) := mul_nonneg hε (by linarith)
  have hs1 : ε * (2 - ε) ≤ 1 := by nlinarith [sq_nonneg (ε - 1)]
  have hs2 : ε * (2 - ε) ≤ 2 * ε := by nlinarith [sq_nonneg ε]
  have hp2 : p ^ 2 ≤ 4 * A ^ 4 * t ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg p) hp 2
    rw [sq_abs] at h
    nlinarith [h]
  have hinner : |2 * (ε * (2 - ε)) * p ^ 2 + q| ≤ 11 * A ^ 4 * t ^ 2 := by
    calc
      _ ≤ |2 * (ε * (2 - ε)) * p ^ 2| + |q| := abs_add_le _ _
      _ = 2 * (ε * (2 - ε)) * p ^ 2 + |q| := by
        rw [abs_of_nonneg (by positivity)]
      _ ≤ 2 * 1 * (4 * A ^ 4 * t ^ 2) + 3 * A ^ 4 * t ^ 2 := by gcongr
      _ = _ := by ring
  calc
    _ = (ε * (2 - ε)) * |J| ^ 3 * |2 * (ε * (2 - ε)) * p ^ 2 + q| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_pow]
    _ ≤ (2 * ε) * κ ^ 3 * (11 * A ^ 4 * t ^ 2) := by gcongr
    _ = _ := by ring


end CriticalCollapse.P66ExtB

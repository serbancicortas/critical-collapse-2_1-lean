module

public import CriticalCollapse.Proofs.AxcK3.LemmaK

@[expose] public section

namespace CriticalCollapse.AxcC1F

open Set MeasureTheory

/-- Graph node GT-AXC#c1-solution (CTMAIN-ORDER B.3
L.266-L.280): Lemma K has exactly the perturbative shape asserted by
. On the source range 0 <= kappa <= 1/50 the explicit linear
majorant (pi/2-1)(1+40 kappa/3)+40 kappa/3 is strictly less than one.
The flat constant is the exact improper integral, not a numerical input. -/
theorem gtAxcC1Solution_kernel {κ : ℝ} (hκ : κ ∈ Icc (0 : ℝ) (1 / 50)) :
    (∫ t in Ioi (0 : ℝ), (Real.sqrt (1 + t) - Real.sqrt t) / (2 * (1 + t))) =
        Real.pi / 2 - 1 ∧
      AxcK.axcLambda κ ≤ (Real.pi / 2 - 1) * (1 + 40 * κ / 3) + 40 * κ / 3 ∧
      (Real.pi / 2 - 1) * (1 + 40 * κ / 3) + 40 * κ / 3 < 1 := by
  have hκ0 : 0 ≤ κ := hκ.1
  have hC : 0 ≤ Real.pi / 2 - 1 := by linarith [Real.pi_gt_three]
  have hCupper : Real.pi / 2 - 1 < 4 / 7 := by linarith [Real.pi_lt_d4]
  have hz : 0 ≤ 20 * κ / 3 := by positivity
  have hz1 : |20 * κ / 3| ≤ (1 : ℝ) := by
    rw [abs_of_nonneg hz]
    linarith [hκ.2]
  have hexp : Real.exp (20 * κ / 3) ≤ 1 + 40 * κ / 3 := by
    have hh := (le_abs_self (Real.exp (20 * κ / 3) - 1)).trans
      (Real.abs_exp_sub_one_le hz1)
    rw [abs_of_nonneg hz] at hh
    linarith
  have hbase : 0 ≤ Real.pi / 2 - 1 + 4 * κ / 3 := by positivity
  have hquad : κ * κ ≤ κ / 50 := by
    have hh := mul_le_mul_of_nonneg_left hκ.2 hκ.1
    nlinarith
  have hlambda := AxcK3Verified.gtAxcK4.2.2.2.1 κ ⟨hκ.1, by linarith [hκ.2]⟩
  have hprod := mul_le_mul_of_nonneg_right hexp hbase
  have hmajor : (1 + 40 * κ / 3) * (Real.pi / 2 - 1 + 4 * κ / 3) ≤
      (Real.pi / 2 - 1) * (1 + 40 * κ / 3) + 40 * κ / 3 := by
    nlinarith
  refine ⟨AxcK3Verified.gtAxcK4.1, hlambda.trans (hprod.trans hmajor), ?_⟩
  have hmul := mul_lt_mul_of_pos_right hCupper (by positivity : 0 < 1 + 40 * κ / 3)
  nlinarith [hκ.2]

end CriticalCollapse.AxcC1F

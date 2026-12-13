module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.EpsChainB

/-- Graph node P:region-ii-epsilon-part-1-proposition#improve-a1-a2-energy,
exponent consistency at source L.2583: the printed A1 power exceeds
`2-alpha` throughout the reviewed eta range of RR-O2 §0. This is only the
numerical consistency step, not the energy inequality. -/
theorem energyExponent_gt_two_sub_alpha {n : ℕ} (hn : 4 ≤ n)
    {c η : ℝ} (hc : c^2 = 1-1/(2*(n : ℝ)))
    (hη : η ≤ (2-c^2*(c^2+1))/40) :
    2-((8*(n : ℝ)-1)/(2*(n : ℝ)^2))-2*η > 2-c^2*(c^2+1) := by
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hn2 : (0 : ℝ) < (n : ℝ)^2 := sq_pos_of_pos hn0
  have hnne : (n : ℝ) ≠ 0 := ne_of_gt hn0
  have hc0 : 0 ≤ c^2 := sq_nonneg c
  have ha : 0 ≤ c^2*(c^2+1) := mul_nonneg hc0 (by positivity)
  have he : η ≤ 1/20 := by linarith
  have hα : c^2*(c^2+1) = 2-3/(2*(n : ℝ))+1/(4*(n : ℝ)^2) := by
    rw [hc]
    field_simp
    ring
  rw [hα]
  have hprod : 0 ≤ ((n : ℝ)-4)*((n : ℝ)-4) := mul_self_nonneg _
  apply (mul_lt_mul_iff_of_pos_right (show (0 : ℝ) < 20*(n : ℝ)^2 by positivity)).mp
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right he hn2.le]

/-- Graph node P:region-ii-epsilon-part-1-proposition#improve-a1-a2-energy,
RR-63D-64C1 §2: the stronger energy power can be weakened to the printed
A1 power when `4 theta <= 2 eta`. -/
theorem energyExponent_margin {n : ℕ} (hn : 1 ≤ n) {θ η : ℝ}
    (hθη : 4*θ ≤ 2*η) :
    2-(8*(n : ℝ)-1)/(2*(n : ℝ)^2)-2*η ≤
      2-(8*(n : ℝ)-1)/(4*(n : ℝ)^2)-4*θ := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hfrac : 0 ≤ (8*(n : ℝ)-1)/(4*(n : ℝ)^2) := div_nonneg (by linarith) (by positivity)
  have heq : (8*(n : ℝ)-1)/(2*(n : ℝ)^2) =
      2*((8*(n : ℝ)-1)/(4*(n : ℝ)^2)) := by ring
  rw [heq]
  linarith

/-- Graph node P:region-ii-epsilon-part-1-proposition#improve-a1-a2-energy,
RR-63D-64C1 §2: increasing the power decreases the bound at `0 < |u| <= 1`.
This supplies the bound conversion after the stronger energy estimate is
proved; it assumes no energy estimate itself. -/
theorem energyWeight_weaken {x p q C ε : ℝ} (hx : 0 < x) (hx1 : x ≤ 1)
    (hpq : p ≤ q) (hC : 0 ≤ C) :
    C*ε^2*x^q ≤ C*ε^2*x^p := by
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hx hx1 hpq)
    (mul_nonneg hC (sq_nonneg ε))

end CriticalCollapse.EpsChainB

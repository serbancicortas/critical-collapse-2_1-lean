module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Tactic

@[expose] public section
namespace CriticalCollapse.P66ExtB

/-- Graph node P66-APP ( §5): the smallest endpoint
remainder exponent is at least 14/23 for every integer n>=4. This is the
numerical endpoint component, not the actual P52P application theorem. -/
theorem p66App_endpointExponent (n : ℕ) (hn : 4 ≤ n) :
    (14/23 : ℝ) ≤ (n : ℝ)-2-(n : ℝ)/(((2*(n : ℝ)-1)/(2*(n : ℝ)))+2) := by
  have hN : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hN0 : (0 : ℝ) < n := by linarith
  have hden : (0 : ℝ) < 6*n-1 := by linarith
  have he : ((2*(n : ℝ)-1)/(2*(n : ℝ)))+2 = (6*(n : ℝ)-1)/(2*(n : ℝ)) := by
    field_simp
    ring
  rw [he,div_div_eq_mul_div]
  have hid : (n : ℝ)-2-(n : ℝ)*(2*n)/(6*n-1) =
      (4*(n : ℝ)^2-13*n+2)/(6*n-1) := by
    apply (eq_div_iff hden.ne').2
    rw [sub_mul,div_mul_cancel₀ _ hden.ne']
    ring
  rw [hid]
  apply (le_div_iff₀ hden).2
  nlinarith [mul_nonneg (sub_nonneg.mpr hN) (show (0 : ℝ) ≤ 92*n-15 by linarith)]

/-- Graph node P66-APP ( §5): all positive-power
endpoint remainders have their claimed value zero and are continuous there.
This applies in particular to the exponent bounded below by 14/23. -/
theorem p66App_remainder_at_zero {θ : ℝ} (hθ : 0 < θ) :
    (0 : ℝ)^θ = 0 ∧ ContinuousAt (fun w : ℝ => |w|^θ) 0 := by
  refine ⟨Real.zero_rpow hθ.ne',?_⟩
  have hc : Continuous (fun w : ℝ => |w|^θ) :=
    (Real.continuous_rpow_const hθ.le).comp continuous_abs
  exact hc.continuousAt

end CriticalCollapse.P66ExtB

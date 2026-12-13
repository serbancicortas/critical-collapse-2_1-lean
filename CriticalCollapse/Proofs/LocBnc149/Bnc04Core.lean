module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
A one-dimensional positivity fact used to pass from a positive
characteristic derivative and zero centre value to positivity away from the centre.
Source use: L.81–84.
-/

@[expose] public section

namespace CriticalCollapse.LocBnc149

/-- A continuously differentiable function with positive derivative in the interval's interior
is strictly increasing on the closed interval. This is the one-dimensional ingredient in the
positivity step of BNC-04. -/
theorem bnc04_strictMonoOn_Icc {a b : ℝ} {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, 0 < deriv f x) :
    StrictMonoOn f (Set.Icc a b) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc a b) hcont
  intro x hx
  have hx' : x ∈ Set.Ioo a b := by simpa [interior_Icc] using hx
  exact hderiv x hx'

/-- If the centre value is zero and the characteristic derivative is positive, then the value
at every strictly later point is positive. -/
theorem bnc04_positiveAfterCentre {a b : ℝ} {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, 0 < deriv f x)
    (hzero : f a = 0) {x : ℝ} (hx : x ∈ Set.Icc a b) (hax : a < x) :
    0 < f x := by
  have hmono := bnc04_strictMonoOn_Icc hcont hderiv
  have ha : a ∈ Set.Icc a b := ⟨le_rfl, le_of_lt (lt_of_lt_of_le hax hx.2)⟩
  have hlt := hmono ha hx hax
  rw [hzero] at hlt
  exact hlt

end CriticalCollapse.LocBnc149

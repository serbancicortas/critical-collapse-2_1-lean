module

public import Mathlib.Analysis.Calculus.FDeriv.Basic

@[expose] public section

namespace CriticalCollapse

/-- The partial derivative `∂_u f` at `p` of a function of the double-null coordinates `(u, v)`,
taken within the set `D`. When `D` has unique derivatives (e.g. a relatively open subset of a
closed triangle) and `f` is `C¹` within `D`, this is the continuous extension of the classical
partial derivative, also at centre points and corners where `(1,0)` points out of `D`. -/
noncomputable def partialU (D : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderivWithin ℝ f D p (1, 0)

end CriticalCollapse

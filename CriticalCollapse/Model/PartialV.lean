module

public import Mathlib.Analysis.Calculus.FDeriv.Basic

@[expose] public section

namespace CriticalCollapse

/-- The partial derivative `∂_v f` at `p` of a function of the double-null coordinates `(u, v)`,
taken within the set `D`. When `D` has unique derivatives (e.g. a relatively open subset of a
closed triangle) and `f` is `C¹` within `D`, this is the continuous extension of the classical
partial derivative, also on the edge `v = const` and at corners where `(0,1)` points out of `D`. -/
noncomputable def partialV (D : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderivWithin ℝ f D p (0, 1)

end CriticalCollapse

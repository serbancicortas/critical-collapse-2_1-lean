module

public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace CriticalCollapse

/-- The constant `α = c² (c² + 1)` of Proposition 3.1 (paper L.909). -/
def alphaC (c : ℝ) : ℝ :=
  c ^ 2 * (c ^ 2 + 1)

end CriticalCollapse

module

public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace CriticalCollapse

/-- The constant `z = -2 - 1/(2 c²)` of Proposition 3.1 (paper L.909). -/
noncomputable def zC (c : ℝ) : ℝ :=
  -2 - 1 / (2 * c ^ 2)

end CriticalCollapse

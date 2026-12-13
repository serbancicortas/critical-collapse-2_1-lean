module

public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace CriticalCollapse

/-- The line carrying the centre `Γ` in the model double-null gauge, `Γ = {u = v}`. -/
def centerLine : Set (ℝ × ℝ) :=
  {p | p.1 = p.2}

end CriticalCollapse

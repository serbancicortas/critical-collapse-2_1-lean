module

public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace CriticalCollapse

/-- The backward light cone `C₀⁻ = {(u, 0) : u_in ≤ u < 0}` of `b_Γ` (paper L.1230–1232,
`definition of C0- in section`), as a subset of the `(u, V)` plane (`V = 0` exactly when
`v = 0`). -/
def coneC0Minus (uIn : ℝ) : Set (ℝ × ℝ) :=
  {p | uIn ≤ p.1 ∧ p.1 < 0 ∧ p.2 = 0}

end CriticalCollapse

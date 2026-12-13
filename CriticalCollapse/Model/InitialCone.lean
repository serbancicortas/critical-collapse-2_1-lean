module

public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace CriticalCollapse

/-- The finite initial outgoing cone `C_in^+ = {u = u_in, 0 ≤ r ≤ r_in}` of Theorem 1.1 in the
model double-null gauge: `u_in = 0` and `r = v / 2` along the cone, so the cone is
`{0} × [0, 2 r_in]`. -/
def initialCone (rIn : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 = 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ 2 * rIn}

end CriticalCollapse

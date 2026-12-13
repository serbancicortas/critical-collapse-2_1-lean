module

public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace CriticalCollapse

/-- The domain of dependence of the finite initial cone in the model double-null gauge:
the closed triangle `{(u, v) : 0 ≤ u ≤ v ≤ 2 r_in}`. The initial outgoing cone is `u = 0`, the
centre `Γ` is the diagonal `u = v`, and `v = 2 r_in` is the ingoing null cone from the outer
endpoint of the initial cone. -/
def domainOfDependence (rIn : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 2 * rIn}

end CriticalCollapse

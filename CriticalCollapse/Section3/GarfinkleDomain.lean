module

public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace CriticalCollapse

/-- The domain `D₀ = {(u, v) : u ≤ v < 0}` of the Garfinkle approximation (paper L.994), in a
centre-normalized double-null gauge with centre `Γ = {u = v}`. -/
def garfinkleDomain : Set (ℝ × ℝ) :=
  {p | p.1 ≤ p.2 ∧ p.2 < 0}

end CriticalCollapse

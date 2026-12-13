module

public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace CriticalCollapse

/-- The centre triangle `D_{u_in, v₀} = {(u, v) : u_in ≤ u ≤ v ≤ v₀}` of Proposition 2.1, in a
centre-normalized double-null gauge (centre `Γ = {u = v}`). -/
def centerTriangle (uIn v₀ : ℝ) : Set (ℝ × ℝ) :=
  {p | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ v₀}

end CriticalCollapse

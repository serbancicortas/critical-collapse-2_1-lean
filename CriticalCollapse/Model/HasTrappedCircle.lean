module

public import CriticalCollapse.Model.PartialV

@[expose] public section

namespace CriticalCollapse

/-- The development contains a trapped symmetry circle: at some point of `D` the outgoing null
expansion is negative, `∂_v r < 0` (the trapped region of WCC2). -/
def HasTrappedCircle (D : Set (ℝ × ℝ)) (r : ℝ × ℝ → ℝ) : Prop :=
  ∃ p ∈ D, partialV D r p < 0

end CriticalCollapse

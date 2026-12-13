module

public import Mathlib.Topology.Instances.Real.Lemmas
public import CriticalCollapse.Model.CenterLine

@[expose] public section

namespace CriticalCollapse

/-- The future endpoint set `b_Γ = closure (Γ ∩ D) \ (Γ ∩ D)` of the centre of a development
`D` in the model double-null gauge (WCC2: `b_Γ = Γ̄ \ Γ`). For a relatively open past subset `D`
of the triangle `domainOfDependence r_in` containing the initial cone, it has at most one point,
and it is empty iff `D = domainOfDependence r_in`. -/
def centerEndpoint (D : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  closure (D ∩ centerLine) \ (D ∩ centerLine)

end CriticalCollapse

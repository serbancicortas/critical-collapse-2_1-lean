module

public import CriticalCollapse.Model.CentralSingularBoundary

@[expose] public section

namespace CriticalCollapse

/-- The singular component `𝓑` of the boundary of a development `D` of finite-cone data: the
points of `closure D \ D` that are neither the centre endpoint `b_Γ` nor on `𝓑₀`, and lie
strictly before the ingoing null cone `v = 2 r_in` from the outer endpoint of the initial cone
(the finite-cone analogue of WCC2 `𝓑`). -/
def singularBoundary (rIn : ℝ) (D : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {q | q ∈ closure D \ D ∧ q ∉ centerEndpoint D ∧ q ∉ centralSingularBoundary D ∧ q.2 < 2 * rIn}

end CriticalCollapse

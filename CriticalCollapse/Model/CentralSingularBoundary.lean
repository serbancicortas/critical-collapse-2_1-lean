module

public import CriticalCollapse.Model.CenterEndpoint

@[expose] public section

namespace CriticalCollapse

/-- The central component `𝓑₀` of the singular boundary of a development `D`: the points of the
closure of `D` on the outgoing null ray from the centre endpoint `b_Γ`, strictly to the future of
`b_Γ` (WCC2 `𝓑₀ = {(u_{b_Γ}, v) ∈ closure 𝒬}`, with `b_Γ` itself excluded). -/
def centralSingularBoundary (D : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {q | q ∈ closure D ∧ ∃ b ∈ centerEndpoint D, q.1 = b.1 ∧ b.2 < q.2}

end CriticalCollapse

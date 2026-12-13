module

public import CriticalCollapse.Model.FormsSingularity
public import CriticalCollapse.Model.HasTrappedCircle
public import CriticalCollapse.Model.CenterEndpoint

@[expose] public section

namespace CriticalCollapse

/-- A development `(D, r)` of finite-cone data is a locally naked singularity spacetime: it forms a
singularity, contains no trapped symmetry circle, and reaches the full nontrivial outgoing null
boundary segment from the centre endpoint `b_Γ` to the outer cutoff `v = 2 r_in` (paper L.224
and L.1829; WCC2 `𝓑₀ ≠ ∅`): there is a centre endpoint `b` below the outer cutoff such that
every point `(b.1, v)` with `b.2 < v ≤ 2 r_in` lies in `closure D \ D`. -/
def IsLocallyNaked (rIn : ℝ) (D : Set (ℝ × ℝ)) (r : ℝ × ℝ → ℝ) : Prop :=
  FormsSingularity rIn D ∧ ¬ HasTrappedCircle D r ∧
  ∃ b ∈ centerEndpoint D, b.2 < 2 * rIn ∧ ∀ v ∈ Set.Ioc b.2 (2 * rIn), (b.1, v) ∈ closure D \ D

end CriticalCollapse

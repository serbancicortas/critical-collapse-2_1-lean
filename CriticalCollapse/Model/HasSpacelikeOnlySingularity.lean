module

public import CriticalCollapse.Model.SingularBoundary

@[expose] public section

namespace CriticalCollapse

open Filter Topology

/-- A development `(D, r)` of finite-cone data terminates in a spacelike-only singularity: the
central null component `𝓑₀` of the singular boundary is empty; the singular component `𝓑` is
nonempty and spacelike (no two of its points are causally related, i.e. none lie on a common
null ray or in each other's causal future); the area radius tends to `0` along `D` at every
point of the boundary `closure D \ D`; and that whole boundary lies in the closure of `𝓑` (it is
the genuine singular boundary, with no other components). This is the finite-cone form of WCC2's
spacelike-only singular boundary (`𝓑 ≠ ∅`, `𝓑₀ = ∅`, `𝓑` spacelike with `r = 0` on it). -/
def HasSpacelikeOnlySingularity (rIn : ℝ) (D : Set (ℝ × ℝ)) (r : ℝ × ℝ → ℝ) : Prop :=
  centralSingularBoundary D = ∅ ∧
  (singularBoundary rIn D).Nonempty ∧
  (∀ q ∈ singularBoundary rIn D, ∀ q' ∈ singularBoundary rIn D, q ≠ q' →
    (q.1 - q'.1) * (q.2 - q'.2) < 0) ∧
  (∀ q ∈ closure D \ D, Tendsto r (𝓝[D] q) (𝓝 0)) ∧
  closure D \ D ⊆ closure (singularBoundary rIn D)

end CriticalCollapse

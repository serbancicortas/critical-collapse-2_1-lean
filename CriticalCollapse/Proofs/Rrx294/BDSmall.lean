module

public import CriticalCollapse.Proofs.BdSmall2.BdSmall

@[expose] public section
namespace CriticalCollapse.Rrx294
open Elem

/-- Graph node BD-SMALL: a fixed positive
power of the actual epsilon cutoff absorbs every fixed multiplier, with
one positive epsilon threshold chosen before the cone and epsilon. -/
theorem bdSmall {p M : ℝ} (hp : 0 < p) (hM : 1 ≤ M) :
    ∃ epsB > 0, epsB ≤ 1 ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsB →
      M * |uEps eps| ^ p ≤ eps :=
  BdSmall2.bdSmall hp hM

end CriticalCollapse.Rrx294

module

public import Mathlib

@[expose] public section

namespace CriticalCollapse.W3V3

open Set Filter Topology

/-- Nonnegative supremum convention, including the empty admissible-step set,
for the two suprema defining εₕ in. -/
noncomputable def nonnegativeSup {α : Type*} (K : Set α) (f : α → ℝ) : ℝ :=
  sSup (insert 0 (f '' K))

/-- Graph node MG-W3V#dv3phi/route-difference-quotients:
a continuous real function on a compact set has a bounded supremum carrier. -/
theorem bddAbove_insert_image {α : Type*} [TopologicalSpace α] {K : Set α}
    (hK : IsCompact K) {f : α → ℝ} (hf : ContinuousOn f K) :
    BddAbove (insert 0 (f '' K)) := by
  exact (hK.image_of_continuousOn hf).bddAbove.insert 0

/-- Graph node MG-W3V#dv3phi/route-difference-quotients:
the nonnegative supremum is nonnegative. -/
theorem nonnegativeSup_nonneg {α : Type*} {K : Set α} {f : α → ℝ}
    (hb : BddAbove (insert 0 (f '' K))) : 0 ≤ nonnegativeSup K f :=
  le_csSup hb (mem_insert _ _)

/-- Graph node MG-W3V#dv3phi/route-difference-quotients:
each pointwise value is bounded by its supremum. -/
theorem le_nonnegativeSup {α : Type*} {K : Set α} {f : α → ℝ}
    (hb : BddAbove (insert 0 (f '' K))) {p : α} (hp : p ∈ K) :
    f p ≤ nonnegativeSup K f :=
  le_csSup hb (mem_insert_of_mem _ (mem_image_of_mem f hp))

/-- Graph node MG-W3V#dv3phi/route-difference-quotients:
a uniform nonnegative upper bound bounds the supremum. -/
theorem nonnegativeSup_le {α : Type*} {K : Set α} {f : α → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ p ∈ K, f p ≤ c) : nonnegativeSup K f ≤ c := by
  apply csSup_le (insert_nonempty _ _)
  intro y hy
  rcases hy with hy | ⟨p,hp,rfl⟩
  · simpa [hy] using hc
  · exact hf p hp

end CriticalCollapse.W3V3

module

public import Mathlib

@[expose] public section

/-!
# LOC4-SMOOTH#pasting: `C^m` pasting over finitely many closed convex pieces

Source: L.502-506 (LOC4-SMOOTH step 4, "Globalisation").

`C^m` on a closed set is `ContDiffOn ℝ m` with within-set derivatives. "Relative
interiors cover `K`" is read relative to `K`, as in LOC4-SMOOTH step 1 ("a relative neighbourhood
of `p` in `Δ_J`") ("every point has a relative neighbourhood inside a single
piece"): every `x ∈ K` has some piece `P i` that is a neighbourhood of `x` within `K`.
-/

namespace CriticalCollapse.Calc

open Set Filter Topology

/-- LOC4-SMOOTH#pasting: let `K` be compact and
convex with nonempty interior, and let `P i` (`i` in a finite index type) be closed convex pieces
`P i ⊆ K`, each with nonempty interior, whose relative interiors (relative to `K`) cover `K`. If
`f ∈ C^m(P i)` for every `i`, then `f ∈ C^m(K)`. -/
theorem loc4Smooth_pasting {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*} [Finite ι] {K : Set E}
    (_hKcpt : IsCompact K) (_hKconv : Convex ℝ K) (_hKint : (interior K).Nonempty)
    {P : ι → Set E} (hPsub : ∀ i, P i ⊆ K) (_hPclosed : ∀ i, IsClosed (P i))
    (_hPconv : ∀ i, Convex ℝ (P i)) (_hPint : ∀ i, (interior (P i)).Nonempty)
    (hcover : ∀ x ∈ K, ∃ i, P i ∈ 𝓝[K] x) {m : ℕ} {f : E → F}
    (hf : ∀ i, ContDiffOn ℝ m f (P i)) : ContDiffOn ℝ m f K := by
  intro x hx
  obtain ⟨i, hi⟩ := hcover x hx
  have hxi : x ∈ P i := mem_of_mem_nhdsWithin hx hi
  refine (contDiffWithinAt_inter' hi).1 ?_
  rw [inter_eq_right.2 (hPsub i)]
  exact hf i x hxi

end CriticalCollapse.Calc

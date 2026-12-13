module

public import CriticalCollapse.Proofs.BnChainC.DirectionalClosure

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.BnChainC
open Set GGGou2

/-- Graph nodes BNC-08#step-4 and BN-05f:
xi-heavy, pure second, mixed second-u and pure third rows exhaust
all canonical pairs of total order at most three, hence all words. -/
theorem bn05f_canonical_completion {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {C U V T : ℝ}
    (hD : UniqueDiffOn ℝ D) (hcl : D ⊆ closure (interior D)) (hf : ContDiffOn ℝ 3 f D)
    (hXi : ∀ p ∈ D, ∀ i ≤ 1, ∀ j, i+j ≤ 3 →
      |((partialU D)^[i] ((partialV D)^[j] f)) p| ≤ C)
    (hU : ∀ p ∈ D, |partialU D (partialU D f) p| ≤ U)
    (hV : ∀ p ∈ D, |partialU D (partialU D (partialV D f)) p| ≤ V)
    (hT : ∀ p ∈ D, |partialU D (partialU D (partialU D f)) p| ≤ T) :
    ∀ w : List Bool, w.length ≤ 3 → ∀ p ∈ D,
      |wordPartial D w f p| ≤ max C (max U (max V T)) := by
  apply bn05f_words_of_canonical hD hcl hf
  intro i j hij p hp
  by_cases hi : i ≤ 1
  · exact (hXi p hp i hi j hij).trans (le_max_left _ _)
  by_cases hi2 : i=2
  · subst i
    have hj : j ≤ 1 := by omega
    interval_cases j
    · exact (hU p hp).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (hV p hp).trans ((le_max_left _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))
  · have hi3 : i=3 := by omega
    have hj0 : j=0 := by omega
    subst i; subst j
    exact (hT p hp).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))

/-- Graph nodes BNC-08#steps-1-3 and BN-05f: the xi-heavy rows and pure second-u row already cover
every lower word needed for the third-order transport sources. -/
theorem bn05f_second_completion {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {C U : ℝ}
    (hD : UniqueDiffOn ℝ D) (hcl : D ⊆ closure (interior D)) (hf : ContDiffOn ℝ 3 f D)
    (hXi : ∀ p ∈ D, ∀ i ≤ 1, ∀ j, i+j ≤ 2 →
      |((partialU D)^[i] ((partialV D)^[j] f)) p| ≤ C)
    (hU : ∀ p ∈ D, |partialU D (partialU D f) p| ≤ U) :
    ∀ w : List Bool, w.length ≤ 2 → ∀ p ∈ D,
      |wordPartial D w f p| ≤ max C U := by
  intro w hw p hp
  rw [wordPartial_eq_canonical hD hcl w hf (hw.trans (by norm_num)) hp]
  have hcount := word_counts w
  by_cases hi : w.count true ≤ 1
  · exact (hXi p hp _ hi _ (by omega)).trans (le_max_left _ _)
  have hi2 : w.count true=2 := by omega
  have hj0 : w.count false=0 := by omega
  rw [hi2,hj0]
  exact (hU p hp).trans (le_max_right _ _)

end CriticalCollapse.BnChainC

module

public import CriticalCollapse.Model.PartialU
public import CriticalCollapse.Model.PartialV
public import CriticalCollapse.Model.DomainOfDependence
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Prod

@[expose] public section

namespace CriticalCollapse.BondiDplus209

open Set

/-- The segment `{0} × [0,c]` of the initial cone is a past set in the domain of dependence
`T = {0 ≤ u ≤ v ≤ 2 R}` when `c ≤ 2R`: if `p` lies on it and `q ∈ T` with `q ≤ p` then
`q.1 = 0` and `q.2 ≤ c`. -/
lemma segment_isPast {R c : ℝ} (hc : c ≤ 2 * R) :
    {q : ℝ × ℝ | q.1 = 0 ∧ 0 ≤ q.2 ∧ q.2 ≤ c} ⊆ domainOfDependence R ∧
    ∀ p ∈ {q : ℝ × ℝ | q.1 = 0 ∧ 0 ≤ q.2 ∧ q.2 ≤ c}, ∀ q ∈ domainOfDependence R,
      q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ {q : ℝ × ℝ | q.1 = 0 ∧ 0 ≤ q.2 ∧ q.2 ≤ c} := by
  refine ⟨fun q hq => ⟨hq.1.symm ▸ le_rfl, hq.1.symm ▸ hq.2.1, hq.2.2.trans hc⟩, ?_⟩
  rintro p ⟨hp1, hp2, hp3⟩ q ⟨hq1, hq2, hq3⟩ h1 h2
  exact ⟨le_antisymm (h1.trans hp1.le) hq1, hq1.trans hq2, h2.trans hp3⟩

/-- On any set contained in the line `{u = 0}` the within-set derivative is not unique, so
`partialU S F p = fderivWithin ℝ F S p (1,0)` is not determined by `F` restricted to `S`: the
zero function has both `0` and `fst` as within-set derivative at every point of `S`. -/
lemma not_uniqueDiffWithinAt_of_subset_line {S : Set (ℝ × ℝ)} (hS : ∀ q ∈ S, q.1 = 0)
    {x : ℝ × ℝ} (hx : x ∈ S) : ¬ UniqueDiffWithinAt ℝ S x := by
  intro hU
  have h0 : HasFDerivWithinAt (fun q : ℝ × ℝ => q.1)
      (0 : ℝ × ℝ →L[ℝ] ℝ) S x := by
    refine (hasFDerivAt_const (0 : ℝ) x).hasFDerivWithinAt.congr (fun y hy => hS y hy) (hS x hx)
  have h1 : HasFDerivWithinAt (fun q : ℝ × ℝ => q.1)
      (ContinuousLinearMap.fst ℝ ℝ ℝ) S x :=
    (hasFDerivAt_fst (p := x)).hasFDerivWithinAt
  have := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (1, 0)) (hU.eq h1 h0)
  simp at this

end CriticalCollapse.BondiDplus209

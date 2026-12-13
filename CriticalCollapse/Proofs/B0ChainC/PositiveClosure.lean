module

public import CriticalCollapse.Proofs.B0ChainC.Positive

@[expose] public section

set_option autoImplicit false
namespace CriticalCollapse.B0ChainC
open Set Filter Topology Bpx292

/-- Graph node COV-ROOT#trapped-spacelike, auxiliary
geometry: a first singular centre with nonempty singular boundary lies strictly
before the outer corner. If the centre were the corner, its past box would
already contain every point of the singular boundary, a contradiction. -/
theorem firstSingularCentre_lt_outer_of_singularBoundary
    {rIn vStar : ℝ} {D : Set (ℝ × ℝ)}
    (hD : D ⊆ domainOfDependence rIn)
    (hfirst : Geom.IsFirstSingularPoint rIn D (vStar,vStar))
    (hB : (singularBoundary rIn D).Nonempty) :
    vStar < 2 * rIn := by
  obtain ⟨q,hq⟩ := hB
  by_contra hnot
  have hle : 2 * rIn ≤ vStar := le_of_not_gt hnot
  have hqT : q ∈ domainOfDependence rIn :=
    closure_minimal hD (Geom.isClosed_domainOfDependence rIn) hq.1.1
  have hv : q.2 < vStar := hq.2.2.2.trans_le hle
  have hne : q ∉ ({(vStar,vStar)} : Set (ℝ × ℝ)) := by
    intro he
    have heq : q = (vStar,vStar) := he
    exact hv.ne (congrArg Prod.snd heq)
  exact hq.1.2 (hfirst.2 ⟨⟨hqT,hqT.2.1.trans hv.le,hv.le⟩,hne⟩)

/-- Graph node COV-ROOT#trapped-spacelike: the entire
signed-off BP-ROOT and entire COV-EPS conclusions imply both frozen predicates
for every positive member. The cutoff inequality is derived from BP-ROOT's
first singular centre and nonempty singular boundary, so CUTplus and SPB-PRED
are no longer independent open premises. All BP-ROOT clauses, including
existence and uniqueness, remain in its hypothesis. -/
theorem covRoot_trappedSpacelike_fromRoot_of_inputs {Λ rIn vStar eps : ℝ}
    (hΛ : Λ < 0) {φ₀ : ℝ → ℝ} (family negativeDatum : ℝ → ℝ → ℝ)
    (hCOVEPS : 0 < eps ∧
      (∀ lam ∈ Ioo (-eps) 0, family lam = negativeDatum (-lam)) ∧
      family 0 = φ₀ ∧ ∀ lam : ℝ, 0 ≤ lam → family lam = phiLam φ₀ vStar lam)
    (hBPROOT :
    let T := domainOfDependence rIn
    let ρStar := vStar / 2
    let χ : ℝ → ℝ := fun r =>
      if ρStar ≤ r then
        (2 : ℝ) ^ 5 * ∫ s in ρStar..r, (s - ρStar) ^ 5 / Real.sqrt s
      else 0
    let φLam : ℝ → ℝ → ℝ := fun lam r => φ₀ r + lam * χ r
    let isFirstSingularPoint (D : Set (ℝ × ℝ)) (x : ℝ × ℝ) : Prop :=
      x ∈ T \ D ∧ {y ∈ T | y.1 ≤ x.1 ∧ y.2 ≤ x.2} \ {x} ⊆ D
    ∀ lam : ℝ, 0 < lam →
      (∃ (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ rIn (φLam lam) D Ω2 r φ ∧
        ∀ (D' : Set (ℝ × ℝ)) (Ω2' r' φ' : ℝ × ℝ → ℝ),
          IsMaximalDevelopment 3 Λ rIn (φLam lam) D' Ω2' r' φ' →
          D' = D ∧ Set.EqOn Ω2' Ω2 D ∧ Set.EqOn r' r D ∧ Set.EqOn φ' φ D) ∧
      ∀ (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ rIn (φLam lam) D Ω2 r φ →
          HasTrappedCircle D r ∧
          (vStar, vStar) ∈ closure {p ∈ D | partialV D r p < 0} ∧
          FormsSingularity rIn D ∧
          centerEndpoint D = {(vStar, vStar)} ∧
          isFirstSingularPoint D (vStar, vStar) ∧
          centralSingularBoundary D = ∅ ∧
          (singularBoundary rIn D).Nonempty)
    (lam : ℝ) (hlam : lam ∈ Ioo 0 eps) {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hm : IsMaximalDevelopment 3 Λ rIn (family lam) D Ω2 r φ) :
    HasTrappedCircle D r ∧ HasSpacelikeOnlySingularity rIn D r := by
  have hdata := hCOVEPS.2.2.2 lam hlam.1.le
  rw [hdata] at hm
  have hroot := (hBPROOT lam hlam.1).2 D Ω2 r φ hm
  have hvr := firstSingularCentre_lt_outer_of_singularBoundary hm.1.2.1
    hroot.2.2.2.2.1 hroot.2.2.2.2.2.2
  have hsp := spbPred_geometric_of_inputs hm hΛ hroot.2.2.2.1 hvr
    hroot.2.2.2.2.2.1
  exact ⟨hroot.1,hsp.1⟩

end CriticalCollapse.B0ChainC

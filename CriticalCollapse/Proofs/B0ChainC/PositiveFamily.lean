module

public import CriticalCollapse.Proofs.B0ChainC.PositiveClosure
public import CriticalCollapse.Proofs.CovRootB.Epsilon

@[expose] public section

set_option autoImplicit false
namespace CriticalCollapse.B0ChainC
open Set Filter Topology Bpx292

/-- Graph node COV-ROOT#trapped-spacelike:
on the source-defined joined family the positive datum is exactly the BP
profile for every positive parameter. The entire signed-off BP-ROOT
conclusion is the only open predecessor. Neither a family-identification
hypothesis nor an epsilon or cutoff hypothesis is needed for this positive
branch application. The negative data are irrelevant to positive members. -/
theorem covRoot_trappedSpacelike_joinedFamily_of_inputs {Λ rIn vStar : ℝ}
    (hΛ : Λ < 0) (φ₀ : ℝ → ℝ) (negativeDatum : ℝ → ℝ → ℝ)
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
    (lam : ℝ) (hlam : 0 < lam) {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hm : IsMaximalDevelopment 3 Λ rIn
      (CovRootB.family negativeDatum φ₀ (vStar / 2) lam) D Ω2 r φ) :
    HasTrappedCircle D r ∧ HasSpacelikeOnlySingularity rIn D r := by
  have hdata : CovRootB.family negativeDatum φ₀ (vStar / 2) lam =
      phiLam φ₀ vStar lam := by
    funext rho
    simp only [CovRootB.family,not_lt.mpr hlam.le,ite_false,BpTheta2.family,phiLam]
  rw [hdata] at hm
  have hroot := (hBPROOT lam hlam).2 D Ω2 r φ hm
  have hvr := firstSingularCentre_lt_outer_of_singularBoundary hm.1.2.1
    hroot.2.2.2.2.1 hroot.2.2.2.2.2.2
  exact ⟨hroot.1,(spbPred_geometric_of_inputs hm hΛ hroot.2.2.2.1 hvr
    hroot.2.2.2.2.2.1).1⟩

end CriticalCollapse.B0ChainC

module

public import CriticalCollapse.Proofs.Bpx292.Cover
public import CriticalCollapse.Proofs.Bpx292.Spacelike
public import CriticalCollapse.Model.HasTrappedCircle
public import CriticalCollapse.Model.HasSpacelikeOnlySingularity
public import CriticalCollapse.Model.FormsSingularity
public import CriticalCollapse.Model.IsMaximalDevelopment

@[expose] public section
namespace CriticalCollapse.B0ChainC
open Set Filter Topology Bpx292

/-- Graph node COV-ROOT#trapped-spacelike (COVERING L.344): apply the
complete positive root to the same family and every maximal development.
The complete CUTplus and EPS conclusions are retained. The spacelike-only
predicate is proved internally using the checked geometric SPB argument,
so no independent SPB-PRED premise remains. The BP root includes every
clause of the signed-off source conclusion, including existence and uniqueness
. -/
theorem covRoot_trappedSpacelike_of_inputs {Λ rIn vStar eps : ℝ}
    (hΛ : Λ < 0) {φ₀ : ℝ → ℝ} (family negativeDatum : ℝ → ℝ → ℝ)
    (uIn Vflat V₀ κ c : ℝ) (rBackground : ℝ × ℝ → ℝ) (rCone : ℝ → ℝ → ℝ)
    (hCOVCUTplus :
      ((∀ lam : ℝ, 0 ≤ lam → ∀ v ∈ Icc 0 (2 * rIn), rCone lam v = rCone 0 v) ∧
        ∀ lam : ℝ, 0 ≤ lam → rCone lam '' Icc 0 (2 * rIn) = Icc 0 rIn) ∧
      (0 < |uIn| / 2 ∧ |uIn| / 2 ≤ vStar / 2 ∧ vStar / 2 < rIn ∧
        (κ / 4) * Vflat * |uIn| ^ (c^2 + 2) ≤ rIn - vStar / 2) ∧
      (vStar / 2 < rIn ∧ rIn ≤ rBackground (uIn, V₀)) ∧
      Function.support (fun x : ℝ => if x ∈ Icc 0 rIn then Chi.profile 5 (vStar / 2) x else 0) ⊆
        Icc (vStar / 2) rIn)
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
  have hvr : vStar < 2 * rIn := by
    linarith [hCOVCUTplus.2.1.2.2.1]
  have hsp := spbPred_geometric_of_inputs hm hΛ hroot.2.2.2.1 hvr
    hroot.2.2.2.2.2.1
  exact ⟨hroot.1,hsp.1⟩

end CriticalCollapse.B0ChainC

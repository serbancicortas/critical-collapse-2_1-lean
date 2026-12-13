module

public import CriticalCollapse.Proofs.Bpx292.Family
public import CriticalCollapse.Model.HasTrappedCircle
public import CriticalCollapse.Model.HasSpacelikeOnlySingularity
public import CriticalCollapse.Model.FormsSingularity
public import CriticalCollapse.Model.IsMaximalDevelopment

@[expose] public section
namespace CriticalCollapse.Bpx292
open Set Filter Topology

/-- Graph node COV-ROOT#trapped-spacelike: at the
chosen cone, apply the positive-branch root and spacelike predicate. The
cutoff and epsilon/family predecessors are written as their source conclusions
( and L.242-248); the negative datum is only a source
object, and no property of that branch is needed for this application. -/
theorem covRoot_trappedSpacelike_of_inputs {Λ rIn vStar eps : ℝ}
    {φ₀ : ℝ → ℝ} (family negativeDatum : ℝ → ℝ → ℝ)
    (uIn Vflat V₀ κ c : ℝ) (rBackground : ℝ × ℝ → ℝ) (rCone : ℝ → ℝ → ℝ)
    (COV_CUTplus :
      ((∀ lam : ℝ, 0 ≤ lam → ∀ v ∈ Icc 0 (2 * rIn), rCone lam v = rCone 0 v) ∧
        ∀ lam : ℝ, 0 ≤ lam → rCone lam '' Icc 0 (2 * rIn) = Icc 0 rIn) ∧
      (0 < |uIn| / 2 ∧ |uIn| / 2 ≤ vStar / 2 ∧ vStar / 2 < rIn ∧
        (κ / 4) * Vflat * |uIn| ^ (c^2 + 2) ≤ rIn - vStar / 2) ∧
      (vStar / 2 < rIn ∧ rIn ≤ rBackground (uIn, V₀)) ∧
      Function.support (fun x : ℝ => if x ∈ Icc 0 rIn then Chi.profile 5 (vStar / 2) x else 0) ⊆
        Icc (vStar / 2) rIn)
    (COV_EPS : 0 < eps ∧
      (∀ lam ∈ Ioo (-eps) 0, family lam = negativeDatum (-lam)) ∧
      family 0 = φ₀ ∧ ∀ lam : ℝ, 0 ≤ lam → family lam = phiLam φ₀ vStar lam)
    (BP_ROOT :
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
          (singularBoundary rIn D).Nonempty ∧
          ∃ x ∈ singularBoundary rIn D,
            isFirstSingularPoint D x ∧ 0 < x.1 ∧ x.1 < x.2 ∧ x.2 < 2 * rIn ∧
            ∀ δ : ℝ, 0 < δ → ∃ p ∈ D, dist p x < δ ∧ r p < δ)
    (SPB_PRED : ∀ lam : ℝ, 0 < lam →
      ∀ (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ rIn (phiLam φ₀ vStar lam) D Ω2 r φ →
        HasSpacelikeOnlySingularity rIn D r)
    (lam : ℝ) (hlam : lam ∈ Ioo 0 eps) {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hm : IsMaximalDevelopment 3 Λ rIn (family lam) D Ω2 r φ) :
    HasTrappedCircle D r ∧ HasSpacelikeOnlySingularity rIn D r := by
  have _ := COV_CUTplus.2.1
  have hdata := COV_EPS.2.2.2 lam hlam.1.le
  rw [hdata] at hm
  exact ⟨(BP_ROOT lam hlam.1).2 D Ω2 r φ hm |>.1,
    SPB_PRED lam hlam.1 D Ω2 r φ hm⟩

end CriticalCollapse.Bpx292

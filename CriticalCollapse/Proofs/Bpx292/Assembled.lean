module

public import CriticalCollapse.Proofs.Bpx292.Root
public import CriticalCollapse.Proofs.Bpx292.Transport
public import CriticalCollapse.Proofs.Bpx292.Development
public import CriticalCollapse.Proofs.Bpx292.Bar
public import CriticalCollapse.Proofs.Bpx292.Spacelike

@[expose] public section
namespace CriticalCollapse.Bpx292
open Set Filter Topology

/-- BP-ROOT, assembled through
the explicit proofs of existence, reduction, cone transport, and B0E.
Under the FrzBP abstract background assumptions, the only remaining
mathematical input is the full source conclusion of BP-INST. The root
conclusion, including its strengthened witness, matches the source statement. -/
theorem bpRoot_assembled_of_inputs (Λ : ℝ) (hΛ : Λ < 0) (rIn vStar : ℝ) (hvStar : vStar ∈ Set.Ioo 0 (2 * rIn))
    (φ₀ : ℝ → ℝ) (hφ₀ : ContDiffOn ℝ 3 φ₀ (Set.Icc 0 rIn))
    (D₀ : Set (ℝ × ℝ)) (Ω0 r0 φ0Dev : ℝ × ℝ → ℝ)
    (hD₀Dom : D₀ = {p ∈ domainOfDependence rIn | p.1 < vStar})
    (hD₀Max : IsMaximalDevelopment 3 Λ rIn φ₀ D₀ Ω0 r0 φ0Dev)
    (hD₀Notrap : ∀ p ∈ D₀, 0 < partialV D₀ r0 p)
    (hD₀Blowup : Tendsto (fun s => φ0Dev (s, s)) (𝓝[<] vStar) atTop)
    (hD₀Mass : Tendsto (fun u => hawkingMass Λ D₀ Ω0 r0 (u, vStar)) (𝓝[<] vStar) (𝓝 1))
    (BP_INST : ∀ lam : ℝ, lam ≠ 0 →
      ∀ (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ rIn (phiLam φ₀ vStar lam) D Ω2 r φ →
        (∃ uDprime ∈ Ioo (-vStar) 0, ∀ uBar ∈ Ico uDprime 0,
          ∃ q ∈ D, uBar ≤ incomingGauge r0 vStar q.1 ∧ incomingGauge r0 vStar q.1 < 0 ∧
            0 ≤ q.2 - vStar ∧ q.2 - vStar ≤ sourceVSharp Λ r0 vStar D₀ Ω0 lam uBar ∧ partialV D r q < 0) ∧
        (vStar, vStar) ∈ closure {p ∈ D | partialV D r p < 0}) :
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
            ∀ δ : ℝ, 0 < δ → ∃ p ∈ D, dist p x < δ ∧ r p < δ := by
  apply bpRoot_of_inputs Λ hΛ rIn vStar hvStar φ₀ hφ₀ D₀ Ω0 r0 φ0Dev
    hD₀Dom hD₀Max hD₀Notrap hD₀Blowup hD₀Mass
    (incomingGauge r0 vStar) (-vStar) (sourceVSharp Λ r0 vStar D₀ Ω0)
    (bpExistLam_background hvStar.1 hvStar.2 hφ₀ hD₀Max.1 hD₀Dom) BP_INST
    (fun lam D Ω2 r φ hm => bpRed_background hΛ hvStar ⟨hD₀Dom, hD₀Max⟩ hD₀Blowup lam hm)
  intro lam hlam D Ω2 r φ hm
  have hred := bpRed_background hΛ hvStar ⟨hD₀Dom, hD₀Max⟩ hD₀Blowup lam hm
  have hcone := bpCone_reduced hΛ hvStar hD₀Dom hD₀Max hD₀Notrap hD₀Blowup hD₀Mass lam hm
  exact bpRoot_applyB0E_of_inputs hΛ hvStar hD₀Dom hD₀Max hD₀Notrap lam hlam hm hred hcone
    (incomingGauge r0 vStar) (-vStar) (sourceVSharp Λ r0 vStar D₀ Ω0 lam)
    (BP_INST lam hlam.ne' D Ω2 r φ hm)


/-- COV-ROOT#trapped-spacelike, positive-branch consequence: the assembled root and boundary geometry give both
outcome predicates for every positive parameter, without a smallness bound. -/
theorem bpPositive_trappedSpacelike_of_inputs (Λ : ℝ) (hΛ : Λ < 0) (rIn vStar : ℝ) (hvStar : vStar ∈ Set.Ioo 0 (2 * rIn))
    (φ₀ : ℝ → ℝ) (hφ₀ : ContDiffOn ℝ 3 φ₀ (Set.Icc 0 rIn))
    (D₀ : Set (ℝ × ℝ)) (Ω0 r0 φ0Dev : ℝ × ℝ → ℝ)
    (hD₀Dom : D₀ = {p ∈ domainOfDependence rIn | p.1 < vStar})
    (hD₀Max : IsMaximalDevelopment 3 Λ rIn φ₀ D₀ Ω0 r0 φ0Dev)
    (hD₀Notrap : ∀ p ∈ D₀, 0 < partialV D₀ r0 p)
    (hD₀Blowup : Tendsto (fun s => φ0Dev (s, s)) (𝓝[<] vStar) atTop)
    (hD₀Mass : Tendsto (fun u => hawkingMass Λ D₀ Ω0 r0 (u, vStar)) (𝓝[<] vStar) (𝓝 1))
    (BP_INST : ∀ lam : ℝ, lam ≠ 0 →
      ∀ (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ rIn (phiLam φ₀ vStar lam) D Ω2 r φ →
        (∃ uDprime ∈ Ioo (-vStar) 0, ∀ uBar ∈ Ico uDprime 0,
          ∃ q ∈ D, uBar ≤ incomingGauge r0 vStar q.1 ∧ incomingGauge r0 vStar q.1 < 0 ∧
            0 ≤ q.2 - vStar ∧ q.2 - vStar ≤ sourceVSharp Λ r0 vStar D₀ Ω0 lam uBar ∧ partialV D r q < 0) ∧
        (vStar, vStar) ∈ closure {p ∈ D | partialV D r p < 0}) :
    ∀ lam : ℝ, 0 < lam → ∀ (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ),
      IsMaximalDevelopment 3 Λ rIn (phiLam φ₀ vStar lam) D Ω2 r φ →
      HasTrappedCircle D r ∧ HasSpacelikeOnlySingularity rIn D r := by
  have hroot := bpRoot_assembled_of_inputs Λ hΛ rIn vStar hvStar φ₀ hφ₀ D₀ Ω0 r0 φ0Dev
    hD₀Dom hD₀Max hD₀Notrap hD₀Blowup hD₀Mass BP_INST
  intro lam hlam D Ω2 r φ hm
  have hmember := (hroot lam hlam).2 D Ω2 r φ hm
  exact ⟨hmember.1,
    (spbPred_geometric_of_inputs hm hΛ hmember.2.2.2.1 hvStar.2 hmember.2.2.2.2.2.1).1⟩

end CriticalCollapse.Bpx292

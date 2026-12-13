module

public import CriticalCollapse.Proofs.Bpx292.Assembled

@[expose] public section
namespace CriticalCollapse.BpChainC
open Set Filter Topology Bpx292

/-- Graph node BP-ROOT, under the approved
abstract background of. Existence and uniqueness, reduction,
cone transport and B0E are reused from Bpx292. The full BP-INST conclusion
is the only remaining predecessor. The result is the approved root, with
all clauses stated directly and no strengthened singular-boundary witness. -/
theorem bpRoot_of_inputs (Λ : ℝ) (hΛ : Λ < 0) (rIn vStar : ℝ) (hvStar : vStar ∈ Set.Ioo 0 (2 * rIn))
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
          (singularBoundary rIn D).Nonempty := by
  have h := Bpx292.bpRoot_assembled_of_inputs Λ hΛ rIn vStar hvStar φ₀ hφ₀
    D₀ Ω0 r0 φ0Dev hD₀Dom hD₀Max hD₀Notrap hD₀Blowup hD₀Mass BP_INST
  dsimp only at h ⊢
  intro lam hlam
  refine ⟨(h lam hlam).1, ?_⟩
  intro D Ω2 r φ hm
  obtain ⟨htrap, hacc, hsing, hb, hfs, hB0, hB, -⟩ := (h lam hlam).2 D Ω2 r φ hm
  exact ⟨htrap, hacc, hsing, hb, hfs, hB0, hB⟩

end CriticalCollapse.BpChainC

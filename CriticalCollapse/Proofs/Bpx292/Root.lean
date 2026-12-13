module

public import CriticalCollapse.Proofs.Bpx292.Reduction
public import CriticalCollapse.Proofs.Bp225.Bne
public import CriticalCollapse.Model.HasTrappedCircle

@[expose] public section
namespace CriticalCollapse.Bpx292
open Set Filter Topology Geom

/-- Graph node BP-ROOT, conditional assembly.
The conclusion is text-identical to the pending FrzBP/BpRoot.lean conclusion.
The open graph predecessors are stated directly, in source order, with no
result carrier. For BP-INST, `f` and `vSharp` are the source gauge function
and curve; the rectangle is the
preimage under Φ(u,v) = (f(u),v-vStar), written out pointwise. -/
theorem bpRoot_of_inputs (Λ : ℝ) (_hΛ : Λ < 0) (rIn vStar : ℝ) (hvStar : vStar ∈ Set.Ioo 0 (2 * rIn))
    (φ₀ : ℝ → ℝ) (_hφ₀ : ContDiffOn ℝ 3 φ₀ (Set.Icc 0 rIn))
    (D₀ : Set (ℝ × ℝ)) (Ω0 r0 φ0Dev : ℝ × ℝ → ℝ)
    (_hD₀Dom : D₀ = {p ∈ domainOfDependence rIn | p.1 < vStar})
    (_hD₀Max : IsMaximalDevelopment 3 Λ rIn φ₀ D₀ Ω0 r0 φ0Dev)
    (_hD₀Notrap : ∀ p ∈ D₀, 0 < partialV D₀ r0 p)
    (_hD₀Blowup : Tendsto (fun s => φ0Dev (s, s)) (𝓝[<] vStar) atTop)
    (_hD₀Mass : Tendsto (fun u => hawkingMass Λ D₀ Ω0 r0 (u, vStar)) (𝓝[<] vStar) (𝓝 1))
    (f : ℝ → ℝ) (uBar0 : ℝ) (vSharp : ℝ → ℝ → ℝ)
    (BP_EXIST_lam : ∀ lam : ℝ,
      (∃ (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ),
        IsDevelopment 3 Λ rIn (phiLam φ₀ vStar lam) D Ω2 r φ) ∧
      ∃ (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ rIn (phiLam φ₀ vStar lam) D Ω2 r φ ∧
        ∀ (D' : Set (ℝ × ℝ)) (Ω2' r' φ' : ℝ × ℝ → ℝ),
          IsMaximalDevelopment 3 Λ rIn (phiLam φ₀ vStar lam) D' Ω2' r' φ' →
          D' = D ∧ Set.EqOn Ω2' Ω2 D ∧ Set.EqOn r' r D ∧ Set.EqOn φ' φ D)
    (BP_INST : ∀ lam : ℝ, lam ≠ 0 →
      ∀ (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ rIn (phiLam φ₀ vStar lam) D Ω2 r φ →
        (∃ uDprime ∈ Set.Ioo uBar0 0, ∀ uBar ∈ Set.Ico uDprime 0,
          ∃ q ∈ D, uBar ≤ f q.1 ∧ f q.1 < 0 ∧
            0 ≤ q.2 - vStar ∧ q.2 - vStar ≤ vSharp lam uBar ∧ partialV D r q < 0) ∧
        (vStar, vStar) ∈ closure {p ∈ D | partialV D r p < 0})
    (BP_RED : ∀ lam : ℝ, ∀ (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ),
      IsMaximalDevelopment 3 Λ rIn (phiLam φ₀ vStar lam) D Ω2 r φ →
    (D ∩ domainOfDependence (vStar / 2) =
      domainOfDependence (vStar / 2) \ {(vStar, vStar)} ∧
      EqOn Ω2 Ω0 (domainOfDependence (vStar / 2) \ {(vStar, vStar)}) ∧
      EqOn r r0 (domainOfDependence (vStar / 2) \ {(vStar, vStar)}) ∧
      EqOn φ φ0Dev (domainOfDependence (vStar / 2) \ {(vStar, vStar)})) ∧
    ((vStar, vStar) ∉ D ∧
      D ∩ centerLine = {p | 0 ≤ p.1 ∧ p.1 < vStar ∧ p.1 = p.2} ∧
      centerEndpoint D = {(vStar, vStar)} ∧
      IsFirstSingularPoint rIn D (vStar, vStar) ∧ FormsSingularity rIn D) ∧
    (∀ p ∈ D, p.1 < vStar) ∧
    (∀ u ∈ Ico 0 vStar, (u, vStar) ∈ D ∧
      Ω2 (u, vStar) = Ω0 (u, vStar) ∧ r (u, vStar) = r0 (u, vStar) ∧
      φ (u, vStar) = φ0Dev (u, vStar)))
    (BP_ROOT_apply_B0E : ∀ lam : ℝ, 0 < lam →
      ∀ (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ rIn (phiLam φ₀ vStar lam) D Ω2 r φ →
        centralSingularBoundary D = ∅) :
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
  dsimp only
  intro lam hlam
  refine ⟨(BP_EXIST_lam lam).2, ?_⟩
  intro D Ω2 r φ hm
  obtain ⟨⟨hT, -, -, -⟩, ⟨-, -, hb, hfs, hsing⟩, hDu, -⟩ :=
    BP_RED lam D Ω2 r φ hm
  have hacc := (BP_INST lam hlam.ne' D Ω2 r φ hm).2
  have hB0 := BP_ROOT_apply_B0E lam hlam D Ω2 r φ hm
  have htri : domainOfDependence (vStar / 2) \ {(vStar, vStar)} ⊆ D := by
    intro p hp
    exact (hT.symm ▸ hp : p ∈ D ∩ domainOfDependence (vStar / 2)).1
  obtain ⟨x, hxf, hx0, hxu, hxv, hxt, -, -, -, hsmall, hxB⟩ :=
    Bp225.bpBne_singularBoundaryNonempty hm _hΛ hb hvStar.2 hDu htri hB0
  have hne : ({p ∈ D | partialV D r p < 0} : Set (ℝ × ℝ)).Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty.mp hn, closure_empty] at hacc
    exact hacc
  obtain ⟨p, hpD, hpT⟩ := hne
  exact ⟨⟨p, hpD, hpT⟩, hacc, hsing, hb, hfs, hB0, ⟨x, hxB⟩,
    x, hxB, hxf, hx0, hxu.trans hxv, hxt, hsmall⟩

end CriticalCollapse.Bpx292

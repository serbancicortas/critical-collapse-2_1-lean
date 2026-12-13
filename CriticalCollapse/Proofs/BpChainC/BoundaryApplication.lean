module

public import CriticalCollapse.Proofs.Bpx292.Application

@[expose] public section
namespace CriticalCollapse.BpChainC
open Set Filter Topology Geom Bpx292

/-- Graph node BP-ROOT#apply-B0E: discharge
all five premises of the landed BP-B0E theorem. Every open BP predecessor is
an explicit source conclusion. The cone conclusion includes clauses (a)-(d)
and its limit, rather than only the limit consumed here. -/
theorem bpRoot_applyB0E_of_inputs {Λ rIn vStar : ℝ} (hΛ : Λ < 0)
    (hvStar : vStar ∈ Ioo 0 (2 * rIn)) {φ₀ : ℝ → ℝ}
    {D₀ : Set (ℝ × ℝ)} {Ω0 r0 φ0Dev : ℝ × ℝ → ℝ}
    (hD₀Dom : D₀ = {p ∈ domainOfDependence rIn | p.1 < vStar})
    (hD₀ : IsMaximalDevelopment 3 Λ rIn φ₀ D₀ Ω0 r0 φ0Dev)
    (B0_NOTRAP : ∀ p ∈ D₀, 0 < partialV D₀ r0 p)
    (lam : ℝ) (_hlam : 0 < lam) {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hm : IsMaximalDevelopment 3 Λ rIn (phiLam φ₀ vStar lam) D Ω2 r φ)
    (BP_RED :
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
    (BP_CONE :
      ((∀ u ∈ Ico 0 vStar, 0 < r (u, vStar) ∧ r (u, vStar) ≤ (vStar - u) / 2) ∧
        Tendsto (fun u => r (u, vStar)) (𝓝[<] vStar) (𝓝 0)) ∧
      (∀ u ∈ Ico 0 vStar, partialU D r (u, vStar) < 0 ∧ 0 < partialV D r (u, vStar)) ∧
      (∀ u ∈ Ico 0 vStar, 1 ≤ hawkingMass Λ D Ω2 r (u, vStar)) ∧
      (∀ u ∈ Ico 0 vStar, hawkingMass Λ D Ω2 r (u, vStar) < 1 + (-Λ) * r (u, vStar)^2))
    (f : ℝ → ℝ) (uBar0 : ℝ) (vSharp : ℝ → ℝ)
    (BP_INST :
      (∃ uDprime ∈ Ioo uBar0 0, ∀ uBar ∈ Ico uDprime 0,
        ∃ q ∈ D, uBar ≤ f q.1 ∧ f q.1 < 0 ∧
          0 ≤ q.2 - vStar ∧ q.2 - vStar ≤ vSharp uBar ∧ partialV D r q < 0) ∧
      (vStar, vStar) ∈ closure {p ∈ D | partialV D r p < 0}) :
    centralSingularBoundary D = ∅ ∧
    (∀ p ∈ D, p.1 < vStar) ∧
    Tendsto (fun u => r (u, vStar)) (𝓝[<] vStar) (𝓝 0) ∧
    (∀ p ∈ D, p.2 ≤ vStar → 0 < partialV D r p) ∧
    (vStar, vStar) ∈ closure {p ∈ D | partialV D r p < 0} := by
  refine ⟨Bpx292.bpRoot_applyB0E_of_inputs hΛ hvStar hD₀Dom hD₀ B0_NOTRAP
    lam _hlam hm BP_RED BP_CONE f uBar0 vSharp BP_INST,
    BP_RED.2.2.1, BP_CONE.1.2, ?_, BP_INST.2⟩
  intro p hp hps
  have hpE : p ∈ domainOfDependence (vStar / 2) \ {(vStar, vStar)} := by
    rw [← BP_RED.1.1]
    exact ⟨hp, (hm.1.2.1 hp).1, (hm.1.2.1 hp).2.1, by linarith⟩
  have hbg : p ∈ D₀ := by
    rw [hD₀Dom]
    exact ⟨hm.1.2.1 hp, BP_RED.2.2.1 p hp⟩
  rw [Bpx292.bpRed_partialV hvStar.1 hvStar.2 hD₀Dom hD₀ lam hm
    BP_RED.1.1 BP_RED.1.2.2.1 hpE]
  exact B0_NOTRAP p hbg

end CriticalCollapse.BpChainC

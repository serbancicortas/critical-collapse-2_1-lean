module

public import CriticalCollapse.Proofs.Bpx292.GaugeCovariance
public import CriticalCollapse.Proofs.Bpx292.GaugeCones
public import CriticalCollapse.Proofs.Bpx292.Existence

@[expose] public section
namespace CriticalCollapse.BpChainA
open Set Filter Topology Geom Bpx292 DoubleNull

/-- Graph node BP-GAUGE: the same incoming
coordinate from the background works for every real parameter. This combines
C4 regularity, its actual C4 inverse, covariance, all four invariants,
both cone normalizations and positivity of the background corner lapse.
The open predecessors BP-CONE, BP-RED and B0-ALLMAX retain all their clauses. -/
theorem bpGauge_of_inputs {Λ R vStar : ℝ} (hΛ : Λ < 0)
    (hvStar : vStar ∈ Ioo 0 (2 * R)) {φ₀ : ℝ → ℝ}
    {D₀ : Set (ℝ × ℝ)} {Ω0 r0 φ0Dev : ℝ × ℝ → ℝ}
    (hd0 : IsDevelopment 3 Λ R φ₀ D₀ Ω0 r0 φ0Dev)
    (hD₀Dom : D₀ = {p ∈ domainOfDependence R | p.1 < vStar})
    (B0_ALLMAX : ∀ (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ),
      IsMaximalDevelopment 3 Λ R φ₀ D Ω2 r φ →
      D = D₀ ∧ EqOn Ω2 Ω0 D₀ ∧ EqOn r r0 D₀ ∧ EqOn φ φ0Dev D₀)
    (BP_CONE : ((∀ u ∈ Ico 0 vStar, 0 < r0 (u, vStar) ∧ r0 (u, vStar) ≤ (vStar - u) / 2) ∧
      Tendsto (fun u => r0 (u, vStar)) (𝓝[<] vStar) (𝓝 0)) ∧
    (∀ u ∈ Ico 0 vStar, partialU D₀ r0 (u, vStar) < 0 ∧ 0 < partialV D₀ r0 (u, vStar)) ∧
    (∀ u ∈ Ico 0 vStar, 1 ≤ hawkingMass Λ D₀ Ω0 r0 (u, vStar)) ∧
    (∀ u ∈ Ico 0 vStar, hawkingMass Λ D₀ Ω0 r0 (u, vStar) < 1 + (-Λ) * r0 (u, vStar)^2))
    (lam : ℝ) {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hm : IsMaximalDevelopment 3 Λ R (phiLam φ₀ vStar lam) D Ω2 r φ)
    (BP_RED : (D ∩ domainOfDependence (vStar / 2) =
      domainOfDependence (vStar / 2) \ {(vStar, vStar)} ∧
      EqOn Ω2 Ω0 (domainOfDependence (vStar / 2) \ {(vStar, vStar)}) ∧
      EqOn r r0 (domainOfDependence (vStar / 2) \ {(vStar, vStar)}) ∧
      EqOn φ φ0Dev (domainOfDependence (vStar / 2) \ {(vStar, vStar)})) ∧
    ((vStar, vStar) ∉ D ∧
      D ∩ centerLine = {p | 0 ≤ p.1 ∧ p.1 < vStar ∧ p.1 = p.2} ∧
      centerEndpoint D = {(vStar, vStar)} ∧
      IsFirstSingularPoint R D (vStar, vStar) ∧ FormsSingularity R D) ∧
    (∀ p ∈ D, p.1 < vStar) ∧
    (∀ u ∈ Ico 0 vStar, (u, vStar) ∈ D ∧
      Ω2 (u, vStar) = Ω0 (u, vStar) ∧ r (u, vStar) = r0 (u, vStar) ∧
      φ (u, vStar) = φ0Dev (u, vStar))) :
    (ContDiffOn ℝ 4 (incomingGauge r0 vStar) (Ico 0 vStar) ∧
    (∀ u ∈ Ico 0 vStar,
      HasDerivWithinAt (incomingGauge r0 vStar) (-2 * partialU D₀ r0 (u, vStar)) (Ico 0 vStar) u ∧
      derivWithin (incomingGauge r0 vStar) (Ico 0 vStar) u = -2 * partialU D₀ r0 (u, vStar) ∧
      0 < derivWithin (incomingGauge r0 vStar) (Ico 0 vStar) u) ∧
    incomingGauge r0 vStar 0 = -vStar ∧
    Tendsto (incomingGauge r0 vStar) (𝓝[<] vStar) (𝓝 0)) ∧
    (IsIncrDiffeoOn 4 (incomingGauge r0 vStar) (incomingInverse r0 vStar)
      (Ico 0 vStar) (Ico (-vStar) 0) ∧
    (∀ uBar ∈ Ico (-vStar) 0,
      2 * r0 (incomingInverse r0 vStar uBar, vStar) = -uBar)) ∧
    (IsDoubleNullSolution 3 Λ (barD r0 vStar D) (barO r0 vStar Ω2)
      (barPull r0 vStar r) (barPull r0 vStar φ) ∧
    (∀ p ∈ D, vStar ≤ p.2 →
      hawkingMass Λ (barD r0 vStar D) (barO r0 vStar Ω2)
        (barPull r0 vStar r) (barMap r0 vStar p) = hawkingMass Λ D Ω2 r p ∧
      SignType.sign (partialV (barD r0 vStar D) (barPull r0 vStar r) (barMap r0 vStar p)) =
        SignType.sign (partialV D r p) ∧
      partialV (barD r0 vStar D) (barPull r0 vStar r) (barMap r0 vStar p) = partialV D r p ∧
      partialV (barD r0 vStar D) (barPull r0 vStar φ) (barMap r0 vStar p) = partialV D φ p ∧
      barTheta r0 vStar D r φ (barMap r0 vStar p) = Model2.renormDvPhi D r φ p ∧
      barG r0 vStar D Ω2 r (barMap r0 vStar p) *
        derivWithin (incomingGauge r0 vStar) (Ico 0 vStar) p.1 = Model2.renormLapse D Ω2 r p)) ∧
    ((∀ uBar ∈ Ico (-vStar) 0,
      (uBar, 0) ∈ barD r0 vStar D ∧ 2 * barPull r0 vStar r (uBar, 0) = -uBar) ∧
    (∀ vBar ∈ Icc 0 (2 * R - vStar),
      (-vStar, vBar) ∈ barD r0 vStar D ∧
        2 * barPull r0 vStar r (-vStar, vBar) = vBar + vStar) ∧
    0 < barO r0 vStar Ω0 (-vStar, 0)) := by
  obtain ⟨E, ΩE, rE, φE, hmE, -⟩ :=
    bpExistLam_maximal_of_development ⟨D₀, Ω0, r0, φ0Dev, hd0⟩
  obtain ⟨he, hΩ, hr, hφ⟩ := B0_ALLMAX E ΩE rE φE hmE
  subst E
  have hm0 := Gt21Fix188.isMaximalDevelopment_congr hΩ hr hφ hmE
  clear BP_CONE
  exact ⟨bpGauge_regularity hΛ hvStar.1 hvStar.2 hd0 hD₀Dom,
    bpGauge_diffeomorphism hΛ hvStar.1 hvStar.2 hd0 hD₀Dom,
    bpGauge_covariance_of_domain hΛ hvStar hD₀Dom hm0 lam hm BP_RED.2.2.1,
    bpGauge_coneNormalizations_of_reduction hΛ hvStar hD₀Dom hm0 lam hm BP_RED.2.2.2⟩

end CriticalCollapse.BpChainA

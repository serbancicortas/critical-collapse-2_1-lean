module

public import CriticalCollapse.Proofs.CovRootB.GeometryAssembly

@[expose] public section
namespace CriticalCollapse.CovRootB
open Set

/-- Graph nodes COV-ROOT#locally-naked and COV-ROOT#centre-profile
(COVERING L.342, L.345): landed GT-21 supplies the all-maximal agreement
clause from a single constructed maximal development. -/
theorem covRoot_maximalAgreement {k : ℕ} {Λ rIn : ℝ} {phiZero : ℝ → ℝ}
    {D0 : Set (ℝ × ℝ)} {O0 r0 psi0 : ℝ × ℝ → ℝ}
    (hzero : IsMaximalDevelopment k Λ rIn phiZero D0 O0 r0 psi0) :
    ∀ (D : Set (ℝ × ℝ)) (O r psi : ℝ × ℝ → ℝ),
      IsMaximalDevelopment k Λ rIn phiZero D O r psi →
      D = D0 ∧ EqOn O O0 D0 ∧ EqOn r r0 D0 ∧ EqOn psi psi0 D0 := by
  have hunique := (GtChain176.gt21 ⟨D0, O0, r0, psi0, hzero.1⟩).2.1.2
  obtain ⟨hD0, hO0, hr0, hpsi0⟩ := hunique D0 O0 r0 psi0 hzero
  intro D O r psi hm
  obtain ⟨hD, hO, hr, hpsi⟩ := hunique D O r psi hm
  have heq : D = D0 := hD.trans hD0.symm
  exact ⟨heq, fun p hp => (hO (heq.symm ▸ hp)).trans (hO0 hp).symm,
    fun p hp => (hr (heq.symm ▸ hp)).trans (hr0 hp).symm,
    fun p hp => (hpsi (heq.symm ▸ hp)).trans (hpsi0 hp).symm⟩

/-- Graph node COV-ROOT#locally-naked (COVERING L.342): transfer the
constructed zero branch to every maximal development, discharging B0-ALLMAX
with landed GT-21 rather than assuming a separate uniqueness export. -/
theorem covRoot_locallyNaked_fromMaximal_of_inputs
    {Λ rIn vStar : ℝ} {phiZero : ℝ → ℝ}
    {D0 : Set (ℝ × ℝ)} {O0 r0 psi0 : ℝ × ℝ → ℝ}
    (hB0_MAIN : IsMaximalDevelopment 3 Λ rIn phiZero D0 O0 r0 psi0 ∧
      D0 ≠ domainOfDependence rIn ∧ ∀ p ∈ D0, 0 < partialV D0 r0 p)
    (hCOV_CUT0 : vStar < 2 * rIn)
    (hB0_BDRY : (vStar, vStar) ∈ centerEndpoint D0 ∧
      closure D0 \ D0 = {vStar} ×ˢ Icc vStar (2 * rIn)) :
    ∀ (D : Set (ℝ × ℝ)) (O r psi : ℝ × ℝ → ℝ),
      IsMaximalDevelopment 3 Λ rIn phiZero D O r psi → IsLocallyNaked rIn D r := by
  exact covRoot_locallyNaked_allMax_of_inputs hB0_MAIN.2 hCOV_CUT0 hB0_BDRY
    (covRoot_maximalAgreement hB0_MAIN.1)

/-- Graph node COV-ROOT#centre-profile (COVERING L.165–173, L.345):
the centre profile of one maximal zero branch determines the profile of
every maximal development, using the proved GT-21 agreement clause. -/
theorem covRoot_centreProfile_fromMaximal_of_inputs
    {n : ℕ} {Λ rIn vStar : ℝ} {phiZero : ℝ → ℝ}
    {D0 : Set (ℝ × ℝ)} {O0 r0 psi0 : ℝ × ℝ → ℝ}
    (hB0_MAIN : IsMaximalDevelopment 3 Λ rIn phiZero D0 O0 r0 psi0)
    (hCOV_GAUGE : D0 = domainOfDependence rIn ∩ {p | p.1 < vStar} ∧
      ∀ s : ℝ, (s, s) ∈ D0 →
        psi0 (s, s) = -Real.sqrt ((2 * n - 1) / (2 * n)) *
          Real.log (∫ σ in s..vStar, Real.sqrt (O0 (σ, σ))))
    (hB0_BDRY : (vStar, vStar) ∈ centerEndpoint D0)
    (hCOV_CUT0 : vStar < 2 * rIn) :
    ∀ (D : Set (ℝ × ℝ)) (O r psi : ℝ × ℝ → ℝ),
      IsMaximalDevelopment 3 Λ rIn phiZero D O r psi →
      ∃ b ∈ centerEndpoint D, ∀ s : ℝ, (s, s) ∈ D →
        psi (s, s) = -Real.sqrt ((2 * n - 1) / (2 * n)) *
          Real.log (∫ σ in s..b.1, Real.sqrt (O (σ, σ))) := by
  exact covRoot_centreProfile_of_inputs hCOV_GAUGE hB0_BDRY hCOV_CUT0
    (covRoot_maximalAgreement hB0_MAIN)

end CriticalCollapse.CovRootB

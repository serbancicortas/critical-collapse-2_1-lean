module

public import CriticalCollapse.Proofs.CovRootB.MaximalTransfer
public import CriticalCollapse.Proofs.CovRootB.Boundary

@[expose] public section
namespace CriticalCollapse.CovRootB
open Set

/-- Graph node COV-ROOT#locally-naked (COVERING L.342): derive the
missing boundary segment from COV-GAUGE and uniqueness from landed GT-21.
Only the constructed maximal zero branch and its positive expansion remain
analytic inputs. -/
theorem covRoot_locallyNaked_fromGauge_of_inputs
    {Λ rIn vStar : ℝ} {phiZero : ℝ → ℝ}
    {D0 : Set (ℝ × ℝ)} {O0 r0 psi0 : ℝ × ℝ → ℝ}
    (hB0_MAIN : IsMaximalDevelopment 3 Λ rIn phiZero D0 O0 r0 psi0 ∧
      ∀ p ∈ D0, 0 < partialV D0 r0 p)
    (hv : 0 < vStar) (hCOV_CUT0 : vStar < 2 * rIn)
    (hCOV_GAUGE : D0 = domainOfDependence rIn ∩ {p | p.1 < vStar}) :
    ∀ (D : Set (ℝ × ℝ)) (O r psi : ℝ × ℝ → ℝ),
      IsMaximalDevelopment 3 Λ rIn phiZero D O r psi → IsLocallyNaked rIn D r := by
  have hb := covRoot_boundaryOfGauge hv hCOV_CUT0 hCOV_GAUGE
  exact covRoot_locallyNaked_fromMaximal_of_inputs
    ⟨hB0_MAIN.1, hb.1, hB0_MAIN.2⟩ hCOV_CUT0
    ⟨by rw [hb.2.2]; exact mem_singleton _, hb.2.1⟩

/-- Graph node COV-ROOT#centre-profile (COVERING L.345): the gauge
domain supplies its centre endpoint and landed GT-21 supplies all-maximal
agreement, leaving precisely the constructed maximal branch and its gauge
profile as analytic inputs. -/
theorem covRoot_centreProfile_fromGauge_of_inputs
    {n : ℕ} {Λ rIn vStar : ℝ} {phiZero : ℝ → ℝ}
    {D0 : Set (ℝ × ℝ)} {O0 r0 psi0 : ℝ × ℝ → ℝ}
    (hB0_MAIN : IsMaximalDevelopment 3 Λ rIn phiZero D0 O0 r0 psi0)
    (hv : 0 < vStar) (hCOV_CUT0 : vStar < 2 * rIn)
    (hCOV_GAUGE : D0 = domainOfDependence rIn ∩ {p | p.1 < vStar} ∧
      ∀ s : ℝ, (s, s) ∈ D0 →
        psi0 (s, s) = -Real.sqrt ((2 * n - 1) / (2 * n)) *
          Real.log (∫ σ in s..vStar, Real.sqrt (O0 (σ, σ)))) :
    ∀ (D : Set (ℝ × ℝ)) (O r psi : ℝ × ℝ → ℝ),
      IsMaximalDevelopment 3 Λ rIn phiZero D O r psi →
      ∃ b ∈ centerEndpoint D, ∀ s : ℝ, (s, s) ∈ D →
        psi (s, s) = -Real.sqrt ((2 * n - 1) / (2 * n)) *
          Real.log (∫ σ in s..b.1, Real.sqrt (O (σ, σ))) := by
  have hb := covRoot_boundaryOfGauge hv hCOV_CUT0 hCOV_GAUGE.1
  exact covRoot_centreProfile_fromMaximal_of_inputs hB0_MAIN hCOV_GAUGE
    (by rw [hb.2.2]; exact mem_singleton _) hCOV_CUT0

end CriticalCollapse.CovRootB

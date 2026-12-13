module

public import CriticalCollapse.Proofs.GarfProv.UniqueFields

@[expose] public section

namespace CriticalCollapse.GarfProv

/-- Graph node P:garfinkle-approximation-proposition#uniqueness-in-center-gauge
(arXiv v1 L.1081-1083; GARFUNIQ-CLOSE L78-L208, reviewed corrections): every
classical C2 comparison triple is exactly the explicit Garfinkle triple on D0. -/
theorem garfinkleUnique_proof (c : ℝ) (Ω2 r φ : ℝ × ℝ → ℝ)
    (hsol : IsDoubleNullSolution 2 0 garfinkleDomain Ω2 r φ)
    (hcen : HasCenterData garfinkleDomain (phiCenterLog c) Ω2 r φ) :
    Set.EqOn Ω2 (garfinkleOmega2 c) garfinkleDomain ∧ Set.EqOn r garfinkleR garfinkleDomain ∧
      Set.EqOn φ (garfinklePhi c) garfinkleDomain  := by
  have hQ := unique_lapse c hsol hcen
  have hr := unique_radius c hsol hcen
  have hφ := unique_scalar c hsol hcen
  refine ⟨?_, hr, ?_⟩
  · intro p hp
    exact (hQ hp).trans (lapse_eq c hp).symm
  · intro p hp
    exact (hφ hp).trans (phi_eq c hp).symm

end CriticalCollapse.GarfProv

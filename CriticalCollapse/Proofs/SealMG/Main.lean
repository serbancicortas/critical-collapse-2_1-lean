module

public import CriticalCollapse.Proofs.MgEndB.MassGap
public import CriticalCollapse.Proofs.LocPos.DataMass

@[expose] public section

namespace CriticalCollapse.SealMG

/-- Graph node A:massGap_finiteCone:
the exact frozen finite-cone mass-gap inclusion in the classical C² class,
obtained from MG-DATA-MASS and MG-THM at radius v₀ / 2. -/
theorem massGap_finiteCone_proof (Λ : ℝ) (hΛ : Λ < 0) (rIn : ℝ) (φd : ℝ → ℝ)
    (hφd : ContDiffOn ℝ 3 φd (Set.Icc 0 rIn))
    (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ) (hD : IsMaximalDevelopment 2 Λ rIn φd D Ω2 r φ)
    (v₀ : ℝ) (hv₀ : v₀ ∈ Set.Ioc 0 (2 * rIn)) (hm : hawkingMass Λ D Ω2 r (0, v₀) < 1) :
    {p ∈ domainOfDependence rIn | p.2 ≤ v₀} ⊆ D := by
  have hcone : v₀ ∈ Set.Icc 0 (2 * rIn) := ⟨hv₀.1.le, hv₀.2⟩
  have hmass := (LocPos.mgDataMass hΛ hφd hD.1 hcone).2.2
  rw [hmass] at hm
  have hρ : v₀ / 2 ∈ Set.Ioc 0 rIn := by
    constructor <;> linarith [hv₀.1, hv₀.2]
  have hsub := (MgEndB.mgThm hΛ hφd hρ hm hD).1
  have hv : 2 * (v₀ / 2) = v₀ := by ring
  simpa only [hv] using hsub

end CriticalCollapse.SealMG

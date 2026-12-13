module

public import CriticalCollapse.Proofs.Ident.DvMass

@[expose] public section

namespace CriticalCollapse
namespace Ident

/-- Graph node P:hawking-mass-propagation (main-2026-12-04.tex L.776-L.780):
the pointwise propagation equations for the Hawking mass. -/
theorem hmp_hawkingMass_propagation {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution k Λ D Ω2 r φ)
    {p : ℝ × ℝ} (hp : p ∈ D) (hpi : p ∈ closure (interior D)) :
    partialV D (fun q => hawkingMass Λ D Ω2 r q) p =
        -4 * (Ω2 p)⁻¹ * partialU D r p * r p * (partialV D φ p) ^ 2 ∧
      partialU D (fun q => hawkingMass Λ D Ω2 r q) p =
        -4 * (Ω2 p)⁻¹ * partialV D r p * r p * (partialU D φ p) ^ 2 := by
  exact ⟨gt01_hawkingMass_dv hsol hp hpi, gt01_hawkingMass_du hsol hp⟩

/-- Graph node W2:mass-propagation (wcc.tex L.541-L.544):
the pointwise propagation equations for the Hawking mass. -/
theorem w2_massPropagation {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution k Λ D Ω2 r φ)
    {p : ℝ × ℝ} (hp : p ∈ D) (hpi : p ∈ closure (interior D)) :
    partialV D (fun q => hawkingMass Λ D Ω2 r q) p =
        -4 * (Ω2 p)⁻¹ * partialU D r p * r p * (partialV D φ p) ^ 2 ∧
      partialU D (fun q => hawkingMass Λ D Ω2 r q) p =
        -4 * (Ω2 p)⁻¹ * partialV D r p * r p * (partialU D φ p) ^ 2 := by
  exact ⟨gt01_hawkingMass_dv hsol hp hpi, gt01_hawkingMass_du hsol hp⟩

end Ident
end CriticalCollapse

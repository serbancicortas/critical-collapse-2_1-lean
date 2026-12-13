module

public import CriticalCollapse.Proofs.Mgapp295.Endgame

@[expose] public section
namespace CriticalCollapse.MgEndB
open Set Mg155

/-- Graph node MG-THM: the source
K-bounds predecessor excludes every first missing centre point, including
the top vertex, and yields inclusion and all sign and mass clauses. -/
theorem mgThm_of_kBounds {Λ R ρ₀ : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hd : ContDiffOn ℝ 3 d (Icc 0 R))
    (hρ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R d ρ₀ < 1)
    (hmax : IsMaximalDevelopment 2 Λ R d D Ω r φ)
    (MG_THM_K_bounds : ∀ a : ℝ, 0 < a → a ≤ 2 * ρ₀ →
      (a,a) ∉ D → deltaP a ⊆ D ∩ {q : ℝ × ℝ | q.2 ≤ 2 * ρ₀} →
      ∃ K : ℝ, 1 ≤ K ∧ ∀ p ∈ deltaP a,
        |partialU D φ p| + |partialV D φ p| ≤ K ∧
        K⁻¹ ≤ Ω p ∧ Ω p ≤ K ∧
        K⁻¹ ≤ partialV D r p ∧ partialV D r p ≤ K ∧
        K⁻¹ ≤ -partialU D r p ∧ -partialU D r p ≤ K) :
    {p ∈ domainOfDependence R | p.2 ≤ 2 * ρ₀} ⊆ D ∧
      ∀ p ∈ {p ∈ domainOfDependence R | p.2 ≤ 2 * ρ₀},
        0 < partialV D r p ∧ partialU D r p < 0 ∧
        0 ≤ hawkingMass Λ D Ω r p ∧
        hawkingMass Λ D Ω r p ≤ Elem.dataMass Λ R d ρ₀ := by
  apply Mgapp295.mgThm_of_kBounds <;> assumption

/-- Graph node MG-THM#interior: first singularity
exclusion on a strict cutoff, conditional only on the K-bounds predecessor. -/
theorem mgThm_interior_of_inputs {Λ R ρ₀ : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hd : ContDiffOn ℝ 3 d (Icc 0 R))
    (hρ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R d ρ₀ < 1)
    (hmax : IsMaximalDevelopment 2 Λ R d D Ω r φ)
    (MG_THM_K_bounds : ∀ a : ℝ, 0 < a → a ≤ 2 * ρ₀ →
      (a,a) ∉ D → deltaP a ⊆ D ∩ {q : ℝ × ℝ | q.2 ≤ 2 * ρ₀} →
      ∃ K : ℝ, 1 ≤ K ∧ ∀ p ∈ deltaP a,
        |partialU D φ p| + |partialV D φ p| ≤ K ∧
        K⁻¹ ≤ Ω p ∧ Ω p ≤ K ∧
        K⁻¹ ≤ partialV D r p ∧ partialV D r p ≤ K ∧
        K⁻¹ ≤ -partialU D r p ∧ -partialU D r p ≤ K)
    (_hinterior : ρ₀ < R) :
    {p ∈ domainOfDependence R | p.2 ≤ 2 * ρ₀} ⊆ D := by
  apply Mgapp295.mgThm_interior_of_inputs <;> assumption

/-- Graph node MG-THM/route-direct-endpoint:
the direct top-vertex route fills the whole finite triangle. -/
theorem mgThm_route_direct_endpoint_of_inputs {Λ R ρ₀ : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hd : ContDiffOn ℝ 3 d (Icc 0 R))
    (hρ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R d ρ₀ < 1)
    (hmax : IsMaximalDevelopment 2 Λ R d D Ω r φ)
    (MG_THM_K_bounds : ∀ a : ℝ, 0 < a → a ≤ 2 * ρ₀ →
      (a,a) ∉ D → deltaP a ⊆ D ∩ {q : ℝ × ℝ | q.2 ≤ 2 * ρ₀} →
      ∃ K : ℝ, 1 ≤ K ∧ ∀ p ∈ deltaP a,
        |partialU D φ p| + |partialV D φ p| ≤ K ∧
        K⁻¹ ≤ Ω p ∧ Ω p ≤ K ∧
        K⁻¹ ≤ partialV D r p ∧ partialV D r p ≤ K ∧
        K⁻¹ ≤ -partialU D r p ∧ -partialU D r p ≤ K)
    (hendpoint : ρ₀ = R) : domainOfDependence R ⊆ D := by
  apply Mgapp295.mgThm_route_direct_endpoint_of_inputs <;> assumption

end CriticalCollapse.MgEndB

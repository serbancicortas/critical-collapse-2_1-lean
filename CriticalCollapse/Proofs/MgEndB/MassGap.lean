module

public import CriticalCollapse.Proofs.MgEndB.SharpCandidate
public import CriticalCollapse.Proofs.MgEndB.RoutesFromPsi

@[expose] public section
namespace CriticalCollapse.MgEndB
open Set Mg155 Cont180 Mgd230 Mgv242 Mgp282
open scoped NNReal

/-- MG-THM: finite-cone mass gap, with all analytic predecessors discharged. -/
theorem mgThm {Λ R ρ₀ : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hf : ContDiffOn ℝ 3 d (Icc 0 R))
    (hρ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R d ρ₀ < 1)
    (hmax : IsMaximalDevelopment 2 Λ R d D Ω r φ)
 :
    {p ∈ domainOfDependence R | p.2 ≤ 2 * ρ₀} ⊆ D ∧
      ∀ p ∈ {p ∈ domainOfDependence R | p.2 ≤ 2 * ρ₀},
        0 < partialV D r p ∧ partialU D r p < 0 ∧
        0 ≤ hawkingMass Λ D Ω r p ∧ hawkingMass Λ D Ω r p ≤ Elem.dataMass Λ R d ρ₀ := by
  exact mgThm_of_psiPrime hΛ hf hρ hm hmax
    (fun a ha haρ ho hfill => mgPsiPrime_candidate hΛ hf hρ hm hmax ha haρ ho hfill)

theorem mgThm_interior {Λ R ρ₀ : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hf : ContDiffOn ℝ 3 d (Icc 0 R))
    (hρ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R d ρ₀ < 1)
    (hmax : IsMaximalDevelopment 2 Λ R d D Ω r φ)
    (_hinterior : ρ₀ < R) : {p ∈ domainOfDependence R | p.2 ≤ 2 * ρ₀} ⊆ D := by
  exact mgThm_interior_of_psiPrime hΛ hf hρ hm hmax
    (fun a ha haρ ho hfill => mgPsiPrime_candidate hΛ hf hρ hm hmax ha haρ ho hfill) _hinterior

theorem mgThm_route_direct_endpoint {Λ R ρ₀ : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hf : ContDiffOn ℝ 3 d (Icc 0 R))
    (hρ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R d ρ₀ < 1)
    (hmax : IsMaximalDevelopment 2 Λ R d D Ω r φ)
    (hendpoint : ρ₀ = R) : domainOfDependence R ⊆ D ∧ D = domainOfDependence R := by
  exact mgThm_route_direct_endpoint_of_psiPrime hΛ hf hρ hm hmax
    (fun a ha haρ ho hfill => mgPsiPrime_candidate hΛ hf hρ hm hmax ha haρ ho hfill) hendpoint

end CriticalCollapse.MgEndB

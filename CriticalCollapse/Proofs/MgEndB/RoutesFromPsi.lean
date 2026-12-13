module

public import CriticalCollapse.Proofs.MgEndB.EndgameFromPsi

@[expose] public section
namespace CriticalCollapse.MgEndB
open Set Mg155 Cont180 Mgd230 Mgv242 Mgp282
open scoped NNReal

/-- Graph node MG-THM#interior (MASS-GAP L749–757): the complete Ψ
predecessor excludes every interior first singularity. -/
theorem mgThm_interior_of_psiPrime {Λ R ρ₀ : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hf : ContDiffOn ℝ 3 d (Icc 0 R))
    (hρ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R d ρ₀ < 1)
    (hmax : IsMaximalDevelopment 2 Λ R d D Ω r φ)
    (hMGPsiPrime : ∀ a : ℝ, 0 < a → a ≤ 2 * ρ₀ → (a,a) ∉ D →
      deltaP a ⊆ D ∩ {q : ℝ × ℝ | q.2 ≤ 2 * ρ₀} →
      ∃ CG C4 : ℝ≥0,
        let σ : ℝ := 1/100
        let I := psiSlice D r φ a σ 0 0
        let Kψ := Real.sqrt (13 * (I + 25 * CG) * Real.exp (C4 * a))
        (∀ u ∈ Ico 0 a, psiSlice D r φ a σ 0 u + psiBulk D r φ a σ u ≤
          13 * (I + 25 * CG) * Real.exp (C4 * a)) ∧
        (∀ q ∈ bondiDomain D r 0 a, 0 < q.2 →
          |partialV (bondiImage D r a) (bondiW D r φ a) q| ≤ Kψ * q.2 ^ (-1 + σ / 2)))
    (_hinterior : ρ₀ < R) : {p ∈ domainOfDependence R | p.2 ≤ 2 * ρ₀} ⊆ D :=
  (mgThm_of_psiPrime hΛ hf hρ hm hmax hMGPsiPrime).1

/-- Graph node MG-THM/route-direct-endpoint (MASS-GAP L781–795):
the selected direct route includes the top vertex and gives D=T_R. -/
theorem mgThm_route_direct_endpoint_of_psiPrime {Λ R ρ₀ : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hf : ContDiffOn ℝ 3 d (Icc 0 R))
    (hρ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R d ρ₀ < 1)
    (hmax : IsMaximalDevelopment 2 Λ R d D Ω r φ)
    (hMGPsiPrime : ∀ a : ℝ, 0 < a → a ≤ 2 * ρ₀ → (a,a) ∉ D →
      deltaP a ⊆ D ∩ {q : ℝ × ℝ | q.2 ≤ 2 * ρ₀} →
      ∃ CG C4 : ℝ≥0,
        let σ : ℝ := 1/100
        let I := psiSlice D r φ a σ 0 0
        let Kψ := Real.sqrt (13 * (I + 25 * CG) * Real.exp (C4 * a))
        (∀ u ∈ Ico 0 a, psiSlice D r φ a σ 0 u + psiBulk D r φ a σ u ≤
          13 * (I + 25 * CG) * Real.exp (C4 * a)) ∧
        (∀ q ∈ bondiDomain D r 0 a, 0 < q.2 →
          |partialV (bondiImage D r a) (bondiW D r φ a) q| ≤ Kψ * q.2 ^ (-1 + σ / 2)))
    (hendpoint : ρ₀ = R) : domainOfDependence R ⊆ D ∧ D = domainOfDependence R := by
  have hi : domainOfDependence R ⊆ D := by
    intro p hp
    exact (mgThm_of_psiPrime hΛ hf hρ hm hmax hMGPsiPrime).1
      ⟨hp,by simpa only [hendpoint] using hp.2.2⟩
  exact ⟨hi,Subset.antisymm hmax.1.2.1 hi⟩

end CriticalCollapse.MgEndB

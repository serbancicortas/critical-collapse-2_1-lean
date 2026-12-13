module

public import CriticalCollapse.Proofs.MgEndB.LipKBounds
public import CriticalCollapse.Proofs.MgEndB.Endgame

@[expose] public section
namespace CriticalCollapse.MgEndB
open Set Mg155 Cont180

/-- Graph node MG-THM: the complete
MG-LIP predecessor suffices for the full theorem, including endpoint, signs
and mass. Its constants are chosen separately for each missing centre point,
then fixed for every point of that punctured triangle. -/
theorem mgThm_of_lip {Λ R ρ₀ : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hd : ContDiffOn ℝ 3 d (Icc 0 R))
    (hρ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R d ρ₀ < 1)
    (hmax : IsMaximalDevelopment 2 Λ R d D Ω r φ)
    (MG_LIP : ∀ a : ℝ, 0 < a → a ≤ 2 * ρ₀ →
      (a,a) ∉ D → deltaP a ⊆ D ∩ {q : ℝ × ℝ | q.2 ≤ 2 * ρ₀} →
      ∃ u₀ ∈ Ico 0 a, ∃ Kψ A : ℝ,
    let δ := 1 - Elem.dataMass Λ R d ρ₀
    let σ : ℝ := 1 / 100
    let X₀ := sSup ((fun y => |bondiX D r φ a (uB D r u₀,y)|) '' Icc 0 (r (u₀,a)))
    let H : ℝ → ℝ := fun y => (6 * Kψ / σ) * y ^ (σ / 2) + (2 * |Λ| * A / δ) * y
    let Mstar := 2 * X₀ + H (r (u₀,a)) + (1002 / 1000 : ℝ) *
      (24 * Kψ * r (u₀,a) ^ (σ / 2) / σ ^ 2 + 4 * |Λ| * A * r (u₀,a) / δ)
    let KX := Mstar + H (r (u₀,a));
      (∀ p ∈ deltaP a, u₀ ≤ p.1 →
        let q := chartMap (uB D r) r p
        let U := bondiImage D r a
        let X := bondiX D r φ a
        let w := bondiW D r φ a
        let gb := bondiGamBar D r a
        let gam := bondiGam D Ω r a
        |X q| ≤ KX ∧
        |w q| ≤ Mstar + (2 * Kψ / σ) * r (u₀,a) ^ (σ / 2) ∧
        |bondiY D r φ a q| ≤ (501 / 1000 : ℝ) * KX ∧
        (0 < q.2 → |partialV U w q| ≤ Kψ * q.2 ^ (-1 + σ / 2) ∧
          |partialV U X q| ≤ 3 * Kψ * q.2 ^ (-1 + σ / 2) + 2 * |Λ| * A / δ) ∧
        (0 ≤ hawkingMass Λ D Ω r p ∧ hawkingMass Λ D Ω r p ≤ 1 - δ) ∧
        gam q / (2 * gb q) ≤ (δ + |Λ| * q.2 ^ 2)⁻¹ ∧
        (1 ≤ gb q ∧ gb q ≤ 1 + |Λ| * q.2 ^ 2 / δ) ∧
        (2 ≤ gam q ∧ gam q ≤ 2 / δ) ∧
        (0 ≤ partialV U gb q ∧ partialV U gb q = |Λ| * q.2 * gam q ∧
          |Λ| * q.2 * gam q ≤ 2 * |Λ| * q.2 / δ) ∧
        (0 ≤ partialV U (partialV U gb) q ∧
          partialV U (partialV U gb) q = |Λ| * gam q * (1 + q.2 ^ 2 * X q ^ 2))) ∧
      BddAbove ((remainderIntegrand D Ω r φ) '' remainderRegion u₀ a)) :
    {p ∈ domainOfDependence R | p.2 ≤ 2 * ρ₀} ⊆ D ∧
      ∀ p ∈ {p ∈ domainOfDependence R | p.2 ≤ 2 * ρ₀},
        0 < partialV D r p ∧ partialU D r p < 0 ∧
        0 ≤ hawkingMass Λ D Ω r p ∧
        hawkingMass Λ D Ω r p ≤ Elem.dataMass Λ R d ρ₀ := by
  apply MgEndB.mgThm_of_kBounds hΛ hd hρ hm hmax
  intro a ha haρ ho hfill
  obtain ⟨u₀,hu,Kψ,A,hLip⟩ := MG_LIP a ha haρ ho hfill
  obtain ⟨Krem,hrem,hK,hbounds⟩ := mgThm_K_bounds_of_lip hΛ hmax.1 hρ hm hu haρ hfill hLip
  exact ⟨_,hK,hbounds⟩

end CriticalCollapse.MgEndB

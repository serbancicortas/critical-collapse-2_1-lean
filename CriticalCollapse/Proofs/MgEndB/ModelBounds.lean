module

public import CriticalCollapse.Proofs.MgEndB.GlobalTime
public import CriticalCollapse.Proofs.MgEndB.Scalar
public import CriticalCollapse.Proofs.Mg155.Lip

@[expose] public section
namespace CriticalCollapse.MgEndB
open Set Mg155 Cont180

/-- Graph node MG-MODEL-BOUNDS (MASS-GAP L737–747): all geometric
bounds on the whole regular region, and both scalar identities and bounds
on the late cone, from the COMPLETE MG-LIP predecessor. The Bondi time
derivative is within the full closed model time interval, including endpoints. -/
theorem mgModelBounds_of_lip {k : ℕ} {Λ R ρ₀ a u₀ Kψ A : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hdev : IsDevelopment k Λ R d D Ω r φ)
    (hρ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R d ρ₀ < 1)
    (hu : u₀ ∈ Ico 0 a) (haρ : a ≤ 2 * ρ₀)
    (hfill : deltaP a ⊆ D ∩ {q : ℝ × ℝ | q.2 ≤ 2 * ρ₀}) :
    let δ := 1 - Elem.dataMass Λ R d ρ₀
    let σ : ℝ := 1 / 100
    let X₀ := sSup ((fun y => |bondiX D r φ a (uB D r u₀,y)|) '' Icc 0 (r (u₀,a)))
    let H : ℝ → ℝ := fun y => (6 * Kψ / σ) * y ^ (σ / 2) + (2 * |Λ| * A / δ) * y
    let Mstar := 2 * X₀ + H (r (u₀,a)) + (1002 / 1000 : ℝ) *
      (24 * Kψ * r (u₀,a) ^ (σ / 2) / σ ^ 2 + 4 * |Λ| * A * r (u₀,a) / δ)
    let KX := Mstar + H (r (u₀,a))
    ∀ (_MG_LIP :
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
      BddAbove ((remainderIntegrand D Ω r φ) '' remainderRegion u₀ a)),
    let cv := (1/2 : ℝ) * Real.exp (-2 * |Λ| * R ^ 2 / δ)
    (∀ p ∈ D, p.2 ≤ 2 * ρ₀ →
      cv ≤ partialV D r p ∧ partialV D r p ≤ 1/2 ∧
      2 * cv ≤ derivWithin (uB D r) (Icc 0 (2*R)) p.1 ∧
      derivWithin (uB D r) (Icc 0 (2*R)) p.1 ≤ 1 ∧
      4 * cv ^ 2 ≤ Ω p ∧ Ω p ≤ 1/δ ∧
      cv ≤ -partialU D r p ∧ -partialU D r p ≤ (1 + |Λ| * R ^ 2 / δ) / 2) ∧
    (∀ p ∈ deltaP a, u₀ ≤ p.1 →
      let q := chartMap (uB D r) r p
      |partialV D φ p| = partialV D r p * |bondiX D r φ a q| ∧
      |partialV D φ p| ≤ KX / 2 ∧
      |partialU D φ p| = derivWithin (uB D r) (Icc 0 (2*R)) p.1 * |bondiY D r φ a q| ∧
      |partialU D φ p| ≤ (501/1000 : ℝ) * KX) := by
  intro δ σ X₀ H Mstar KX MG_LIP cv
  have ha : 0 < a := hu.1.trans_lt hu.2
  have hDp : deltaP a ⊆ D := fun _ hp => (hfill hp).1
  have hv : ∀ p ∈ deltaP a, 0 < partialV D r p := fun p hp =>
    ((mgReg_regularRegion hΛ hdev hρ hm).2.2 p (hDp hp) (hfill hp).2).1
  refine ⟨?_,?_⟩
  · intro p hp hpρ
    have hg := model_geometry_global hΛ hdev hρ hm p hp hpρ
    rw [model_bondi_time_derivative_global hdev hp]
    exact hg
  · intro p hp hlate
    have hs := model_scalar_bounds hΛ hdev hρ hm ha haρ hDp hp
      (MG_LIP.1 p hp hlate).1 (MG_LIP.1 p hp hlate).2.2.1
    have he : derivWithin (uB D r) (Ico 0 a) p.1 =
        derivWithin (uB D r) (Icc 0 (2*R)) p.1 := by
      rw [model_bondi_time_derivative_global hdev (hDp hp)]
      exact ((mgBondiGauge hΛ hdev ha hDp hv).1 p.1 (fst_mem_Ico hp)).1.derivWithin
        ((uniqueDiffOn_Ico 0 a) p.1 (fst_mem_Ico hp))
    rw [he] at hs
    exact hs

end CriticalCollapse.MgEndB

module

public import CriticalCollapse.Proofs.MgEndB.LateBounds
public import CriticalCollapse.Proofs.MgEndB.ModelBounds
public import CriticalCollapse.Proofs.MgEndB.LipKBounds

@[expose] public section
namespace CriticalCollapse.MgEndB
open Set MeasureTheory Mg155 Cont180 Mgd230 Mgv242 Mgh1290 Mgp282
open scoped NNReal

/-- Graph node MG-MODEL-BOUNDS (MASS-GAP L737–747): whole-region
geometry and late scalar bounds, conditional only on the full MG-PSIp
conclusion. All subsequent predecessors are discharged internally. -/
theorem mgModelBounds_of_psiPrime {k : ℕ} {Λ R ρ₀ a u₀ A : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R d D Ω r φ)
    (hf : ContDiffOn ℝ 3 d (Icc 0 R))
    (hρ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R d ρ₀ < 1)
    (hu : u₀ ∈ Ico 0 a) (haρ : a ≤ 2 * ρ₀) (hDp : deltaP a ⊆ D)
    (hS1 : r (u₀,a) ≤ (1 - Elem.dataMass Λ R d ρ₀) ^ 3 / (2000 * (1 + |Λ|)))
    (hA : 0 < A)
    (hinit : sSup ((fun y => bondiX D r φ a (uB D r u₀,y) ^ 2) '' Icc 0 (r (u₀,a))) +
      ∫ y in (0 : ℝ)..r (u₀,a), partialV (bondiImage D r a) (bondiPsi D r φ a) (uB D r u₀,y) ^ 2 ≤ A ^ 2 / 1000)
    (CG C4 : ℝ≥0) :
    let σ : ℝ := 1 / 100
    let I := psiSlice D r φ a σ 0 0
    let Kψ := Real.sqrt (13 * (I + 25 * CG) * Real.exp (C4 * a))
    let δ := 1 - Elem.dataMass Λ R d ρ₀
    let X := bondiX D r φ a
    let w := bondiW D r φ a
    let gb := bondiGamBar D r a
    let U := bondiImage D r a
    let rs := r (u₀,a)
    let X₀ := sSup ((fun y => |X (uB D r u₀,y)|) '' Icc 0 rs)
    let H : ℝ → ℝ := fun y => (6 * Kψ / σ) * y ^ (σ / 2) + (2 * |Λ| * A / δ) * y
    let Mstar := 2 * X₀ + H rs + (1002/1000 : ℝ) *
      (24 * Kψ * rs ^ (σ / 2) / σ ^ 2 + 4 * |Λ| * A * rs / δ)
    let KX := Mstar + H rs
    ∀ (hMGPsiPrime :
      (∀ u ∈ Ico 0 a, psiSlice D r φ a σ 0 u + psiBulk D r φ a σ u ≤
        13 * (I + 25 * CG) * Real.exp (C4 * a)) ∧
      (∀ q ∈ bondiDomain D r 0 a, 0 < q.2 →
        |partialV (bondiImage D r a) (bondiW D r φ a) q| ≤ Kψ * q.2 ^ (-1 + σ / 2))),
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
  intro σ I Kψ δ X w gb U rs X₀ H Mstar KX hMGPsiPrime
  have hLip := mgLip_of_psiPrime hΛ hd hf hρ hm hu haρ hDp hS1 hA hinit CG C4 hMGPsiPrime
  have hfill : deltaP a ⊆ D ∩ {q : ℝ × ℝ | q.2 ≤ 2 * ρ₀} := fun p hp =>
    ⟨hDp hp,(mem_deltaP_iff.mp hp).2.2.1.trans haρ⟩
  exact mgModelBounds_of_lip hΛ hd hρ hm hu haρ hfill hLip

/-- Graph node MG-THM#K-bounds (MASS-GAP L752–754): the exact
six-way maximum K, with the actual compact remainder supremum, from
the full MG-PSIp conclusion. No downstream estimate is a premise. -/
theorem mgThm_K_bounds_of_psiPrime {k : ℕ} {Λ R ρ₀ a u₀ A : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R d D Ω r φ)
    (hf : ContDiffOn ℝ 3 d (Icc 0 R))
    (hρ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R d ρ₀ < 1)
    (hu : u₀ ∈ Ico 0 a) (haρ : a ≤ 2 * ρ₀) (hDp : deltaP a ⊆ D)
    (hS1 : r (u₀,a) ≤ (1 - Elem.dataMass Λ R d ρ₀) ^ 3 / (2000 * (1 + |Λ|)))
    (hA : 0 < A)
    (hinit : sSup ((fun y => bondiX D r φ a (uB D r u₀,y) ^ 2) '' Icc 0 (r (u₀,a))) +
      ∫ y in (0 : ℝ)..r (u₀,a), partialV (bondiImage D r a) (bondiPsi D r φ a) (uB D r u₀,y) ^ 2 ≤ A ^ 2 / 1000)
    (CG C4 : ℝ≥0) :
    let σ : ℝ := 1 / 100
    let I := psiSlice D r φ a σ 0 0
    let Kψ := Real.sqrt (13 * (I + 25 * CG) * Real.exp (C4 * a))
    let δ := 1 - Elem.dataMass Λ R d ρ₀
    let X := bondiX D r φ a
    let w := bondiW D r φ a
    let gb := bondiGamBar D r a
    let U := bondiImage D r a
    let rs := r (u₀,a)
    let X₀ := sSup ((fun y => |X (uB D r u₀,y)|) '' Icc 0 rs)
    let H : ℝ → ℝ := fun y => (6 * Kψ / σ) * y ^ (σ / 2) + (2 * |Λ| * A / δ) * y
    let Mstar := 2 * X₀ + H rs + (1002/1000 : ℝ) *
      (24 * Kψ * rs ^ (σ / 2) / σ ^ 2 + 4 * |Λ| * A * rs / δ)
    let KX := Mstar + H rs
    ∀ (hMGPsiPrime :
      (∀ u ∈ Ico 0 a, psiSlice D r φ a σ 0 u + psiBulk D r φ a σ u ≤
        13 * (I + 25 * CG) * Real.exp (C4 * a)) ∧
      (∀ q ∈ bondiDomain D r 0 a, 0 < q.2 →
        |partialV (bondiImage D r a) (bondiW D r φ a) q| ≤ Kψ * q.2 ^ (-1 + σ / 2))),
    ∃ Krem : ℝ,
      Krem = sSup ((remainderIntegrand D Ω r φ) '' remainderRegion u₀ a) ∧
      let cv := (1/2 : ℝ) * Real.exp (-2 * |Λ| * R^2 / δ)
      let K := max (2*KX) (max Krem (max ((4*cv^2)⁻¹)
        (max (1/δ) (max ((1 + |Λ| * R^2/δ)/2+1) cv⁻¹))))
      1 ≤ K ∧ ∀ p ∈ deltaP a,
        |partialU D φ p| + |partialV D φ p| ≤ K ∧
        K⁻¹ ≤ Ω p ∧ Ω p ≤ K ∧
        K⁻¹ ≤ partialV D r p ∧ partialV D r p ≤ K ∧
        K⁻¹ ≤ -partialU D r p ∧ -partialU D r p ≤ K := by
  intro σ I Kψ δ X w gb U rs X₀ H Mstar KX hMGPsiPrime
  have hLip := mgLip_of_psiPrime hΛ hd hf hρ hm hu haρ hDp hS1 hA hinit CG C4 hMGPsiPrime
  have hfill : deltaP a ⊆ D ∩ {q : ℝ × ℝ | q.2 ≤ 2 * ρ₀} := fun p hp =>
    ⟨hDp hp,(mem_deltaP_iff.mp hp).2.2.1.trans haρ⟩
  exact mgThm_K_bounds_of_lip hΛ hd hρ hm hu haρ hfill hLip

end CriticalCollapse.MgEndB

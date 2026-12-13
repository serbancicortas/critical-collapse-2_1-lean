module

public import CriticalCollapse.Proofs.MgEndB.CentreValue
public import CriticalCollapse.Proofs.MgEndB.LipAssembly

@[expose] public section
namespace CriticalCollapse.MgEndB
open Set MeasureTheory Mg155 Cont180 Mgd230 Mgv242 Mgh1290 Mgp282
open scoped NNReal

/-- Graph node MG-CENTRE-VALUE (MASS-GAP L703–718): the literal source
centre-supremum bound on the actual cone, conditional only on the complete
MG-PSIp conclusion at the fixed source constants. Holder and the incoming
transport argument are discharged internally. -/
theorem mgCentreValue_of_psiPrime {k : ℕ} {Λ R ρ₀ a u₀ A : ℝ} {d : ℝ → ℝ}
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
    ∀ u ∈ Ico u₀ a, sSup ((fun s => |X (uB D r s,0)|) '' Icc u₀ u) ≤ Mstar := by
  intro σ I Kψ δ X w gb U rs X₀ H Mstar KX hMGPsiPrime
  have hholder := mgHolder_of_psiPrime hΛ hd hf hρ hm hu haρ hDp hS1 hA hinit CG C4 hMGPsiPrime
  have hwr : ∀ q ∈ bondiDomain D r u₀ a, 0 < q.2 → |partialV U w q| ≤ Kψ * q.2 ^ (-1 + σ / 2) := by
    intro q hq hpos
    obtain ⟨p,hp,he⟩ := hq
    exact hMGPsiPrime.2 q ⟨p,⟨hu.1.trans hp.1,hp.2⟩,he⟩ hpos
  have hcentre := mgCentreValue_of_holder hΛ hd hρ hm hu haρ hDp (Real.sqrt_nonneg _) hA.le hwr hholder
  exact hcentre

/-- Graph node MG-LIP (MASS-GAP L720–733): all L1–L5, every geometry
clause and the finite compact remainder, conditional only on the complete
MG-PSIp conclusion. The source constants are fixed before the late time
and every point; Krem remains solution dependent. -/
theorem mgLip_of_psiPrime {k : ℕ} {Λ R ρ₀ a u₀ A : ℝ} {d : ℝ → ℝ}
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
      (∀ p ∈ deltaP a, u₀ ≤ p.1 →
        let q := chartMap (uB D r) r p
        let gam := bondiGam D Ω r a
        |X q| ≤ KX ∧
        |w q| ≤ Mstar + (2 * Kψ / σ) * rs ^ (σ / 2) ∧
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
      BddAbove ((remainderIntegrand D Ω r φ) '' remainderRegion u₀ a) := by
  intro σ I Kψ δ X w gb U rs X₀ H Mstar KX hMGPsiPrime
  have hholder := mgHolder_of_psiPrime hΛ hd hf hρ hm hu haρ hDp hS1 hA hinit CG C4 hMGPsiPrime
  have hwr : ∀ q ∈ bondiDomain D r u₀ a, 0 < q.2 → |partialV U w q| ≤ Kψ * q.2 ^ (-1 + σ / 2) := by
    intro q hq hpos
    obtain ⟨p,hp,he⟩ := hq
    exact hMGPsiPrime.2 q ⟨p,⟨hu.1.trans hp.1,hp.2⟩,he⟩ hpos
  have hcentre := mgCentreValue_of_holder hΛ hd hρ hm hu haρ hDp (Real.sqrt_nonneg _) hA.le hwr hholder
  exact mgLip_of_holder_centre hΛ hd hρ hm hu haρ hDp (Real.sqrt_nonneg _) hA.le hS1 hwr hholder hcentre

end CriticalCollapse.MgEndB

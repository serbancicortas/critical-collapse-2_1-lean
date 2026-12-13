module

public import CriticalCollapse.Proofs.Mgapp295.H2YoungIntegral
public import CriticalCollapse.Proofs.Mgapp295.H2SharpAlgebra

@[expose] public section
namespace CriticalCollapse.MgEndA
open Set MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgh2292 Mgi284 Mgapp295

/-- Graph node `MG-H2#h2bc`, finite-supremum consumer (landing-audit repair):
the source H2a slice bound and sharp absorption, together with inherited S1,
imply H2b and both bounds of H2c, with the exact source eta.
All Hardy, geometric, and second-derivative inputs are proved in the Bondi model. -/
theorem mgH2_h2bc_complete_of_sliceBounds {k : ℕ} {Λ R δ I0 E : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a ρ₀ u₀ : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    (ha : 0 < a) (ha2 : a ≤ 2 * ρ₀)
    (hDp : deltaP a ⊆ D) (hv : ∀ p ∈ deltaP a, 0 < partialV D r p)
    (hu : u₀ ∈ Ico 0 a) (hδ : δ = 1 - Elem.dataMass Λ R φd ρ₀)
    (hS1 : r (u₀,a) ≤ δ ^ 3 / (2000 * (1 + |Λ|)))
    (_hI0 : I0 = ∫ y in (0 : ℝ)..r (u₀,a),
      y * partialV (bondiImage D r a) (bondiW D r φ a) (uB D r u₀,y) ^ 2)
    (hE0 : 0 ≤ E) (hA : E ^ 2 ≤ (10001 / 10000 : ℝ) * I0)
    (hE : ∀ t ∈ Ico u₀ a,
      (∫ y in (0 : ℝ)..r (t,a), y * partialV (bondiImage D r a) (bondiW D r φ a) (uB D r t,y) ^ 2) ≤
        E ^ 2) :
    let S2 := fun t => ∫ y in (0 : ℝ)..r (t,a),
      y * partialV (bondiImage D r a) (bondiX D r φ a) (uB D r t,y) ^ 2
    let H := fun t => ∫ y in (0 : ℝ)..r (t,a),
      (bondiW D r φ a (uB D r t,y) - bondiGamBar D r a (uB D r t,y) * bondiX D r φ a (uB D r t,y)) ^ 2 / y
    let eta := 2 * |Λ| * r (u₀,a) / δ ^ (3 / 2 : ℝ)
    BddAbove (H '' Ico u₀ a) ∧ sSup (H '' Ico u₀ a) ≤ E ^ 2 ∧
      BddAbove (S2 '' Ico u₀ a) ∧ sSup (S2 '' Ico u₀ a) ≤ (3 * E + eta) ^ 2 ∧
      (∀ t ∈ Ico u₀ a, H t ≤ E ^ 2 ∧ S2 t ≤ (3 * E + eta) ^ 2) ∧
      (3 * E + eta) ^ 2 ≤ 10 * I0 + 1 ∧ eta ≤ 1 / 1000 := by
  dsimp only
  let S2 := fun t => ∫ y in (0 : ℝ)..r (t,a),
    y * partialV (bondiImage D r a) (bondiX D r φ a) (uB D r t,y) ^ 2
  let eta := 2 * |Λ| * r (u₀,a) / δ ^ (3 / 2 : ℝ)
  have hreg := mgReg_regularRegion hΛ hd hρ₀ hm
  have hδ0 : 0 < δ := hδ ▸ hreg.1
  have hδ1 : δ ≤ 1 := hδ ▸ hreg.2.1
  have hrs : 0 ≤ r (u₀,a) := (hd.2.2.2.2.2.2.1 _ (hDp
    (mem_deltaP_iff.mpr ⟨hu.1,hu.2.le,le_rfl,hu.2⟩))).1
  have hη := mgH2_eta_sq_small hδ0 hδ1 hrs hS1
  have hη0 : 0 ≤ eta := by dsimp only [eta]; positivity
  have hηsq : eta ^ 2 = (2 * |Λ| / δ) ^ 2 * r (u₀,a) ^ 2 / δ := by
    dsimp only [eta]
    rw [mgH2_eta_denominator hδ0]
    simp only [div_pow,mul_pow,Real.sq_sqrt hδ0.le]
    field_simp
  have hη1 : eta ≤ 1 / 1000 := by rw [← hηsq] at hη; nlinarith only [hη,hη0]
  let H := fun t => ∫ y in (0 : ℝ)..r (t,a),
    (bondiW D r φ a (uB D r t,y) - bondiGamBar D r a (uB D r t,y) * bondiX D r φ a (uB D r t,y)) ^ 2 / y
  have hHardy : ∀ t ∈ Ico u₀ a, H t ≤ E ^ 2 := by
    intro t ht
    have ht0 : t ∈ Ico 0 a := ⟨hu.1.trans ht.1,ht.2⟩
    have hb : 0 ≤ r (t,a) := (hd.2.2.2.2.2.2.1 _ (hDp
      (mem_deltaP_iff.mpr ⟨ht0.1,ht.2.le,le_rfl,ht.2⟩))).1
    exact (mgH2_hardy_slice hΛ hd ha hDp hv ht0 ⟨hb,le_rfl⟩).2.trans (hE t ht)
  have hSecond : ∀ t ∈ Ico u₀ a, S2 t ≤ (3 * E + eta) ^ 2 := by
    intro t ht
    have ht0 : t ∈ Ico 0 a := ⟨hu.1.trans ht.1,ht.2⟩
    have hbt : 0 ≤ r (t,a) := (hd.2.2.2.2.2.2.1 _ (hDp
      (mem_deltaP_iff.mpr ⟨ht0.1,ht.2.le,le_rfl,ht.2⟩))).1
    have hbrs := radius_decreasing hd hΛ hDp hv hu hρ₀ hm ha2 ht ht.2.le le_rfl
    have hbsq : r (t,a) ^ 2 ≤ r (u₀,a) ^ 2 := by nlinarith
    have hηt : (2 * |Λ| / δ) ^ 2 * r (t,a) ^ 2 / δ ≤ (2 * |Λ| / δ) ^ 2 * r (u₀,a) ^ 2 / δ := by
      refine (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hbsq (sq_nonneg (2 * |Λ| / δ))) hδ0.le)
    apply mgH2_young_optimize (show 0 ≤ 3 * E by positivity) hη0
    intro ε hε
    have hs := mgH2_h2c_slice_young hε hΛ hd hρ₀ hm ha ha2 hDp hv ht0
    dsimp only at hs
    rw [← hδ] at hs
    have hEs := mul_le_mul_of_nonneg_left (hE t ht) (show 0 ≤ 9 * (1 + ε) by positivity)
    have hηs := mul_le_mul_of_nonneg_left (hηt.trans_eq hηsq.symm) (show 0 ≤ 1 + 1 / ε by positivity)
    change S2 t ≤ _ at hs
    have hηs' : (1 + 1 / ε) * (2 * |Λ| / δ) ^ 2 * r (t,a) ^ 2 / δ ≤ (1 + 1 / ε) * eta ^ 2 := by
      convert hηs using 1
      ring
    nlinarith only [hs,hEs,hηs']
  exact ⟨⟨E ^ 2, by rintro _ ⟨t,ht,rfl⟩; exact hHardy t ht⟩,
    mgH2_hardy_sup_of_slice_bound hΛ hd ha hDp hv hu hE,
    ⟨(3 * E + eta) ^ 2, by rintro _ ⟨t,ht,rfl⟩; exact hSecond t ht⟩,
    csSup_le ⟨S2 u₀,u₀,⟨le_rfl,hu.2⟩,rfl⟩ (by rintro _ ⟨t,ht,rfl⟩; exact hSecond t ht),
    (fun t ht => ⟨hHardy t ht,hSecond t ht⟩),
    mgH2_h2c_closing hη0 hη1 hA,hη1⟩

end CriticalCollapse.MgEndA

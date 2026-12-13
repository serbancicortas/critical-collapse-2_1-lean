module

public import CriticalCollapse.Proofs.Mgi284.H2Integral
public import CriticalCollapse.Proofs.Mgi284.Algebra

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgh2292

/-- Graph node `MG-H2#h2bc`, conditional consumer:
the slice consequence of sharp H2a and the inherited S1 smallness imply the
source uniform H2c conclusion S₂≤10 I₀+1. I₀ is the actual initial w energy;
all Hardy, geometric, and second-derivative estimates are proved in the model. -/
theorem mgH2_h2c_sup_of_slice_bound {k : ℕ} {Λ R δ I0 : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a ρ₀ u₀ : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    (ha : 0 < a) (ha2 : a ≤ 2 * ρ₀)
    (hDp : deltaP a ⊆ D) (hv : ∀ p ∈ deltaP a, 0 < partialV D r p)
    (hu : u₀ ∈ Ico 0 a) (hδ : δ = 1 - Elem.dataMass Λ R φd ρ₀)
    (hS1 : r (u₀,a) ≤ δ ^ 3 / (2000 * (1 + |Λ|)))
    (hI0 : I0 = ∫ y in (0 : ℝ)..r (u₀,a),
      y * partialV (bondiImage D r a) (bondiW D r φ a) (uB D r u₀,y) ^ 2)
    (hE : ∀ t ∈ Ico u₀ a,
      (∫ y in (0 : ℝ)..r (t,a), y * partialV (bondiImage D r a) (bondiW D r φ a) (uB D r t,y) ^ 2) ≤
        (10001 / 10000 : ℝ) * I0) :
    let S2 := fun t => ∫ y in (0 : ℝ)..r (t,a),
      y * partialV (bondiImage D r a) (bondiX D r φ a) (uB D r t,y) ^ 2
    sSup (S2 '' Ico u₀ a) ≤ 10 * I0 + 1 := by
  dsimp only
  let S2 := fun t => ∫ y in (0 : ℝ)..r (t,a),
    y * partialV (bondiImage D r a) (bondiX D r φ a) (uB D r t,y) ^ 2
  have hreg := mgReg_regularRegion hΛ hd hρ₀ hm
  have hδ0 : 0 < δ := hδ ▸ hreg.1
  have hδ1 : δ ≤ 1 := hδ ▸ hreg.2.1
  have hrs : 0 ≤ r (u₀,a) := (hd.2.2.2.2.2.2.1 _ (hDp
    (mem_deltaP_iff.mpr ⟨hu.1,hu.2.le,le_rfl,hu.2⟩))).1
  have hI : 0 ≤ I0 := by
    rw [hI0]
    exact intervalIntegral.integral_nonneg hrs (fun y hy => mul_nonneg hy.1 (sq_nonneg _))
  have hη := mgH2_eta_sq_small hδ0 hδ1 hrs hS1
  change sSup (S2 '' Ico u₀ a) ≤ 10 * I0 + 1
  apply csSup_le (show (S2 '' Ico u₀ a).Nonempty from ⟨S2 u₀,u₀,⟨le_rfl,hu.2⟩,rfl⟩)
  rintro _ ⟨t,ht,rfl⟩
  have ht0 : t ∈ Ico 0 a := ⟨hu.1.trans ht.1,ht.2⟩
  have hbt : 0 ≤ r (t,a) := (hd.2.2.2.2.2.2.1 _ (hDp
    (mem_deltaP_iff.mpr ⟨ht0.1,ht.2.le,le_rfl,ht.2⟩))).1
  have hbrs := radius_decreasing hd hΛ hDp hv hu hρ₀ hm ha2 ht ht.2.le le_rfl
  have hbsq : r (t,a) ^ 2 ≤ r (u₀,a) ^ 2 := by nlinarith
  have hηt : (2 * |Λ| / δ) ^ 2 * r (t,a) ^ 2 / δ ≤ (1 / 1000000 : ℝ) := by
    refine (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hbsq (sq_nonneg (2 * |Λ| / δ))) hδ0.le).trans hη
  have hs := mgH2_h2c_slice hΛ hd hρ₀ hm ha ha2 hDp hv ht0
  dsimp only at hs
  rw [← hδ] at hs
  have hEs := hE t ht
  have hηs := mul_le_mul_of_nonneg_left hηt (by norm_num : (0 : ℝ) ≤ 101)
  change S2 t ≤ _ at hs
  change S2 t ≤ 10 * I0 + 1
  have hηs' : 101 * (2 * |Λ| / δ) ^ 2 * r (t,a) ^ 2 / δ ≤ (101 / 1000000 : ℝ) := by
    convert hηs using 1 <;> ring
  nlinarith only [hs,hEs,hηs',hI]

end CriticalCollapse.Mgi284

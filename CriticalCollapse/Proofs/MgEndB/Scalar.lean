module

public import CriticalCollapse.Proofs.MgEndB.Geometry

@[expose] public section
namespace CriticalCollapse.MgEndB
open Set Mg155 Cont180

/-- Scalar identities of MG-MODEL-BOUNDS:
both model derivatives equal the corresponding positive gauge factor
times the absolute value of the actual pulled-back Bondi derivative. -/
theorem model_scalar_identities {k : ℕ} {Λ R ρ₀ a : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R d D Ω r φ)
    (hρ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R d ρ₀ < 1)
    (ha : 0 < a) (haρ : a ≤ 2 * ρ₀) (hDp : deltaP a ⊆ D) :
    ∀ p ∈ deltaP a,
      |partialV D φ p| = partialV D r p *
        |bondiX D r φ a (chartMap (uB D r) r p)| ∧
      |partialU D φ p| = derivWithin (uB D r) (Ico 0 a) p.1 *
        |bondiY D r φ a (chartMap (uB D r) r p)| := by
  have hv : ∀ q ∈ deltaP a, 0 < partialV D r q := fun q hq =>
    ((mgReg_regularRegion hΛ hd hρ hm).2.2 q (hDp hq)
      ((mem_deltaP_iff.mp hq).2.2.1.trans haρ)).1
  obtain ⟨hSU,_,_,_,_,_,hAS⟩ := bondi_ctx hΛ hd ha hDp hv
  intro p hp
  have hφD := dn_dφ hd.2.2.2.2.2.1 (hDp hp)
  have hφV := Model2.partialV_subset hDp hSU hp hφD
  have hφU := Model2.partialU_subset hDp hSU hp hφD
  have hA := hv p hp
  have hC := (mgBondiGauge hΛ hd ha hDp hv).1 p.1 (fst_mem_Ico hp)
  have hcpos : 0 < bondiC D r p := by simpa only [bondiC] using hC.2.1
  have hcd : derivWithin (uB D r) (Ico 0 a) p.1 = bondiC D r p :=
    hC.1.derivWithin ((uniqueDiffOn_Ico 0 a) p.1 (fst_mem_Ico hp))
  constructor
  · rw [val_X hΛ hd ha hDp hv hp,hφV,(hAS p hp).1,abs_div,abs_of_pos hA]
    field_simp
  · rw [val_Y hΛ hd ha hDp hv hp,hφU,hcd,abs_div,abs_of_pos hcpos]
    field_simp

/-- Scalar estimate step for MG-MODEL-BOUNDS:
the two Lipschitz clauses L1 and L3 yield both scalar bounds, preserving
both identities as conclusions. This helper does not assert the full LIP node. -/
theorem model_scalar_bounds {k : ℕ} {Λ R ρ₀ a KX : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R d D Ω r φ)
    (hρ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R d ρ₀ < 1)
    (ha : 0 < a) (haρ : a ≤ 2 * ρ₀) (hDp : deltaP a ⊆ D)
    {p : ℝ × ℝ} (hp : p ∈ deltaP a)
    (hX : |bondiX D r φ a (chartMap (uB D r) r p)| ≤ KX)
    (hY : |bondiY D r φ a (chartMap (uB D r) r p)| ≤ (501 / 1000 : ℝ) * KX) :
    |partialV D φ p| = partialV D r p * |bondiX D r φ a (chartMap (uB D r) r p)| ∧
    |partialV D φ p| ≤ KX / 2 ∧
    |partialU D φ p| = derivWithin (uB D r) (Ico 0 a) p.1 *
      |bondiY D r φ a (chartMap (uB D r) r p)| ∧
    |partialU D φ p| ≤ (501 / 1000 : ℝ) * KX := by
  have hid := model_scalar_identities hΛ hd hρ hm ha haρ hDp p hp
  have hg := model_geometry_triangle hΛ hd hρ hm ha haρ hDp p hp
  have hX0 : 0 ≤ KX := (abs_nonneg _).trans hX
  have hc0 : 0 ≤ derivWithin (uB D r) (Ico 0 a) p.1 :=
    (by positivity : 0 ≤ 2 * ((1/2 : ℝ) * Real.exp
      (-2 * |Λ| * R ^ 2 / (1 - Elem.dataMass Λ R d ρ₀)))).trans hg.2.2.1
  refine ⟨hid.1,?_,hid.2,?_⟩
  · rw [hid.1]
    have hh := mul_le_mul hg.2.1 hX (abs_nonneg _) (by norm_num : (0:ℝ)≤1/2)
    linarith only [hh]
  · rw [hid.2]
    have hh := mul_le_mul hg.2.2.2.1 hY (abs_nonneg _) zero_le_one
    simpa only [one_mul] using hh

end CriticalCollapse.MgEndB

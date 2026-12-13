module

public import CriticalCollapse.Proofs.MgEndB.Scalar
public import CriticalCollapse.Proofs.Mg155.Lip

@[expose] public section
namespace CriticalCollapse.MgEndB
open Set Mg155 Cont180

/-- Graph node MG-THM#K-bounds: the COMPLETE
MG-LIP predecessor, including L1–L5, every MG-GEOM clause and finite compact
remainder, discharges the source K bounds. Geometry and both model scalar
identities are proved internally, rather than assumed as proof steps. -/
theorem mgThm_K_bounds_of_lip {k : ℕ} {Λ R ρ₀ a u₀ Kψ A : ℝ} {d : ℝ → ℝ}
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
  intro δ σ X₀ H Mstar KX MG_LIP
  have ha : 0 < a := hu.1.trans_lt hu.2
  have hDp : deltaP a ⊆ D := fun _ hp => (hfill hp).1
  let cv := (1/2 : ℝ) * Real.exp (-2 * |Λ| * R^2 / δ)
  have hδ := (mgReg_regularRegion hΛ hdev hρ hm).1
  have hδ1 := (mgReg_regularRegion hΛ hdev hρ hm).2.1
  have hcv : 0 < cv := mul_pos (by norm_num) (Real.exp_pos _)
  have hcv4 : 0 < 4*cv^2 := by positivity
  have hBdd := MG_LIP.2
  let Krem := sSup ((remainderIntegrand D Ω r φ) '' remainderRegion u₀ a)
  let K := max (2*KX) (max Krem (max ((4*cv^2)⁻¹)
    (max (1/δ) (max ((1 + |Λ| * R^2/δ)/2+1) cv⁻¹))))
  have hKX : 2*KX ≤ K := le_max_left _ _
  have hKr : Krem ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hKΩ : (4*cv^2)⁻¹ ≤ K :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hKδ : 1/δ ≤ K :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hKu : (1 + |Λ| * R^2/δ)/2+1 ≤ K :=
    (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  have hKcv : cv⁻¹ ≤ K :=
    (le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  have h1δ : 1 ≤ 1/δ := (le_div_iff₀ hδ).mpr (by simpa only [one_mul] using hδ1)
  have hK1 : 1 ≤ K := h1δ.trans hKδ
  have hKpos : 0 < K := zero_lt_one.trans_le hK1
  have hKiΩ : K⁻¹ ≤ 4*cv^2 := (inv_le_comm₀ hKpos hcv4).mpr hKΩ
  have hKicv : K⁻¹ ≤ cv := (inv_le_comm₀ hKpos hcv).mpr hKcv
  refine ⟨Krem,rfl,hK1,fun p hp => ?_⟩
  have hpD := (hfill hp).1
  obtain ⟨hVlo,hVhi,_hBlo,_hBhi,hΩlo,hΩhi,hUlo,hUhi⟩ :=
    model_geometry_triangle hΛ hdev hρ hm ha haρ hDp p hp
  have hscalar : |partialU D φ p| + |partialV D φ p| ≤ K := by
    by_cases hlate : u₀ ≤ p.1
    · obtain ⟨_heV,hVφ,_heU,hUφ⟩ := model_scalar_bounds hΛ hdev hρ hm ha haρ hDp hp
        (MG_LIP.1 p hp hlate).1 (MG_LIP.1 p hp hlate).2.2.1
      have hX0 : 0 ≤ KX := by have := abs_nonneg (partialV D φ p); linarith only [this,hVφ]
      linarith only [hVφ,hUφ,hX0,hKX]
    · have hpQ : p ∈ remainderRegion u₀ a := by
        have hh := mem_deltaP_iff.mp hp
        exact ⟨hh.1,le_of_not_ge hlate,hh.2.1,hh.2.2.1⟩
      have hsum : |partialU D φ p| + |partialV D φ p| ≤ remainderIntegrand D Ω r φ p := by
        have hΩ := hdev.2.2.2.2.2.1.2.2.2.2.2.1 p hpD
        have hreg := (mgReg_regularRegion hΛ hdev hρ hm).2.2 p hpD (hfill hp).2
        unfold remainderIntegrand
        have hOinv : 0 ≤ (Ω p)⁻¹ := inv_nonneg.mpr hΩ.le
        have hVinv : 0 ≤ (partialV D r p)⁻¹ := inv_nonneg.mpr hreg.1.le
        have hUinv : 0 ≤ |partialU D r p|⁻¹ := inv_nonneg.mpr (abs_nonneg _)
        linarith only [hΩ,hOinv,hreg.1,hVinv,abs_nonneg (partialU D r p),hUinv]
      exact hsum.trans ((le_csSup hBdd ⟨p,hpQ,rfl⟩).trans hKr)
  exact ⟨hscalar,hKiΩ.trans hΩlo,hΩhi.trans hKδ,
    hKicv.trans hVlo,hVhi.trans (by linarith only [hK1]),
    hKicv.trans hUlo,hUhi.trans (by linarith only [hKu])⟩

end CriticalCollapse.MgEndB

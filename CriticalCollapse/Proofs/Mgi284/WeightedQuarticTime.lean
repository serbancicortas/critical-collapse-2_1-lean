module

public import CriticalCollapse.Proofs.Mgi284.WeightedQuarticBulk
public import CriticalCollapse.Proofs.Mgi284.WeightedMeasure
public import CriticalCollapse.Proofs.Mgi284.WeightedErrors

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282

/-- Graph node `MG-H1-IMP#weighted-energy`:
the weighted quartic bulk on each full-cone truncation is bounded by the
source radial constant times the Bondi time width, at most 2r*. -/
theorem mgH1Imp_quarticBulk_integrated {k : ℕ} {Λ R ρ A : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a ρ₀ : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) (ha2 : a ≤ 2 * ρ₀)
    (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    {u₀ u₁ : ℝ} (hu : u₀ ∈ Ico 0 a) (h01 : u₀ ≤ u₁) (h1a : u₁ < a)
    (hH1 : ∀ q ∈ bondiDomain D r u₀ a, |q.2 * bondiX D r φ a q| ≤ (34 / 1000 : ℝ) * A) :
    let δ := 1 - Elem.dataMass Λ R φd ρ₀
    (∫ s in (uB D r u₀)..(uB D r u₁),
      ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s (r (u₀,a)),
        (1 + ρ) * y ^ (-ρ) * (|Λ| * bondiGam D Ω r a (s,y) * bondiPsi D r φ a (s,y) ^ 4 / (4 * y ^ 2))) ≤
      (1 + ρ) * (3 / 2500 : ℝ) * |Λ| * A ^ 2 * r (u₀,a) ^ (2 - ρ) / δ ^ 2 := by
  dsimp only
  let U := bondiImage D r a
  let X := bondiX D r φ a
  let gam := bondiGam D Ω r a
  let ps := bondiPsi D r φ a
  let δ := 1 - Elem.dataMass Λ R φd ρ₀
  let rs := r (u₀,a)
  let C := (1 + ρ) * (3 / 2500 : ℝ) * |Λ| * A ^ 2 * rs ^ (1 - ρ) / (2 * δ ^ 2)
  let F := fun q : ℝ × ℝ => (1 + ρ) * q.2 ^ (-ρ) * (|Λ| * gam q * ps q ^ 4 / (4 * q.2 ^ 2))
  let G := fun q : ℝ × ℝ => (1 + ρ) * |Λ| * gam q * q.2 ^ 4 * X q ^ 4 / 4
  have ha : 0 < a := hu.1.trans_lt hu.2
  have hδ : 0 < δ := (mgReg_regularRegion hΛ hd hρ₀ hm).1
  have hrs : 0 < rs := by
    have hz : r (u₀,u₀) = 0 := (hd.2.2.2.2.2.2.1 _ (hDp
      (mem_deltaP_iff.mpr ⟨hu.1,le_rfl,hu.2.le,hu.2⟩))).2.mpr rfl
    have hh := slice_radius_lt hd hΛ hDp hv hu (show u₀ ∈ Ico u₀ a from ⟨le_rfl,hu.2⟩)
    rwa [hz] at hh
  have hspec := generatorV_spec hd hDp hv hu (show rs ∈ Icc 0 (r (u₀,a)) from ⟨hrs.le,le_rfl⟩)
  have hgend : generatorV hd hDp hv hu rs ⟨hrs.le,le_rfl⟩ = a :=
    (radius_slice_strictMono hd hDp hv hu).injOn hspec.1 ⟨hu.2.le,le_rfl⟩ hspec.2
  have h1v : u₁ ≤ generatorV hd hDp hv hu rs ⟨hrs.le,le_rfl⟩ := by rw [hgend]; exact h1a.le
  have hXc : ContinuousOn X U := fun q hq =>
    (bondiX_differentiableWithinAt (φ := φ) hΛ hd ha hDp hv hq).continuousWithinAt
  have hgamc := (fullBondi_geometric_regularity hΛ hd ha hDp hv).2.1.continuousOn
  have hGc : ContinuousOn G U :=
    (((continuousOn_const.mul hgamc).mul (continuousOn_snd.pow 4)).mul (hXc.pow 4)).div_const 4
  have hFG : ∀ q ∈ U, 0 < q.2 → F q = q.2 ^ (-ρ) * G q := by
    intro q hq hq0
    have he := bondiPsi_sq (D := D) (r := r) (φ := φ) (a := a) hq0.le
    have he4 : ps q ^ 4 = (q.2 ^ 3 * X q ^ 2) ^ 2 := by rw [← he]; ring
    dsimp only [F,G]
    rw [he4]
    field_simp [hq0.ne']
  have hFi := weighted_slice_integral_intervalIntegrable hΛ hρ₀ hm hd hDp hv ha2 hu
    (show rs ∈ Ioc 0 (r (u₀,a)) from ⟨hrs,le_rfl⟩) h01 h1a h1v hρ1 hGc hFG
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  let s0 := uB D r u₀
  let s1 := uB D r u₁
  have hmono := uB_strictMono hd hDp hΛ ha.le
  have hs01 : s0 ≤ s1 := hmono.monotoneOn ⟨hu.1,hu.2.le⟩ ⟨hu.1.trans h01,h1a.le⟩ h01
  have hB := intervalIntegral.integral_mono_on hs01 hFi (intervalIntegrable_const (c := C)) (fun s hs => ?_)
  swap
  · obtain ⟨t,ht,rfl⟩ := uB_exists_time hd hΛ hDp hv hu h01 h1a hs
    have hh := mgH1Imp_quarticBulk_slice (A := A) hΛ hd hρ₀ hm hDp hv ha2 hρ hρ1 hu ⟨ht.1,ht.2.trans_lt h1a⟩ hH1
    change (∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu (uB D r t) rs, F (uB D r t,y)) ≤ C
    rw [generatorRadius_outer' hΛ hd hDp hv hu h01 h1a ht]
    exact hh
  have hwidth : s1 - s0 ≤ 2 * rs := by
    have h1 : s1 ≤ uB D r a := hmono.monotoneOn ⟨hu.1.trans h01,h1a.le⟩ ⟨ha.le,le_rfl⟩ h1a.le
    have hh := mgDomain_timeWidth hd hΛ hDp hu
    dsimp only [s0,s1,rs] at *
    linarith
  rw [intervalIntegral.integral_const, smul_eq_mul] at hB
  have hh := hB.trans (mul_le_mul_of_nonneg_right hwidth hC)
  have hp : rs ^ (2 - ρ) = rs * rs ^ (1 - ρ) := by
    rw [show (2 - ρ : ℝ) = 1 + (1 - ρ) by ring, Real.rpow_add hrs, Real.rpow_one]
  change _ ≤ (1 + ρ) * (3 / 2500 : ℝ) * |Λ| * A ^ 2 * rs ^ (2 - ρ) / δ ^ 2
  rw [hp]
  convert hh using 1
  dsimp only [C]
  ring

/-- Graph node `MG-H1-IMP#weighted-energy`:
at ρ=1/100 the integrated quartic constant is at most 1.3·10⁻⁶ A² under S1. -/
theorem mgH1Imp_quarticBulk_small {Λ δ rs A : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hrs : 0 ≤ rs) (hS1 : rs ≤ δ ^ 3 / (2000 * (1 + |Λ|))) :
    (1 + (1 / 100 : ℝ)) * (3 / 2500 : ℝ) * |Λ| * A ^ 2 * rs ^ (2 - (1 / 100 : ℝ)) / δ ^ 2 ≤
      (13 / 10000000 : ℝ) * A ^ 2 := by
  have hsmall := mgH1Imp_linearSmallness hδ0 hδ1 hrs hS1
  have hr1 : rs ≤ 1 := (Ms237.shrink1_numerics hδ0 hδ1 hrs hS1).1.trans (by norm_num)
  have hp : rs ^ (1 - (1 / 100 : ℝ)) ≤ 1 := Real.rpow_le_one hrs hr1 (by norm_num)
  have hnonneg := Real.rpow_nonneg hrs (1 - (1 / 100 : ℝ))
  have he : rs ^ (2 - (1 / 100 : ℝ)) = rs * rs ^ (1 - (1 / 100 : ℝ)) := by
    rw [show (2 - (1 / 100 : ℝ)) = (1 - (1 / 100 : ℝ)) + 1 by ring,
      Real.rpow_add_one' hrs (by norm_num)]
    ring
  rw [he]
  have hL := abs_nonneg Λ
  have hnum := mul_le_mul hsmall hp hnonneg (by norm_num : (0 : ℝ) ≤ 1 / 2000)
  have hh := mul_le_mul_of_nonneg_right hnum (sq_nonneg A)
  have heq : (1 + (1 / 100 : ℝ)) * (3 / 2500 : ℝ) * |Λ| * A ^ 2 *
      (rs * rs ^ (1 - (1 / 100 : ℝ))) / δ ^ 2 =
      (303 / 250000 : ℝ) * (|Λ| * rs / δ ^ 2 * rs ^ (1 - (1 / 100 : ℝ)) * A ^ 2) := by ring
  rw [heq]
  nlinarith only [hh, sq_nonneg A]

end CriticalCollapse.Mgi284

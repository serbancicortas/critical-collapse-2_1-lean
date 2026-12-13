module

public import CriticalCollapse.Proofs.Mgh1290.Transport
public import CriticalCollapse.Proofs.Mgh1290.HardyIbp
public import CriticalCollapse.Proofs.Mgv242.Quartic
public import CriticalCollapse.Proofs.Ms237.Shrink
public import CriticalCollapse.Proofs.Mgp282.H1ModelSupremum

@[expose] public section
namespace CriticalCollapse.Mgh1b296
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290 Ms237
open scoped ENNReal

private lemma step7_numeric_combine
    {Su_val Su_R1 Su0_val S0_R1 Bulk_val I_BP I_BQ I_PQ I_P I_Q I_PT I_Gm I_Rhs
      I_Egeom1 I_Equart I_Eqbdry I_Eqbulk c A : ℝ}
    (hc_nn : 0 ≤ c) (hc_le : c ≤ 1 / 4000000)
    (hBP_nn : 0 ≤ I_BP) (hBQ_nn : 0 ≤ I_BQ) (hBulk_nn : 0 ≤ Bulk_val)
    (hSu_eq : Su_val = Su_R1) (hS0_eq : S0_R1 = Su0_val)
    (hBulk_eq : Bulk_val = I_BP + I_BQ) (hPQ_split : I_PQ = I_P + I_Q)
    (hP_le : I_BP ≤ I_P) (hQ_le : I_BQ ≤ I_Q)
    (hhi : Su_R1 + 1 / 8 * I_PQ - 1 / 2 * I_Gm ≤ Su_R1 + I_PT)
    (htr : Su_R1 + I_PT = S0_R1 + I_Rhs)
    (hRhs : I_Rhs = I_Egeom1 + I_Equart)
    (hGm : 1 / 2 * I_Gm ≤ c * I_BQ) (hE1 : I_Egeom1 ≤ 3 * c * I_BP)
    (hEquart : I_Equart ≤ I_Eqbdry + I_Eqbulk)
    (hEqbulk : I_Eqbulk ≤ c * A ^ 2) (hEqbdry : I_Eqbdry ≤ 2 * c * I_BP)
    (hSu0 : Su0_val ≤ A ^ 2 / 1000) :
    Su_val + Bulk_val / 16 ≤ A ^ 2 / 1000 + (25 / 100000000 : ℝ) * A ^ 2 := by
  have hcomb : c * I_BQ + (3 * c * I_BP + 2 * c * I_BP) ≤ 6 * c * Bulk_val := by
    rw [hBulk_eq]
    have h1 : 5 * c * I_BP ≤ 6 * c * I_BP := mul_le_mul_of_nonneg_right (by linarith) hBP_nn
    have h2 : c * I_BQ ≤ 6 * c * I_BQ := mul_le_mul_of_nonneg_right (by linarith) hBQ_nn
    linarith
  have hc6 : 6 * c ≤ 1 / 16 := by linarith
  have h6c : 6 * c * Bulk_val ≤ Bulk_val / 16 := by
    calc 6 * c * Bulk_val ≤ (1 / 16 : ℝ) * Bulk_val := mul_le_mul_of_nonneg_right hc6 hBulk_nn
      _ = Bulk_val / 16 := by ring
  have hA_term : c * A ^ 2 ≤ (25 / 100000000 : ℝ) * A ^ 2 :=
    mul_le_mul_of_nonneg_right (hc_le.trans (by norm_num)) (sq_nonneg A)
  linarith

section Helpers

variable {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
  {Ω r φ : ℝ × ℝ → ℝ} {a : ℝ}
variable (hΛ : Λ < 0) {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
  (hd : IsDevelopment k Λ R φd D Ω r φ) (ha : 0 < a)
  (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) (ha2 : a ≤ 2 * ρ₀)
include hΛ hρ₀ hm hd ha hDp hv ha2

omit hρ₀ hm ha2 in
/-- On the Bondi image, `∂_r γ = γ · r · X²` (from `(B2)` and differentiability of `γ`). -/
lemma bondiGam_partialV_eq {q : ℝ × ℝ} (hq : q ∈ bondiImage D r a) :
    partialV (bondiImage D r a) (bondiGam D Ω r a) q =
      bondiGam D Ω r a q * q.2 * bondiX D r φ a q ^ 2 := by
  obtain ⟨p, hp, rfl⟩ := hq
  have hUD := bondiImage_uniqueDiffWithinAt hΛ hd ha hDp hv hp
  have hgam_diff := (fullBondi_geometric_regularity hΛ hd ha hDp hv).2.1 _
    (mem_image_of_mem _ hp)
  have hgam_pos : 0 < bondiGam D Ω r a (chartMap (uB D r) r p) := by
    rw [val_gam hΛ hd ha hDp hv hp]
    have hg := (MassGap194.geom_dn hΛ hd ha hDp hv hp).2.2.1
    rwa [gamD hΛ hd ha hDp hv hp] at hg
  have hlog := partialV_comp_real hUD (Real.hasDerivAt_log hgam_pos.ne') hgam_diff
  have hB2 := clause_B2 hΛ hd ha hDp hv _ (mem_image_of_mem _ hp)
  rw [hB2] at hlog
  have hne : bondiGam D Ω r a (chartMap (uB D r) r p) ≠ 0 := hgam_pos.ne'
  calc
    partialV (bondiImage D r a) (bondiGam D Ω r a) (chartMap (uB D r) r p)
      = bondiGam D Ω r a (chartMap (uB D r) r p) *
          ((bondiGam D Ω r a (chartMap (uB D r) r p))⁻¹ *
            partialV (bondiImage D r a) (bondiGam D Ω r a) (chartMap (uB D r) r p)) := by
          field_simp
    _ = bondiGam D Ω r a (chartMap (uB D r) r p) *
          ((chartMap (uB D r) r p).2 * bondiX D r φ a (chartMap (uB D r) r p) ^ 2) := by
          rw [hlog]
    _ = _ := by ring

/-- On the Bondi image in the regular region, `∂_r γ ≥ 0`. -/
lemma bondiGam_partialV_nonneg {q : ℝ × ℝ} (hq : q ∈ bondiImage D r a) :
    0 ≤ partialV (bondiImage D r a) (bondiGam D Ω r a) q := by
  rw [bondiGam_partialV_eq hΛ hd ha hDp hv hq]
  obtain ⟨p, hp, rfl⟩ := hq
  have hp2 : p.2 ≤ 2 * ρ₀ := (mem_deltaP_iff.1 hp).2.2.1.trans ha2
  have hg := mgGeom_noC3 hΛ hρ₀ hm hd ha hDp hv p hp hp2
  have hq2 : 0 ≤ (chartMap (uB D r) r p).2 :=
    (hd.2.2.2.2.2.2.1 _ (hDp hp)).1
  have hgam0 : 0 ≤ bondiGam D Ω r a (chartMap (uB D r) r p) := by linarith [hg.2.2.1.1]
  positivity

end Helpers

section SliceQuarticIbp

variable {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
  {Ω r φ : ℝ × ℝ → ℝ} {a : ℝ}
variable (hΛ : Λ < 0) {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
  (hd : IsDevelopment k Λ R φd D Ω r φ)
  (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) (ha2 : a ≤ 2 * ρ₀)
  {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a)
include hΛ hρ₀ hm hd hDp hv ha2 hu

/-- Fixed-slice integration by parts for the quartic term (Step 4, L400–403):
for `t ∈ Ico u₀ a`, with `s = u_B(t)` and `R = r(t, a)`:
`∫₀^R ψ ∂_rψ (∂_r²γ̄ - ∂_rγ̄/r) ≤ |Λ| γ(s,R) ψ(s,R)⁴ / (4R) + ∫₀^R |Λ| γ ψ⁴ / (4 r²)`. -/
lemma quartic_slice_ibp_bound {t : ℝ} (ht : t ∈ Ico u₀ a) :
    let U := bondiImage D r a
    let gb := bondiGamBar D r a
    let gam := bondiGam D Ω r a
    let ps := bondiPsi D r φ a
    let s := uB D r t
    let Rt := r (t, a)
    ∫ y in (0 : ℝ)..Rt, ps (s, y) * partialV U ps (s, y) *
        (partialV U (partialV U gb) (s, y) - partialV U gb (s, y) / y) ≤
      |Λ| * gam (s, Rt) * ps (s, Rt) ^ 4 / (4 * Rt) +
        ∫ y in (0 : ℝ)..Rt, |Λ| * gam (s, y) * ps (s, y) ^ 4 / (4 * y ^ 2) := by
  dsimp only
  have ha : 0 < a := hu.1.trans_lt hu.2
  have ht0 : t ∈ Ico 0 a := ⟨hu.1.trans ht.1, ht.2⟩
  set U := bondiImage D r a
  set gb := bondiGamBar D r a
  set gam := bondiGam D Ω r a
  set X := bondiX D r φ a
  set ps := bondiPsi D r φ a
  set s := uB D r t
  set Rt := r (t, a)
  have hRt_pos : 0 < Rt := by
    have hz : r (t, t) = 0 :=
      (hd.2.2.2.2.2.2.1 _ (hDp (diag_mem_deltaP ht0))).2.mpr rfl
    have hm_rad := radius_slice_strictMono hd hDp hv ht0 ⟨le_rfl, ht.2.le⟩ ⟨ht.2.le, le_rfl⟩ ht.2
    simpa [hz, Rt] using hm_rad
  have hsec : ∀ y ∈ Icc 0 Rt, (s, y) ∈ U := by
    intro y hy
    obtain ⟨v, -, hp, he⟩ := section_mem hΛ hd hDp hv hu ht hy
    exact ⟨(t, v), hp, he⟩
  have hgeo := fullBondi_geometric_regularity hΛ hd ha hDp hv
  have hgamc : ContinuousOn gam U := hgeo.2.1.continuousOn
  have hXc : ContinuousOn X U := fun q hq =>
    (bondiX_differentiableWithinAt hΛ hd ha hDp hv hq).continuousWithinAt
  have hXrc : ContinuousOn (partialV U X) U :=
    bondiX_partialV_continuousOn (φ := φ) hΛ hd ha hDp hv
  set F : ℝ → ℝ := fun y => |Λ| / 4 * gam (s, y) * y ^ 5 * X (s, y) ^ 4
  have hgam_sec : ContinuousOn (fun y => gam (s, y)) (Icc 0 Rt) :=
    hgamc.comp (continuousOn_const.prodMk continuousOn_id) hsec
  have hX_sec : ContinuousOn (fun y => X (s, y)) (Icc 0 Rt) :=
    hXc.comp (continuousOn_const.prodMk continuousOn_id) hsec
  have hXr_sec : ContinuousOn (fun y => partialV U X (s, y)) (Icc 0 Rt) :=
    hXrc.comp (continuousOn_const.prodMk continuousOn_id) hsec
  have hFc : ContinuousOn F (Icc 0 Rt) :=
    (((continuousOn_const.mul hgam_sec).mul (continuousOn_id.pow 5)).mul (hX_sec.pow 4))
  have hF0 : F 0 = 0 := by simp [F]
  have hFR : F Rt = |Λ| * gam (s, Rt) * ps (s, Rt) ^ 4 / (4 * Rt) := by
    have hsq := bondiPsi_sq (D := D) (r := r) (φ := φ) (a := a) (q := (s, Rt)) hRt_pos.le
    have h4 : ps (s, Rt) ^ 4 = (Rt ^ 3 * X (s, Rt) ^ 2) ^ 2 := by
      calc ps (s, Rt) ^ 4 = (ps (s, Rt) ^ 2) ^ 2 := by ring
        _ = (Rt ^ 3 * X (s, Rt) ^ 2) ^ 2 := by rw [hsq]
    simp only [F]; rw [h4]
    have hRt0 : Rt ≠ 0 := hRt_pos.ne'
    field_simp
  set f1 : ℝ → ℝ := fun y => |Λ| * gam (s, y) / (4 * y) * partialV U (fun q => ps q ^ 4) (s, y)
  set f2 : ℝ → ℝ := fun y => |Λ| * ps (s, y) ^ 4 * (partialV U gam (s, y) / (4 * y) - gam (s, y) / (4 * y ^ 2))
  set f3 : ℝ → ℝ := fun y => |Λ| * gam (s, y) * ps (s, y) ^ 4 / (4 * y ^ 2)
  set fL : ℝ → ℝ := fun y =>
    ps (s, y) * partialV U ps (s, y) * (partialV U (partialV U gb) (s, y) - partialV U gb (s, y) / y)
  set f1_ext : ℝ → ℝ := fun y =>
    |Λ| * gam (s, y) * y ^ 4 * X (s, y) ^ 3 * (3 / 2 * X (s, y) + y * partialV U X (s, y))
  set f2_ext : ℝ → ℝ := fun y =>
    |Λ| * y ^ 4 * X (s, y) ^ 4 * (y * (gam (s, y) * y * X (s, y) ^ 2) / 4 - gam (s, y) / 4)
  set f3_ext : ℝ → ℝ := fun y => |Λ| * gam (s, y) * y ^ 4 * X (s, y) ^ 4 / 4
  have hf1_eq : ∀ y ∈ Ioo 0 Rt, f1 y = f1_ext y := by
    intro y hy
    have hmem : (s, y) ∈ U := hsec y (Ioo_subset_Icc_self hy)
    have hUD : UniqueDiffWithinAt ℝ U (s, y) := by
      obtain ⟨p, hp, he⟩ := hmem; rw [← he]; exact bondiImage_uniqueDiffWithinAt hΛ hd ha hDp hv hp
    have hψd := bondiPsi_differentiableWithinAt (φ := φ) hΛ hd ha hDp hv hmem
    have hpow := partialV_comp_real (h := fun x : ℝ => x ^ 4) (h' := 4 * ps (s, y) ^ 3)
      hUD (hasDerivAt_pow 4 _) hψd
    have hψ' := bondiPsi_partialV_eq (φ := φ) hΛ hd ha hDp hv hmem
    have h32 : y ^ (3 / 2 : ℝ) = y * y ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_one_add' hy.1.le (by norm_num)]; norm_num
    have h12 : (y ^ (1 / 2 : ℝ)) ^ 2 = y := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hy.1.le]; norm_num
    have hsq := bondiPsi_sq (D := D) (r := r) (φ := φ) (a := a) (q := (s, y)) hy.1.le
    dsimp only [f1, f1_ext]; rw [hpow]
    have hps_pow3 : ps (s, y) ^ 3 = y ^ 4 * y ^ (1 / 2 : ℝ) * X (s, y) ^ 3 := by
      have hps_eq : ps (s, y) = y ^ (3 / 2 : ℝ) * X (s, y) := rfl
      calc ps (s, y) ^ 3 = ps (s, y) ^ 2 * ps (s, y) := by ring
        _ = (y ^ 3 * X (s, y) ^ 2) * (y * y ^ (1 / 2 : ℝ) * X (s, y)) := by rw [hsq, hps_eq, h32]
        _ = y ^ 4 * y ^ (1 / 2 : ℝ) * X (s, y) ^ 3 := by ring
    rw [hps_pow3, hψ']; dsimp only; rw [h32]
    have hy0 : y ≠ 0 := hy.1.ne'
    calc |Λ| * gam (s, y) / (4 * y) *
          (4 * (y ^ 4 * y ^ (1 / 2 : ℝ) * X (s, y) ^ 3) *
            (3 / 2 * y ^ (1 / 2 : ℝ) * X (s, y) + y * y ^ (1 / 2 : ℝ) * partialV U X (s, y)))
        = |Λ| * gam (s, y) * y ^ 3 * ((y ^ (1 / 2 : ℝ)) ^ 2) * X (s, y) ^ 3 *
            (3 / 2 * X (s, y) + y * partialV U X (s, y)) := by field_simp
      _ = |Λ| * gam (s, y) * y ^ 4 * X (s, y) ^ 3 *
            (3 / 2 * X (s, y) + y * partialV U X (s, y)) := by rw [h12]; ring
  have hfL_eq : ∀ y ∈ Ioo 0 Rt, fL y = f1 y := fun y hy =>
    quartic_identity hΛ hρ₀ hm hd ha hDp hv ha2 (hsec y (Ioo_subset_Icc_self hy)) hy.1
  have hf2_eq : ∀ y ∈ Ioo 0 Rt, f2 y = f2_ext y := by
    intro y hy
    have hmem : (s, y) ∈ U := hsec y (Ioo_subset_Icc_self hy)
    have hB := bondiGam_partialV_eq hΛ hd ha hDp hv hmem
    have hsq := bondiPsi_sq (D := D) (r := r) (φ := φ) (a := a) (q := (s, y)) hy.1.le
    have h4 : ps (s, y) ^ 4 = y ^ 6 * X (s, y) ^ 4 := by
      calc ps (s, y) ^ 4 = (ps (s, y) ^ 2) ^ 2 := by ring
        _ = (y ^ 3 * X (s, y) ^ 2) ^ 2 := by rw [hsq]
        _ = y ^ 6 * X (s, y) ^ 4 := by ring
    dsimp only [f2, f2_ext]; rw [hB, h4]
    have hy0 : y ≠ 0 := hy.1.ne'; field_simp; ring
  have hf3_eq : ∀ y ∈ Ioo 0 Rt, f3 y = f3_ext y := by
    intro y hy
    have hsq := bondiPsi_sq (D := D) (r := r) (φ := φ) (a := a) (q := (s, y)) hy.1.le
    have h4 : ps (s, y) ^ 4 = y ^ 6 * X (s, y) ^ 4 := by
      calc ps (s, y) ^ 4 = (ps (s, y) ^ 2) ^ 2 := by ring
        _ = (y ^ 3 * X (s, y) ^ 2) ^ 2 := by rw [hsq]
        _ = y ^ 6 * X (s, y) ^ 4 := by ring
    dsimp only [f3, f3_ext]; rw [h4]
    have hy0 : y ≠ 0 := hy.1.ne'; field_simp
  have hf1_c : ContinuousOn f1_ext (Icc 0 Rt) :=
    ((((continuousOn_const.mul hgam_sec).mul (continuousOn_id.pow 4)).mul (hX_sec.pow 3)).mul
      ((continuousOn_const.mul hX_sec).add (continuousOn_id.mul hXr_sec)))
  have hf2_c : ContinuousOn f2_ext (Icc 0 Rt) :=
    (((continuousOn_const.mul (continuousOn_id.pow 4)).mul (hX_sec.pow 4)).mul
      (((continuousOn_id.mul ((hgam_sec.mul continuousOn_id).mul (hX_sec.pow 2))).div_const 4).sub
        (hgam_sec.div_const 4)))
  have hf3_c : ContinuousOn f3_ext (Icc 0 Rt) :=
    ((((continuousOn_const.mul hgam_sec).mul (continuousOn_id.pow 4)).mul (hX_sec.pow 4)).div_const 4)
  have int_of_ae_Ioo : ∀ {g g_ext : ℝ → ℝ}, ContinuousOn g_ext (Icc 0 Rt) →
      (∀ y ∈ Ioo 0 Rt, g y = g_ext y) → IntervalIntegrable g volume 0 Rt := by
    intro g g_ext hgc heq
    have hi : IntervalIntegrable g_ext volume 0 Rt := hgc.intervalIntegrable_of_Icc hRt_pos.le
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hRt_pos.le] at hi ⊢
    refine hi.congr_fun_ae ?_
    have hsub : Ioo 0 Rt ∈ ae (volume.restrict (Ioc 0 Rt)) := by
      rw [mem_ae_iff, Measure.restrict_apply' measurableSet_Ioc]
      have : (Ioo 0 Rt)ᶜ ∩ Ioc 0 Rt ⊆ {Rt} := fun y hy =>
        le_antisymm hy.2.2 (not_lt.1 (fun hlt => hy.1 ⟨hy.2.1, hlt⟩))
      exact measure_mono_null this (Set.Subsingleton.measure_zero subsingleton_singleton _)
    filter_upwards [hsub] with y hy; exact (heq y hy).symm
  have hi1 := int_of_ae_Ioo hf1_c hf1_eq
  have hi2 := int_of_ae_Ioo hf2_c hf2_eq
  have hi3 := int_of_ae_Ioo hf3_c hf3_eq
  have hF_deriv : ∀ y ∈ Ioo 0 Rt, HasDerivAt F (f1 y + f2 y) y := by
    intro y hy
    have hnhds : Icc 0 Rt ∈ 𝓝 y := Icc_mem_nhds hy.1 hy.2
    have hmem : (s, y) ∈ U := hsec y (Ioo_subset_Icc_self hy)
    have hgam_d : HasDerivAt (fun y' => gam (s, y')) (partialV U gam (s, y)) y :=
      (MassGap194.line_deriv (hgeo.2.1 _ hmem) (fun _ hy' => hsec _ hy')).hasDerivAt hnhds
    have hps_d_within : HasDerivWithinAt (fun y' => ps (s, y')) (partialV U ps (s, y)) (Icc 0 Rt) y :=
      MassGap194.line_deriv (bondiPsi_differentiableWithinAt hΛ hd ha hDp hv hmem)
        (fun _ hy' => hsec _ hy')
    have hps4_d : HasDerivAt (fun y' => ps (s, y') ^ 4)
        (partialV U (fun q => ps q ^ 4) (s, y)) y := by
      have hUD : UniqueDiffWithinAt ℝ U (s, y) := by
        obtain ⟨p, hp, he⟩ := hmem; rw [← he]; exact bondiImage_uniqueDiffWithinAt hΛ hd ha hDp hv hp
      have hψd := bondiPsi_differentiableWithinAt (φ := φ) hΛ hd ha hDp hv hmem
      have hpow := partialV_comp_real (h := fun x : ℝ => x ^ 4) (h' := 4 * ps (s, y) ^ 3)
        hUD (hasDerivAt_pow 4 _) hψd
      rw [hpow]; exact (hasDerivAt_pow 4 (ps (s, y))).comp y (hps_d_within.hasDerivAt hnhds)
    have hinv_d : HasDerivAt (fun y' : ℝ => y'⁻¹) (-y ^ (-2 : ℤ)) y := hasDerivAt_inv hy.1.ne'
    have hprod_d := ((hgam_d.mul (hps4_d.mul hinv_d)).const_mul (|Λ| / 4))
    have hF_eq : F =ᶠ[𝓝 y] (fun y' => |Λ| / 4 * (gam (s, y') * (ps (s, y') ^ 4 * y'⁻¹))) := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with y' hy'
      have hsq := bondiPsi_sq (D := D) (r := r) (φ := φ) (a := a) (q := (s, y')) hy'.1.le
      have h4 : ps (s, y') ^ 4 = y' ^ 6 * X (s, y') ^ 4 := by
        calc ps (s, y') ^ 4 = (ps (s, y') ^ 2) ^ 2 := by ring
          _ = (y' ^ 3 * X (s, y') ^ 2) ^ 2 := by rw [hsq]
          _ = y' ^ 6 * X (s, y') ^ 4 := by ring
      dsimp only [F]; rw [h4]
      have hy'0 : y' ≠ 0 := hy'.1.ne'; field_simp
    refine (hprod_d.congr_of_eventuallyEq hF_eq).congr_deriv ?_
    have hy0 : y ≠ 0 := hy.1.ne'
    have hneg2 : y ^ (-2 : ℤ) = (y ^ 2)⁻¹ := by simp
    rw [hneg2]; dsimp only [f1, f2, Pi.mul_apply]; field_simp; ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hRt_pos.le hFc
    hF_deriv (hi1.add hi2)
  rw [hF0, sub_zero, hFR, intervalIntegral.integral_add hi1 hi2] at hFTC
  have hL_eq : ∫ y in (0 : ℝ)..Rt, fL y = ∫ y in (0 : ℝ)..Rt, f1 y := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with y hy
    rw [uIoc_of_le hRt_pos.le] at hy
    rcases eq_or_lt_of_le hy.2 with rfl | hyRt
    · exact quartic_identity hΛ hρ₀ hm hd ha hDp hv ha2 (hsec Rt ⟨hRt_pos.le, le_rfl⟩) hRt_pos
    · exact hfL_eq y ⟨hy.1, hyRt⟩
  have h23_le : ∫ y in (0 : ℝ)..Rt, (-f2 y) ≤ ∫ y in (0 : ℝ)..Rt, f3 y := by
    refine intervalIntegral.integral_mono_on hRt_pos.le hi2.neg hi3 (fun y hy => ?_)
    rcases hy.1.eq_or_lt with rfl | hy0
    · simp [f2, f3]
    · have hdg := bondiGam_partialV_nonneg hΛ hρ₀ hm hd ha hDp hv ha2 (hsec y hy)
      have hcoeff : 0 ≤ |Λ| * ps (s, y) ^ 4 / (4 * y) := by positivity
      have hstep : -f2 y = f3 y - |Λ| * ps (s, y) ^ 4 / (4 * y) * partialV U gam (s, y) := by
        dsimp only [f2, f3]; ring
      rw [hstep]; linarith [mul_nonneg hcoeff hdg]
  rw [intervalIntegral.integral_neg] at h23_le
  linarith

end SliceQuarticIbp

section PointwiseAndStep7

variable {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
  {Ω r φ : ℝ × ℝ → ℝ} {a : ℝ}
variable (hΛ : Λ < 0) {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
  (hd : IsDevelopment k Λ R φd D Ω r φ) (hf : ContDiffOn ℝ 3 φd (Icc 0 R))
  (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) (ha2 : a ≤ 2 * ρ₀)
  {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a)
include hΛ hρ₀ hm hd hDp hv ha2 hu

omit hρ₀ hm ha2 in
/-- Pointwise slice bound ( L416): since `ψ(u, 0) = 0`, for every `u ∈ [u₀, a)`
and `y ∈ [0, r(u, a)]`, `|y X(u_B(u), y)| ≤ √(S(u))`, and for `y > 0`,
`|y X(u_B(u), y)| = |ψ(u_B(u), y)| / √y`. -/
lemma pointwise_rX_le_sqrt_S {u y : ℝ} (huI : u ∈ Ico u₀ a) (hy : y ∈ Icc 0 (r (u, a))) :
    let U := bondiImage D r a
    let ps := bondiPsi D r φ a
    let X := bondiX D r φ a
    let Su := ∫ z in (0 : ℝ)..r (u, a), partialV U ps (uB D r u, z) ^ 2
    (0 < y → |y * X (uB D r u, y)| = |ps (uB D r u, y)| / Real.sqrt y) ∧
    |y * X (uB D r u, y)| ≤ Real.sqrt Su := by
  dsimp only
  have ha : 0 < a := hu.1.trans_lt hu.2
  set U := bondiImage D r a
  set ps := bondiPsi D r φ a
  set X := bondiX D r φ a
  set s := uB D r u
  set Ru := r (u, a)
  set Su := ∫ z in (0 : ℝ)..Ru, partialV U ps (s, z) ^ 2
  have hRu0 : 0 ≤ Ru := hy.1.trans hy.2
  have hsec : ∀ z ∈ Icc 0 Ru, (s, z) ∈ U := by
    intro z hz
    obtain ⟨v, -, hp, he⟩ := section_mem hΛ hd hDp hv hu huI hz
    exact ⟨(u, v), hp, he⟩
  have hps_eq : ∀ {y' : ℝ}, 0 < y' → |y' * X (s, y')| = |ps (s, y')| / Real.sqrt y' := by
    intro y' hy'
    have hy'32 : y' ^ (3 / 2 : ℝ) = y' * Real.sqrt y' := by
      have h1 : y' ^ (3 / 2 : ℝ) = y' * y' ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_one_add' hy'.le (by norm_num)]; norm_num
      rw [h1, ← Real.sqrt_eq_rpow]
    have hps_val : ps (s, y') = y' * Real.sqrt y' * X (s, y') := by
      change y' ^ (3 / 2 : ℝ) * X (s, y') = _; rw [hy'32]
    have hsq_pos : 0 < Real.sqrt y' := Real.sqrt_pos.mpr hy'
    have h1 : |y' * Real.sqrt y' * X (s, y')| = y' * Real.sqrt y' * |X (s, y')| := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg hy'.le hsq_pos.le)]
    rw [hps_val, h1, abs_mul, abs_of_pos hy']
    have hsne : Real.sqrt y' ≠ 0 := hsq_pos.ne'
    field_simp
  refine ⟨fun hy0 => hps_eq hy0, ?_⟩
  rcases hy.1.eq_or_lt with rfl | hy0
  · simp [Real.sqrt_nonneg]
  have hψc : ContinuousOn (fun z => ps (s, z)) (Icc 0 y) := fun z hz =>
    ((bondiPsi_differentiableWithinAt hΛ hd ha hDp hv
      (hsec z ⟨hz.1, hz.2.trans hy.2⟩)).continuousWithinAt).comp
      (continuous_const.prodMk continuous_id).continuousWithinAt
      (fun z' hz' => hsec z' ⟨hz'.1, hz'.2.trans hy.2⟩)
  have hψ'c : ContinuousOn (fun z => partialV U ps (s, z)) (Icc 0 Ru) :=
    (bondiPsi_partialV_continuousOn (φ := φ) hΛ hd ha hDp hv).comp
      (continuousOn_const.prodMk continuousOn_id) hsec
  have hψ'c_y : ContinuousOn (fun z => partialV U ps (s, z)) (Icc 0 y) :=
    hψ'c.mono (Icc_subset_Icc_right hy.2)
  have hFTC : ps (s, y) = ∫ z in (0 : ℝ)..y, partialV U ps (s, z) := by
    have h0 : ps (s, 0) = 0 := by simp [ps, bondiPsi]
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy.1 hψc
      (fun z hz =>
        (MassGap194.line_deriv
          (bondiPsi_differentiableWithinAt hΛ hd ha hDp hv
            (hsec z ⟨hz.1.le, hz.2.le.trans hy.2⟩))
          (fun z' hz' => hsec z' ⟨hz'.1, hz'.2.trans hy.2⟩)).hasDerivAt
          (Icc_mem_nhds hz.1 hz.2))
      (hψ'c_y.intervalIntegrable_of_Icc hy.1)
    linarith
  have hiψ' : IntervalIntegrable (fun z => partialV U ps (s, z)) volume 0 y :=
    hψ'c_y.intervalIntegrable_of_Icc hy.1
  have hiψ'2 : IntervalIntegrable (fun z => partialV U ps (s, z) ^ 2) volume 0 y :=
    (hψ'c_y.pow 2).intervalIntegrable_of_Icc hy.1
  have hne : ∀ l : ℝ, 0 ≤ y * (l * l) + (-2 * ∫ z in (0 : ℝ)..y, partialV U ps (s, z)) * l +
      ∫ z in (0 : ℝ)..y, partialV U ps (s, z) ^ 2 := by
    intro l
    have hnn : 0 ≤ ∫ z in (0 : ℝ)..y, (l ^ 2 - 2 * l * partialV U ps (s, z) +
        partialV U ps (s, z) ^ 2) :=
      intervalIntegral.integral_nonneg hy.1 (fun z _ => by
        have hsq : 0 ≤ (l - partialV U ps (s, z)) ^ 2 := sq_nonneg _
        linarith)
    have he : (∫ z in (0 : ℝ)..y, (l ^ 2 - 2 * l * partialV U ps (s, z) +
        partialV U ps (s, z) ^ 2)) =
        l ^ 2 * y - 2 * l * (∫ z in (0 : ℝ)..y, partialV U ps (s, z)) +
          ∫ z in (0 : ℝ)..y, partialV U ps (s, z) ^ 2 := by
      rw [intervalIntegral.integral_add
        ((intervalIntegrable_const (c := l ^ 2)).sub (hiψ'.const_mul (2 * l))) hiψ'2,
        intervalIntegral.integral_sub (intervalIntegrable_const (c := l ^ 2))
        (hiψ'.const_mul (2 * l)), intervalIntegral.integral_const,
        intervalIntegral.integral_const_mul]
      simp [sub_zero, smul_eq_mul]; ring
    rw [he] at hnn; linarith
  have hdisc := discrim_le_zero hne
  unfold discrim at hdisc
  have hCS : ps (s, y) ^ 2 ≤ y * ∫ z in (0 : ℝ)..y, partialV U ps (s, z) ^ 2 := by
    rw [hFTC]; linarith
  have hmono_int : ∫ z in (0 : ℝ)..y, partialV U ps (s, z) ^ 2 ≤ Su := by
    have hiRu : IntervalIntegrable (fun z => partialV U ps (s, z) ^ 2) volume 0 Ru :=
      (hψ'c.pow 2).intervalIntegrable_of_Icc hRu0
    have h0Ru : (∫ z in (0 : ℝ)..y, partialV U ps (s, z) ^ 2) +
        ∫ z in y..Ru, partialV U ps (s, z) ^ 2 = Su :=
      intervalIntegral.integral_add_adjacent_intervals
        (hiRu.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hRu0]; exact hy)))
        (hiRu.mono_set (uIcc_subset_uIcc_right (by rw [uIcc_of_le hRu0]; exact hy)))
    have htail : 0 ≤ ∫ z in y..Ru, partialV U ps (s, z) ^ 2 :=
      intervalIntegral.integral_nonneg hy.2 (fun z _ => sq_nonneg _)
    linarith
  have hsq_le : (y * X (s, y)) ^ 2 ≤ Su := by
    have hps_sq : ps (s, y) ^ 2 = y ^ 3 * X (s, y) ^ 2 :=
      bondiPsi_sq (D := D) (r := r) (φ := φ) (a := a) (q := (s, y)) hy.1
    have h1 : y ^ 3 * X (s, y) ^ 2 ≤ y * Su :=
      hps_sq ▸ hCS.trans (mul_le_mul_of_nonneg_left hmono_int hy.1)
    have hy0' : y ≠ 0 := hy0.ne'
    have h2 : (y * X (s, y)) ^ 2 = (y ^ 3 * X (s, y) ^ 2) / y := by field_simp
    rw [h2, div_le_iff₀ hy0]; linarith
  calc |y * X (s, y)| = Real.sqrt ((y * X (s, y)) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt Su := Real.sqrt_le_sqrt hsq_le

/-- Helper for integrating a slice-wise bound over `s ∈ [u_B(u₀), u_B(u)]` and `y ∈ [0, R₁(s)]`. -/
lemma slice_double_integral_mono {u : ℝ} (hu0u : u₀ ≤ u) (hua : u < a)
    {rs : ℝ} (hrs_mem : rs ∈ Ioc 0 (r (u₀, a)))
    (huv : u ≤ generatorV hd hDp hv hu rs ⟨hrs_mem.1.le, hrs_mem.2⟩)
    {F G Fext Gext : ℝ × ℝ → ℝ}
    (hFc : ContinuousOn Fext (bondiImage D r a)) (hFeq : ∀ q ∈ bondiImage D r a, 0 < q.2 → F q = Fext q)
    (hGc : ContinuousOn Gext (bondiImage D r a)) (hGeq : ∀ q ∈ bondiImage D r a, 0 < q.2 → G q = Gext q)
    (hle : ∀ t ∈ Icc u₀ u, ∀ y ∈ Icc 0 (generatorRadius hd hDp hv hu (uB D r t) rs),
      F (uB D r t, y) ≤ G (uB D r t, y)) :
    (∫ s in (uB D r u₀)..(uB D r u),
        ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s rs, F (s, y)) ≤
      ∫ s in (uB D r u₀)..(uB D r u),
        ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s rs, G (s, y) := by
  have ha : 0 < a := hu.1.trans_lt hu.2
  have hs01 : uB D r u₀ ≤ uB D r u :=
    (uB_strictMono hd hDp hΛ ha.le).monotoneOn ⟨hu.1, hu.2.le⟩ ⟨hu.1.trans hu0u, hua.le⟩ hu0u
  have hFi := slice_integral_intervalIntegrable hΛ hρ₀ hm hd hDp hv ha2 hu hrs_mem hu0u hua huv hFc hFeq
  have hGi := slice_integral_intervalIntegrable hΛ hρ₀ hm hd hDp hv ha2 hu hrs_mem hu0u hua huv hGc hGeq
  have hR := generatorRadius_slice_facts hΛ hρ₀ hm hd hDp hv ha2 hu hrs_mem hu0u hua huv
  refine intervalIntegral.integral_mono_on hs01 hFi hGi (fun s hs => ?_)
  obtain ⟨t, ht, rfl⟩ := uB_exists_time hd hΛ hDp hv hu hu0u hua hs
  have h1 := fixed_slice_intervalIntegrable hΛ hρ₀ hm hd hDp hv ha2 hu hrs_mem hu0u hua huv hFc hFeq ht
  have h2 := fixed_slice_intervalIntegrable hΛ hρ₀ hm hd hDp hv ha2 hu hrs_mem hu0u hua huv hGc hGeq ht
  exact intervalIntegral.integral_mono_on (hR.1 t ht).2.1 h1 h2 (hle t ht)

include hf in
/-- Energy closing inequality at any `u ∈ [u₀, u₁]` under the bootstrap `|rX| ≤ A` on
`𝒟(u₁, r_*)` (Steps 5–7, L413–415). -/
lemma step7_energy_closing
    {δ : ℝ} (hδ : δ = 1 - Elem.dataMass Λ R φd ρ₀)
    (hS1 : r (u₀, a) ≤ δ ^ 3 / (2000 * (1 + |Λ|)))
    {A : ℝ} (hA : 0 < A)
    (hinit : sSup ((fun y => bondiX D r φ a (uB D r u₀, y) ^ 2) '' Icc 0 (r (u₀, a))) +
        ∫ y in (0 : ℝ)..r (u₀, a), partialV (bondiImage D r a) (bondiPsi D r φ a) (uB D r u₀, y) ^ 2 ≤
      A ^ 2 / 1000)
    {u₁ : ℝ} (h1a : u₁ < a)
    (hboot : ∀ q ∈ truncatedDomain D r u₀ u₁ a, |q.2 * bondiX D r φ a q| ≤ A)
    {u : ℝ} (huu : u ∈ Icc u₀ u₁) :
    let U := bondiImage D r a
    let ps := bondiPsi D r φ a
    let Su := ∫ y in (0 : ℝ)..r (u, a), partialV U ps (uB D r u, y) ^ 2
    let Bulku :=
      ∫ s in (uB D r u₀)..(uB D r u),
        ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s (r (u₀, a)),
          (partialV U ps (s, y) ^ 2 / y + ps (s, y) ^ 2 / y ^ 3)
    Su ≤ (11 / 10000 : ℝ) * A ^ 2 ∧
    Bulku ≤ (18 / 1000 : ℝ) * A ^ 2 ∧
    Real.sqrt Su ≤ (34 / 1000 : ℝ) * A ∧
    Su + Bulku ≤ A ^ 2 / 5 := by
  dsimp only
  have ha : 0 < a := hu.1.trans_lt hu.2
  have hu0u : u₀ ≤ u := huu.1
  have hua : u < a := huu.2.trans_lt h1a
  have hreg := Mg155.mgReg_regularRegion hΛ hd hρ₀ hm
  have hδ0 : 0 < δ := hδ ▸ hreg.1
  have hδ1 : δ ≤ 1 := hδ ▸ hreg.2.1
  have hrs0 : 0 ≤ r (u₀, a) :=
    (hd.2.2.2.2.2.2.1 _ (slice_mem hDp hu ⟨hu.2.le, le_rfl⟩)).1
  have hnum_s1 := shrink1_numerics hδ0 hδ1 hrs0 hS1
  have hboot_u : ∀ q ∈ truncatedDomain D r u₀ u a, |q.2 * bondiX D r φ a q| ≤ A := by
    intro q ⟨p, hp, hq⟩
    exact hboot q ⟨p, ⟨hp.1, hp.2.1.trans huu.2, hp.2.2.1, hp.2.2.2⟩, hq⟩
  set U := bondiImage D r a
  set gb := bondiGamBar D r a
  set gam := bondiGam D Ω r a
  set X := bondiX D r φ a
  set ps := bondiPsi D r φ a
  set rs := r (u₀, a)
  set R₁ := fun s => generatorRadius hd hDp hv hu s rs
  set s0 := uB D r u₀
  set su := uB D r u
  have hrs_pos : 0 < rs := by
    have hz : r (u₀, u₀) = 0 :=
      (hd.2.2.2.2.2.2.1 _ (slice_mem hDp hu ⟨le_rfl, hu.2.le⟩)).2.mpr rfl
    have := radius_slice_strictMono hd hDp hv hu ⟨le_rfl, hu.2.le⟩ ⟨hu.2.le, le_rfl⟩ hu.2
    simpa [hz, rs] using this
  have hrs_mem : rs ∈ Ioc 0 (r (u₀, a)) := ⟨hrs_pos, le_rfl⟩
  have hV_outer : generatorV hd hDp hv hu rs (outerInitialRadius_mem hd hDp hu) = a :=
    generatorV_outer hd hDp hv hu
  have huv_le : u ≤ generatorV hd hDp hv hu rs ⟨hrs_mem.1.le, hrs_mem.2⟩ := by
    change u ≤ generatorV hd hDp hv hu rs (outerInitialRadius_mem hd hDp hu)
    rw [hV_outer]; exact hua.le
  have hR₁_u : R₁ su = r (u, a) := generatorRadius_outer' hΛ hd hDp hv hu hu0u hua ⟨hu0u, le_rfl⟩
  have hR₁_0 : R₁ s0 = r (u₀, a) := generatorRadius_outer' hΛ hd hDp hv hu hu0u hua ⟨le_rfl, hu0u⟩
  have htr := mgH1Transport_dev hΛ hd hf hDp hv hu hrs_mem hu0u hua huv_le
  have hhi := (mgH1HardyIbp_dev hΛ hd hρ₀ hm hDp hv ha2).2 u₀ hu rs hrs_mem u hu0u hua huv_le
  dsimp only at htr hhi
  -- Continuous extensions for all densities
  have hgeo := fullBondi_geometric_regularity hΛ hd ha hDp hv
  have hgc : ContinuousOn gb U := hgeo.1.continuousOn
  have hgamc : ContinuousOn gam U := hgeo.2.1.continuousOn
  have hgrc : ContinuousOn (partialV U gb) U := hgeo.2.2
  have hXc : ContinuousOn X U := fun q hq =>
    (bondiX_differentiableWithinAt hΛ hd ha hDp hv hq).continuousWithinAt
  have hXrc : ContinuousOn (partialV U X) U := bondiX_partialV_continuousOn (φ := φ) hΛ hd ha hDp hv
  have hpsrc : ContinuousOn (partialV U ps) U := bondiPsi_partialV_continuousOn (φ := φ) hΛ hd ha hDp hv
  -- Define densities and continuous extensions
  set P : ℝ × ℝ → ℝ := fun q => gb q * partialV U ps q ^ 2 / q.2
  set Q : ℝ × ℝ → ℝ := fun q => gb q * ps q ^ 2 / q.2 ^ 3
  set Gm : ℝ × ℝ → ℝ := fun q => partialV U gb q * ps q ^ 2 / q.2 ^ 2
  set Rhs : ℝ × ℝ → ℝ := fun q =>
    3 / 2 * partialV U gb q * partialV U ps q ^ 2 +
      ps q * partialV U ps q * (partialV U (partialV U gb) q - partialV U gb q / q.2)
  set BP : ℝ × ℝ → ℝ := fun q => partialV U ps q ^ 2 / q.2
  set BQ : ℝ × ℝ → ℝ := fun q => ps q ^ 2 / q.2 ^ 3
  set Egeom1 : ℝ × ℝ → ℝ := fun q => 3 / 2 * partialV U gb q * partialV U ps q ^ 2
  set Equart : ℝ × ℝ → ℝ := fun q =>
    ps q * partialV U ps q * (partialV U (partialV U gb) q - partialV U gb q / q.2)
  set Eqbulk : ℝ × ℝ → ℝ := fun q => |Λ| * gam q * ps q ^ 4 / (4 * q.2 ^ 2)
  set Pext : ℝ × ℝ → ℝ := fun q => gb q * (3 / 2 * X q + q.2 * partialV U X q) ^ 2
  set Qext : ℝ × ℝ → ℝ := fun q => gb q * X q ^ 2
  set Gmext : ℝ × ℝ → ℝ := fun q => partialV U gb q * q.2 * X q ^ 2
  set BPext : ℝ × ℝ → ℝ := fun q => (3 / 2 * X q + q.2 * partialV U X q) ^ 2
  set BQext : ℝ × ℝ → ℝ := fun q => X q ^ 2
  set EquartExt : ℝ × ℝ → ℝ := fun q =>
    |Λ| * gam q * q.2 ^ 4 * X q ^ 3 * (3 / 2 * X q + q.2 * partialV U X q)
  set EqbulkExt : ℝ × ℝ → ℝ := fun q => |Λ| * gam q * q.2 ^ 4 * X q ^ 4 / 4
  have hPc : ContinuousOn Pext U := hgc.mul (((continuousOn_const.mul hXc).add (continuousOn_snd.mul hXrc)).pow 2)
  have hQc : ContinuousOn Qext U := hgc.mul (hXc.pow 2)
  have hGmc : ContinuousOn Gmext U := (hgrc.mul continuousOn_snd).mul (hXc.pow 2)
  have hBPc : ContinuousOn BPext U := ((continuousOn_const.mul hXc).add (continuousOn_snd.mul hXrc)).pow 2
  have hBQc : ContinuousOn BQext U := hXc.pow 2
  have hEgeom1c : ContinuousOn Egeom1 U := (continuousOn_const.mul hgrc).mul (hpsrc.pow 2)
  have hEquartc : ContinuousOn EquartExt U :=
    ((((continuousOn_const.mul hgamc).mul (continuousOn_snd.pow 4)).mul (hXc.pow 3)).mul
      ((continuousOn_const.mul hXc).add (continuousOn_snd.mul hXrc)))
  have hEqbulkc : ContinuousOn EqbulkExt U :=
    (((continuousOn_const.mul hgamc).mul (continuousOn_snd.pow 4)).mul (hXc.pow 4)).div_const 4
  have hPeq : ∀ q ∈ U, 0 < q.2 → P q = Pext q := fun q hq hq0 => by
    dsimp only [P, Pext]; rw [mul_div_assoc, psi_deriv_sq_div hΛ hd hDp hv hq hq0]
  have hQeq : ∀ q ∈ U, 0 < q.2 → Q q = Qext q := fun q _ hq0 => by
    dsimp only [Q, Qext]; rw [bondiPsi_sq (D := D) (r := r) (φ := φ) (a := a) hq0.le]
    have hq0' := hq0.ne'; field_simp; rfl
  have hGmeq : ∀ q ∈ U, 0 < q.2 → Gm q = Gmext q := fun q _ hq0 => by
    dsimp only [Gm, Gmext]; rw [bondiPsi_sq (D := D) (r := r) (φ := φ) (a := a) hq0.le]
    have hq0' := hq0.ne'; field_simp; rfl
  have hBPeq : ∀ q ∈ U, 0 < q.2 → BP q = BPext q := fun q hq hq0 =>
    psi_deriv_sq_div hΛ hd hDp hv hq hq0
  have hBQeq : ∀ q ∈ U, 0 < q.2 → BQ q = BQext q := fun q _ hq0 => by
    dsimp only [BQ, BQext]; rw [bondiPsi_sq (D := D) (r := r) (φ := φ) (a := a) hq0.le]
    have hq0' := hq0.ne'; field_simp; rfl
  have hEquart_eq : ∀ q ∈ U, 0 < q.2 → Equart q = EquartExt q := by
    intro q hmemU hq0
    have hmemOff : q ∈ BondiS210.bondiImage D r (deltaP a \ centerLine) := by
      rw [bondiImage_sdiff_eq hd hDp]; exact ⟨hmemU, hq0⟩
    have hbr := bondi_sdiff_fields hΛ hd ha hDp hv hmemOff
    have hw2 := (w2IdentityForPsi hΛ hd hf hDp (deltaP_past (R := R)) hv
      (Mixed204.deltaT_uniqueDiffOn ha) q hmemOff).2
    have hpot : partialV U (partialV U gb) q - partialV U gb q / q.2 =
        |Λ| * gam q * ps q ^ 2 / q.2 := by
      have h1 := hbr.2.2.2.2.2.1; have h2 := hbr.2.2.2.2.1
      have h3 := hbr.2.2.1; have h4 := hbr.2.2.2.1
      dsimp only [U, gb, gam, ps] at *
      rw [← h1, ← h2, ← h3, ← h4]; linear_combination -hw2
    dsimp only [Equart, EquartExt]; rw [hpot]
    have hsq : ps q ^ 2 = q.2 ^ 3 * X q ^ 2 :=
      bondiPsi_sq (D := D) (r := r) (φ := φ) (a := a) hq0.le
    have hpeq := bondiPsi_partialV_eq (φ := φ) hΛ hd ha hDp hv hmemU
    have h32 : q.2 ^ (3 / 2 : ℝ) = q.2 * q.2 ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_one_add' hq0.le (by norm_num)]; norm_num
    have h12 : (q.2 ^ (1 / 2 : ℝ)) ^ 2 = q.2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]; norm_num
    have hps_eq : ps q = q.2 * q.2 ^ (1 / 2 : ℝ) * X q := by
      dsimp only [ps, bondiPsi]; rw [h32]
    rw [hpeq, hsq, h32, hps_eq]
    have hq0' := hq0.ne'
    calc q.2 * q.2 ^ (1 / 2 : ℝ) * X q *
          (3 / 2 * q.2 ^ (1 / 2 : ℝ) * X q + q.2 * q.2 ^ (1 / 2 : ℝ) * partialV U X q) *
          (|Λ| * gam q * (q.2 ^ 3 * X q ^ 2) / q.2)
        = |Λ| * gam q * q.2 ^ 3 * ((q.2 ^ (1 / 2 : ℝ)) ^ 2) * X q ^ 3 *
            (3 / 2 * X q + q.2 * partialV U X q) := by field_simp
      _ = _ := by rw [h12]; ring
  have hEqbulk_eq : ∀ q ∈ U, 0 < q.2 → Eqbulk q = EqbulkExt q := fun q _ hq0 => by
    dsimp only [Eqbulk, EqbulkExt]
    have hsq : ps q ^ 2 = q.2 ^ 3 * X q ^ 2 :=
      bondiPsi_sq (D := D) (r := r) (φ := φ) (a := a) hq0.le
    have h4 : ps q ^ 4 = q.2 ^ 6 * X q ^ 4 := by
      calc ps q ^ 4 = (ps q ^ 2) ^ 2 := by ring
        _ = (q.2 ^ 3 * X q ^ 2) ^ 2 := by rw [hsq]
        _ = q.2 ^ 6 * X q ^ 4 := by ring
    rw [h4]; have hq0' := hq0.ne'; field_simp
  -- Integrability and splitting
  have hPi := slice_integral_intervalIntegrable hΛ hρ₀ hm hd hDp hv ha2 hu hrs_mem hu0u hua huv_le hPc hPeq
  have hQi := slice_integral_intervalIntegrable hΛ hρ₀ hm hd hDp hv ha2 hu hrs_mem hu0u hua huv_le hQc hQeq
  have hGmi := slice_integral_intervalIntegrable hΛ hρ₀ hm hd hDp hv ha2 hu hrs_mem hu0u hua huv_le hGmc hGmeq
  have hBPi := slice_integral_intervalIntegrable hΛ hρ₀ hm hd hDp hv ha2 hu hrs_mem hu0u hua huv_le hBPc hBPeq
  have hBQi := slice_integral_intervalIntegrable hΛ hρ₀ hm hd hDp hv ha2 hu hrs_mem hu0u hua huv_le hBQc hBQeq
  have hEgeom1i := slice_integral_intervalIntegrable hΛ hρ₀ hm hd hDp hv ha2 hu hrs_mem hu0u hua huv_le hEgeom1c (fun _ _ _ => rfl)
  have hEquarti := slice_integral_intervalIntegrable hΛ hρ₀ hm hd hDp hv ha2 hu hrs_mem hu0u hua huv_le hEquartc hEquart_eq
  have hEqbulki := slice_integral_intervalIntegrable hΛ hρ₀ hm hd hDp hv ha2 hu hrs_mem hu0u hua huv_le hEqbulkc hEqbulk_eq
  have hsu0 : s0 ≤ su :=
    (uB_strictMono hd hDp hΛ ha.le).monotoneOn ⟨hu.1, hu.2.le⟩ ⟨hu.1.trans hu0u, hua.le⟩ hu0u
  have hR_facts := generatorRadius_slice_facts hΛ hρ₀ hm hd hDp hv ha2 hu hrs_mem hu0u hua huv_le
  have hRhs_split : (∫ s in s0..su, ∫ y in (0 : ℝ)..R₁ s, Rhs (s, y)) =
      (∫ s in s0..su, ∫ y in (0 : ℝ)..R₁ s, Egeom1 (s, y)) +
        (∫ s in s0..su, ∫ y in (0 : ℝ)..R₁ s, Equart (s, y)) := by
    rw [← intervalIntegral.integral_add hEgeom1i hEquarti]
    refine intervalIntegral.integral_congr (fun s hs => ?_)
    rw [uIcc_of_le hsu0] at hs
    obtain ⟨t, ht, rfl⟩ := uB_exists_time hd hΛ hDp hv hu hu0u hua hs
    have h1 := fixed_slice_intervalIntegrable hΛ hρ₀ hm hd hDp hv ha2 hu hrs_mem hu0u hua huv_le hEgeom1c (fun _ _ _ => rfl) ht
    have h2 := fixed_slice_intervalIntegrable hΛ hρ₀ hm hd hDp hv ha2 hu hrs_mem hu0u hua huv_le hEquartc hEquart_eq ht
    dsimp only [R₁, Rhs, Egeom1, Equart]
    exact intervalIntegral.integral_add h1 h2
  have hBulk_split : (∫ s in s0..su, ∫ y in (0 : ℝ)..R₁ s, (BP (s, y) + BQ (s, y))) =
      (∫ s in s0..su, ∫ y in (0 : ℝ)..R₁ s, BP (s, y)) +
        (∫ s in s0..su, ∫ y in (0 : ℝ)..R₁ s, BQ (s, y)) := by
    rw [← intervalIntegral.integral_add hBPi hBQi]
    refine intervalIntegral.integral_congr (fun s hs => ?_)
    rw [uIcc_of_le hsu0] at hs
    obtain ⟨t, ht, rfl⟩ := uB_exists_time hd hΛ hDp hv hu hu0u hua hs
    have h1 := fixed_slice_intervalIntegrable hΛ hρ₀ hm hd hDp hv ha2 hu hrs_mem hu0u hua huv_le hBPc hBPeq ht
    have h2 := fixed_slice_intervalIntegrable hΛ hρ₀ hm hd hDp hv ha2 hu hrs_mem hu0u hua huv_le hBQc hBQeq ht
    dsimp only [R₁]
    exact intervalIntegral.integral_add h1 h2
  have hPQ_split : (∫ s in s0..su, ∫ y in (0 : ℝ)..R₁ s, (P (s, y) + Q (s, y))) =
      (∫ s in s0..su, ∫ y in (0 : ℝ)..R₁ s, P (s, y)) +
        (∫ s in s0..su, ∫ y in (0 : ℝ)..R₁ s, Q (s, y)) := by
    rw [← intervalIntegral.integral_add hPi hQi]
    refine intervalIntegral.integral_congr (fun s hs => ?_)
    rw [uIcc_of_le hsu0] at hs
    obtain ⟨t, ht, rfl⟩ := uB_exists_time hd hΛ hDp hv hu hu0u hua hs
    have h1 := fixed_slice_intervalIntegrable hΛ hρ₀ hm hd hDp hv ha2 hu hrs_mem hu0u hua huv_le hPc hPeq ht
    have h2 := fixed_slice_intervalIntegrable hΛ hρ₀ hm hd hDp hv ha2 hu hrs_mem hu0u hua huv_le hQc hQeq ht
    dsimp only [R₁]
    exact intervalIntegral.integral_add h1 h2
  have hBP_nn : 0 ≤ ∫ s in s0..su, ∫ y in (0 : ℝ)..R₁ s, BP (s, y) :=
    intervalIntegral.integral_nonneg hsu0 (fun s hs => by
      obtain ⟨t, ht, rfl⟩ := uB_exists_time hd hΛ hDp hv hu hu0u hua hs
      exact intervalIntegral.integral_nonneg (hR_facts.1 t ht).2.1
        (fun y hy => div_nonneg (sq_nonneg _) hy.1))
  have hBQ_nn : 0 ≤ ∫ s in s0..su, ∫ y in (0 : ℝ)..R₁ s, BQ (s, y) :=
    intervalIntegral.integral_nonneg hsu0 (fun s hs => by
      obtain ⟨t, ht, rfl⟩ := uB_exists_time hd hΛ hDp hv hu hu0u hua hs
      exact intervalIntegral.integral_nonneg (hR_facts.1 t ht).2.1
        (fun y hy => div_nonneg (sq_nonneg _) (pow_nonneg hy.1 3)))
  -- Compare `BP ≤ P`, `BQ ≤ Q`, `1/2 Gm ≤ ... BQ`, `Egeom1 ≤ ... BP`
  have hP_le : (∫ s in s0..su, ∫ y in (0 : ℝ)..R₁ s, BP (s, y)) ≤
      ∫ s in s0..su, ∫ y in (0 : ℝ)..R₁ s, P (s, y) := by
    refine slice_double_integral_mono hΛ hρ₀ hm hd hDp hv ha2 hu hu0u hua hrs_mem huv_le
      hBPc hBPeq hPc hPeq (fun t ht y hy => ?_)
    rcases hy.1.eq_or_lt with rfl | hy0
    · simp [BP, P]
    · obtain ⟨v, hvI, hp, he⟩ := section_mem hΛ hd hDp hv hu ⟨ht.1, ht.2.trans_lt hua⟩
        ⟨hy.1, hy.2.trans (hR_facts.1 t ht).2.2.2⟩
      have hgb1 : 1 ≤ gb (uB D r t, y) :=
        he ▸ (mgGeom_noC3 hΛ hρ₀ hm hd ha hDp hv (t, v) hp (hvI.2.trans ha2)).2.1.1
      have hBP0 : 0 ≤ BP (uB D r t, y) := div_nonneg (sq_nonneg _) hy.1
      have heP : P (uB D r t, y) = gb (uB D r t, y) * BP (uB D r t, y) := by dsimp only [P, BP]; ring
      rw [heP]; exact le_mul_of_one_le_left hBP0 hgb1
  have hQ_le : (∫ s in s0..su, ∫ y in (0 : ℝ)..R₁ s, BQ (s, y)) ≤
      ∫ s in s0..su, ∫ y in (0 : ℝ)..R₁ s, Q (s, y) := by
    refine slice_double_integral_mono hΛ hρ₀ hm hd hDp hv ha2 hu hu0u hua hrs_mem huv_le
      hBQc hBQeq hQc hQeq (fun t ht y hy => ?_)
    rcases hy.1.eq_or_lt with rfl | hy0
    · simp [BQ, Q]
    · obtain ⟨v, hvI, hp, he⟩ := section_mem hΛ hd hDp hv hu ⟨ht.1, ht.2.trans_lt hua⟩
        ⟨hy.1, hy.2.trans (hR_facts.1 t ht).2.2.2⟩
      have hgb1 : 1 ≤ gb (uB D r t, y) :=
        he ▸ (mgGeom_noC3 hΛ hρ₀ hm hd ha hDp hv (t, v) hp (hvI.2.trans ha2)).2.1.1
      have hBQ0 : 0 ≤ BQ (uB D r t, y) := div_nonneg (sq_nonneg _) (pow_nonneg hy.1 3)
      have heQ : Q (uB D r t, y) = gb (uB D r t, y) * BQ (uB D r t, y) := by dsimp only [Q, BQ]; ring
      rw [heQ]; exact le_mul_of_one_le_left hBQ0 hgb1
  have hGm_err : 1 / 2 * (∫ s in s0..su, ∫ y in (0 : ℝ)..R₁ s, Gm (s, y)) ≤
      |Λ| * rs ^ 2 / δ * (∫ s in s0..su, ∫ y in (0 : ℝ)..R₁ s, BQ (s, y)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hsu0 (hGmi.const_mul _) (hBQi.const_mul _) (fun s hs => ?_)
    obtain ⟨t, ht, rfl⟩ := uB_exists_time hd hΛ hDp hv hu hu0u hua hs
    have h1 := fixed_slice_intervalIntegrable hΛ hρ₀ hm hd hDp hv ha2 hu hrs_mem hu0u hua huv_le hGmc hGmeq ht
    have h2 := fixed_slice_intervalIntegrable hΛ hρ₀ hm hd hDp hv ha2 hu hrs_mem hu0u hua huv_le hBQc hBQeq ht
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (hR_facts.1 t ht).2.1 (h1.const_mul _) (h2.const_mul _) (fun y hy => ?_)
    rcases hy.1.eq_or_lt with rfl | hy0
    · simp [Gm, BQ]
    · obtain ⟨v, _, hp, he⟩ := section_mem hΛ hd hDp hv hu ⟨ht.1, ht.2.trans_lt hua⟩
        ⟨hy.1, hy.2.trans (hR_facts.1 t ht).2.2.2⟩
      have hqg := quartic_geometric hΛ hρ₀ hm hd ha hDp hv ha2
        (⟨(t, v), hp, he⟩ : (uB D r t, y) ∈ U) hy0 (hy.2.trans (hR_facts.1 t ht).2.2.1)
        (partialV U ps (uB D r t, y))
      rw [← hδ] at hqg
      simpa [Gm, BQ, mul_div_assoc] using hqg.2
  have hEgeom1_err : (∫ s in s0..su, ∫ y in (0 : ℝ)..R₁ s, Egeom1 (s, y)) ≤
      3 * |Λ| * rs ^ 2 / δ * (∫ s in s0..su, ∫ y in (0 : ℝ)..R₁ s, BP (s, y)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hsu0 hEgeom1i (hBPi.const_mul _) (fun s hs => ?_)
    obtain ⟨t, ht, rfl⟩ := uB_exists_time hd hΛ hDp hv hu hu0u hua hs
    have h1 := fixed_slice_intervalIntegrable hΛ hρ₀ hm hd hDp hv ha2 hu hrs_mem hu0u hua huv_le hEgeom1c (fun _ _ _ => rfl) ht
    have h2 := fixed_slice_intervalIntegrable hΛ hρ₀ hm hd hDp hv ha2 hu hrs_mem hu0u hua huv_le hBPc hBPeq ht
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (hR_facts.1 t ht).2.1 h1 (h2.const_mul _) (fun y hy => ?_)
    rcases hy.1.eq_or_lt with rfl | hy0
    · obtain ⟨v, -, hp, he⟩ := section_mem hΛ hd hDp hv hu ⟨ht.1, ht.2.trans_lt hua⟩
        ⟨le_rfl, (hR_facts.1 t ht).2.1.trans (hR_facts.1 t ht).2.2.2⟩
      have hz := (mgH1Transport_centre hΛ hd ha hDp hv ⟨(t, v), hp, he⟩ rfl).1
      dsimp only [Egeom1, BP]; rw [hz]; norm_num
    · obtain ⟨v, _, hp, he⟩ := section_mem hΛ hd hDp hv hu ⟨ht.1, ht.2.trans_lt hua⟩
        ⟨hy.1, hy.2.trans (hR_facts.1 t ht).2.2.2⟩
      have hqg := quartic_geometric hΛ hρ₀ hm hd ha hDp hv ha2
        (⟨(t, v), hp, he⟩ : (uB D r t, y) ∈ U) hy0 (hy.2.trans (hR_facts.1 t ht).2.2.1)
        (partialV U ps (uB D r t, y))
      rw [← hδ] at hqg
      simpa [Egeom1, BP, mul_div_assoc] using hqg.1
  -- Quartic boundary and bulk bounds
  set Eqbdry : ℝ → ℝ := fun s => |Λ| * gam (s, R₁ s) * ps (s, R₁ s) ^ 4 / (4 * R₁ s)
  have hEqbdry_i : IntervalIntegrable Eqbdry volume s0 su := by
    have hsec_bdry : MapsTo (fun s => (s, R₁ s)) (Icc s0 su) U := by
      intro s hs
      obtain ⟨t, ht, rfl⟩ := uB_exists_time hd hΛ hDp hv hu hu0u hua hs
      obtain ⟨v, -, hp, he⟩ := section_mem hΛ hd hDp hv hu ⟨ht.1, ht.2.trans_lt hua⟩
        ⟨(hR_facts.1 t ht).2.1, (hR_facts.1 t ht).2.2.2⟩
      exact ⟨(t, v), hp, he⟩
    have hR_pos_bdry : ∀ s ∈ Icc s0 su, 4 * R₁ s ≠ 0 := by
      intro s hs
      obtain ⟨t, ht, rfl⟩ := uB_exists_time hd hΛ hDp hv hu hu0u hua hs
      dsimp only [R₁]
      rw [generatorRadius_outer' hΛ hd hDp hv hu hu0u hua ht]
      have ht0 : t ∈ Ico 0 a := ⟨hu.1.trans ht.1, ht.2.trans_lt hua⟩
      have hz : r (t, t) = 0 := (hd.2.2.2.2.2.2.1 _ (hDp (diag_mem_deltaP ht0))).2.mpr rfl
      have hpos := radius_slice_strictMono hd hDp hv ht0 ⟨le_rfl, ht0.2.le⟩ ⟨ht0.2.le, le_rfl⟩ ht0.2
      dsimp only at hpos
      rw [hz] at hpos; linarith
    have hcont : ContinuousOn Eqbdry (Icc s0 su) := by
      refine (((continuousOn_const.mul (hgamc.comp (continuousOn_id.prodMk hR_facts.2) hsec_bdry)).mul
        (((continuousOn_id.prodMk hR_facts.2).snd.rpow_const (fun _ _ => Or.inr (by norm_num))).mul
          (hXc.comp (continuousOn_id.prodMk hR_facts.2) hsec_bdry) |>.pow 4)).div
        (continuousOn_const.mul hR_facts.2) hR_pos_bdry).congr (fun s _ => rfl)
    exact hcont.intervalIntegrable_of_Icc hsu0
  have hEquart_ibp : (∫ s in s0..su, ∫ y in (0 : ℝ)..R₁ s, Equart (s, y)) ≤
      (∫ s in s0..su, Eqbdry s) + ∫ s in s0..su, ∫ y in (0 : ℝ)..R₁ s, Eqbulk (s, y) := by
    rw [← intervalIntegral.integral_add hEqbdry_i hEqbulki]
    refine intervalIntegral.integral_mono_on hsu0 hEquarti (hEqbdry_i.add hEqbulki) (fun s hs => ?_)
    obtain ⟨t, ht, rfl⟩ := uB_exists_time hd hΛ hDp hv hu hu0u hua hs
    have hRt_eq : R₁ (uB D r t) = r (t, a) :=
      generatorRadius_outer' hΛ hd hDp hv hu hu0u hua ht
    dsimp only [Equart, Eqbdry, Eqbulk]
    change ∫ y in (0 : ℝ)..R₁ (uB D r t), _ ≤ _ + ∫ y in (0 : ℝ)..R₁ (uB D r t), _
    rw [hRt_eq]
    exact quartic_slice_ibp_bound hΛ hρ₀ hm hd hDp hv ha2 hu ⟨ht.1, ht.2.trans_lt hua⟩
  have hq_bulk := quartic_bulk hΛ hρ₀ hm hd hDp hv ha2 hu hu0u hua hboot_u
  have hq_bdry := quartic_boundary_integrated hΛ hρ₀ hm hd hDp hv ha2 hu hu0u hua (φ := φ)
  rw [← hδ] at hq_bulk hq_bdry
  -- Initial `S u₀ ≤ A² / 1000`
  have hSu0_le : ∫ y in (0 : ℝ)..rs, partialV U ps (s0, y) ^ 2 ≤ A ^ 2 / 1000 := by
    have hsec0 : ∀ y ∈ Icc 0 rs, (s0, y) ∈ U := by
      intro y hy; obtain ⟨v, -, hp, he⟩ := section_mem hΛ hd hDp hv hu ⟨le_rfl, hu.2⟩ hy
      exact ⟨(u₀, v), hp, he⟩
    have hbdd : BddAbove ((fun y => X (s0, y) ^ 2) '' Icc 0 rs) :=
      (isCompact_Icc.image_of_continuousOn
        ((hXc.comp (continuousOn_const.prodMk continuousOn_id) hsec0).pow 2)).bddAbove
    have hsup_nn : 0 ≤ sSup ((fun y => X (s0, y) ^ 2) '' Icc 0 rs) :=
      (sq_nonneg _).trans (le_csSup hbdd ⟨0, ⟨le_rfl, hrs0⟩, rfl⟩)
    linarith
  -- Numeric assembly
  have hΛa : 0 ≤ |Λ| := abs_nonneg Λ
  have hcoeff_le : |Λ| * rs ^ 2 / δ ≤ |Λ| * rs ^ 2 / δ ^ 2 :=
    div_le_div_of_nonneg_left (by positivity) (pow_pos hδ0 2)
      (sq δ ▸ mul_le_of_le_one_right hδ0.le hδ1)
  set I_BP := ∫ s in s0..su, ∫ y in (0 : ℝ)..R₁ s, BP (s, y)
  set I_BQ := ∫ s in s0..su, ∫ y in (0 : ℝ)..R₁ s, BQ (s, y)
  set c := |Λ| * rs ^ 2 / δ ^ 2
  have hc_nn : 0 ≤ c := by positivity
  have hc_le : c ≤ 1 / 4000000 := hnum_s1.2
  have herr_1 : 1 / 2 * (∫ s in s0..su, ∫ y in (0 : ℝ)..R₁ s, Gm (s, y)) ≤ c * I_BQ :=
    hGm_err.trans (mul_le_mul_of_nonneg_right hcoeff_le hBQ_nn)
  have herr_2 : (∫ s in s0..su, ∫ y in (0 : ℝ)..R₁ s, Egeom1 (s, y)) ≤ 3 * c * I_BP :=
    hEgeom1_err.trans (mul_le_mul_of_nonneg_right
      (by calc 3 * |Λ| * rs ^ 2 / δ = 3 * (|Λ| * rs ^ 2 / δ) := by ring
            _ ≤ 3 * c := mul_le_mul_of_nonneg_left hcoeff_le (by norm_num)) hBP_nn)
  have hq_bulk' : (∫ s in s0..su, ∫ y in (0 : ℝ)..R₁ s, Eqbulk (s, y)) ≤ c * A ^ 2 := by
    have h1 : |Λ| * A ^ 2 * rs ^ 2 / δ ^ 2 = c * A ^ 2 := by dsimp only [c]; ring
    exact h1 ▸ hq_bulk
  have hq_bdry' : (∫ s in s0..su, Eqbdry s) ≤ 2 * c * I_BP := by
    have h1 : 2 * |Λ| * rs ^ 2 / δ ^ 2 * I_BP = 2 * c * I_BP := by dsimp only [c]; ring
    exact h1 ▸ hq_bdry
  set Su_val := ∫ y in (0 : ℝ)..r (u, a), partialV U ps (su, y) ^ 2
  set Bulk_val := I_BP + I_BQ
  have hBulk_eq : (∫ s in s0..su, ∫ y in (0 : ℝ)..R₁ s, (BP (s, y) + BQ (s, y))) = Bulk_val :=
    hBulk_split
  have hSu_nn : 0 ≤ Su_val := by
    have hr0 : 0 ≤ r (u, a) :=
      (hd.2.2.2.2.2.2.1 _ (slice_mem hDp ⟨hu.1.trans hu0u, hua⟩ ⟨hua.le, le_rfl⟩)).1
    exact intervalIntegral.integral_nonneg hr0 (fun y _ => sq_nonneg _)
  have hBulk_nn : 0 ≤ Bulk_val := add_nonneg hBP_nn hBQ_nn
  have hSu_eq : Su_val = ∫ y in (0 : ℝ)..R₁ su, partialV U ps (su, y) ^ 2 := by
    dsimp only [Su_val]; rw [hR₁_u]
  have hS0_eq : ∫ y in (0 : ℝ)..R₁ s0, partialV U ps (s0, y) ^ 2 =
      ∫ y in (0 : ℝ)..rs, partialV U ps (s0, y) ^ 2 := by rw [hR₁_0]
  have henergy_u : Su_val + Bulk_val / 16 ≤ A ^ 2 / 1000 + (25 / 100000000 : ℝ) * A ^ 2 :=
    step7_numeric_combine hc_nn hc_le hBP_nn hBQ_nn hBulk_nn hSu_eq hS0_eq rfl hPQ_split
      hP_le hQ_le hhi htr.1 hRhs_split herr_1 herr_2 hEquart_ibp hq_bulk' hq_bdry' hSu0_le
  have hnum := mgH1Bootstrap_numeric hA hSu_nn hBulk_nn henergy_u
  rw [← hBulk_eq] at hnum
  exact ⟨hnum.1, hnum.2.1, hnum.2.2.1, hnum.2.2.2.2⟩

include hf in
/-- Step 7 ( L413–417), development form: under `(S1)` at `u₀`, initial `A`-bound,
and bootstrap `|rX| ≤ A` on `𝒟(u₁, r_*)` (`u₁ ∈ [u₀, a)`), the energy inequality closes to give
`S(u₁) ≤ 0.0011 A²`, `Bulk(u₁) ≤ 0.018 A²`, `S(u₁) + Bulk(u₁) ≤ A² / 5`,
`√(S(u₁)) ≤ 0.034 A`, and for all `u ∈ [u₀, u₁]` and `y ∈ [0, r(u, a)]`,
`|y X(u_B(u), y)| ≤ √(S(u)) ≤ 0.034 A ≤ A / 2`. -/
lemma mgH1Bootstrap_step7_dev
    {δ : ℝ} (hδ : δ = 1 - Elem.dataMass Λ R φd ρ₀)
    (hS1 : r (u₀, a) ≤ δ ^ 3 / (2000 * (1 + |Λ|)))
    {A : ℝ} (hA : 0 < A)
    (hinit : sSup ((fun y => bondiX D r φ a (uB D r u₀, y) ^ 2) '' Icc 0 (r (u₀, a))) +
        ∫ y in (0 : ℝ)..r (u₀, a), partialV (bondiImage D r a) (bondiPsi D r φ a) (uB D r u₀, y) ^ 2 ≤
      A ^ 2 / 1000)
    {u₁ : ℝ} (h01 : u₀ ≤ u₁) (h1a : u₁ < a)
    (hboot : ∀ q ∈ truncatedDomain D r u₀ u₁ a, |q.2 * bondiX D r φ a q| ≤ A) :
    let U := bondiImage D r a
    let ps := bondiPsi D r φ a
    let S : ℝ → ℝ := fun u => ∫ y in (0 : ℝ)..r (u, a), partialV U ps (uB D r u, y) ^ 2
    let Bulk : ℝ → ℝ := fun u =>
      ∫ s in (uB D r u₀)..(uB D r u),
        ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s (r (u₀, a)),
          (partialV U ps (s, y) ^ 2 / y + ps (s, y) ^ 2 / y ^ 3)
    S u₁ ≤ (11 / 10000 : ℝ) * A ^ 2 ∧
    Bulk u₁ ≤ (18 / 1000 : ℝ) * A ^ 2 ∧
    Real.sqrt (S u₁) ≤ (34 / 1000 : ℝ) * A ∧
    S u₁ + Bulk u₁ ≤ A ^ 2 / 5 ∧
    ∀ u ∈ Icc u₀ u₁, ∀ y ∈ Icc 0 (r (u, a)),
      |y * bondiX D r φ a (uB D r u, y)| ≤ Real.sqrt (S u) ∧
      Real.sqrt (S u) ≤ (34 / 1000 : ℝ) * A ∧
      (34 / 1000 : ℝ) * A ≤ A / 2 := by
  dsimp only
  have hc1 := step7_energy_closing hΛ hρ₀ hm hd hf hDp hv ha2 hu hδ hS1 hA hinit h1a hboot ⟨h01, le_rfl⟩
  refine ⟨hc1.1, hc1.2.1, hc1.2.2.1, hc1.2.2.2, fun u huI y hy => ?_⟩
  have hcu := step7_energy_closing hΛ hρ₀ hm hd hf hDp hv ha2 hu hδ hS1 hA hinit h1a hboot huI
  have hpt := (pointwise_rX_le_sqrt_S hΛ hd hDp hv hu ⟨huI.1, huI.2.trans_lt h1a⟩ hy).2
  exact ⟨hpt, hcu.2.2.1, by linarith⟩

end PointwiseAndStep7

section BootstrapClosureAndMonotone

variable {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
  {Ω r φ : ℝ × ℝ → ℝ} {a : ℝ}
variable (hΛ : Λ < 0) {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
  (hd : IsDevelopment k Λ R φd D Ω r φ) (hf : ContDiffOn ℝ 3 φd (Icc 0 R))
  (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) (ha2 : a ≤ 2 * ρ₀)
  {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a)
include hΛ hρ₀ hm hd hf hDp hv ha2 hu

/-- Step 8 part 1 ( L418–422): continuity of the slice supremum and bootstrap
closure show `𝔅 = [u₀, a)`, and the `S`, `Bulk`, and `|rX|` bounds hold for all `u₁ ∈ [u₀, a)`. -/
lemma mgH1Bootstrap_closure_dev
    {δ : ℝ} (hδ : δ = 1 - Elem.dataMass Λ R φd ρ₀)
    (hS1 : r (u₀, a) ≤ δ ^ 3 / (2000 * (1 + |Λ|)))
    {A : ℝ} (hA : 0 < A)
    (hinit : sSup ((fun y => bondiX D r φ a (uB D r u₀, y) ^ 2) '' Icc 0 (r (u₀, a))) +
        ∫ y in (0 : ℝ)..r (u₀, a), partialV (bondiImage D r a) (bondiPsi D r φ a) (uB D r u₀, y) ^ 2 ≤
      A ^ 2 / 1000) :
    let U := bondiImage D r a
    let ps := bondiPsi D r φ a
    let X := bondiX D r φ a
    let B : Set ℝ := {u₁ ∈ Ico u₀ a | ∀ q ∈ truncatedDomain D r u₀ u₁ a, |q.2 * X q| ≤ A}
    let S : ℝ → ℝ := fun u => ∫ y in (0 : ℝ)..r (u, a), partialV U ps (uB D r u, y) ^ 2
    let Bulk : ℝ → ℝ := fun u =>
      ∫ s in (uB D r u₀)..(uB D r u),
        ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s (r (u₀, a)),
          (partialV U ps (s, y) ^ 2 / y + ps (s, y) ^ 2 / y ^ 3)
    B = Ico u₀ a ∧
    ∀ u₁ ∈ Ico u₀ a,
      S u₁ ≤ (11 / 10000 : ℝ) * A ^ 2 ∧
      Bulk u₁ ≤ (18 / 1000 : ℝ) * A ^ 2 ∧
      Real.sqrt (S u₁) ≤ (34 / 1000 : ℝ) * A ∧
      S u₁ + Bulk u₁ ≤ A ^ 2 / 5 ∧
      ∀ y ∈ Icc 0 (r (u₁, a)),
        (0 < y → |y * X (uB D r u₁, y)| = |ps (uB D r u₁, y)| / Real.sqrt y) ∧
        |y * X (uB D r u₁, y)| ≤ Real.sqrt (S u₁) ∧
        Real.sqrt (S u₁) ≤ (34 / 1000 : ℝ) * A ∧
        (34 / 1000 : ℝ) * A ≤ A / 2 := by
  dsimp only
  have ha : 0 < a := hu.1.trans_lt hu.2
  have hreg := Mg155.mgReg_regularRegion hΛ hd hρ₀ hm
  have hδ0 : 0 < δ := hδ ▸ hreg.1
  have hδ1 : δ ≤ 1 := hδ ▸ hreg.2.1
  have hrs0 : 0 ≤ r (u₀, a) :=
    (hd.2.2.2.2.2.2.1 _ (slice_mem hDp hu ⟨hu.2.le, le_rfl⟩)).1
  have hnum_s1 := shrink1_numerics hδ0 hδ1 hrs0 hS1
  let f : ℝ → ℝ := fun t =>
    sSup ((fun y => |y * bondiX D r φ a (uB D r t, y)|) '' Icc 0 (r (t, a)))
  have hXc : ContinuousOn (bondiX D r φ a) (bondiImage D r a) := fun q hq =>
    (bondiX_differentiableWithinAt hΛ hd ha hDp hv hq).continuousWithinAt
  have hf_u0_lt : f u₀ < A := by
    have hsec0 : ∀ y ∈ Icc 0 (r (u₀, a)), (uB D r u₀, y) ∈ bondiImage D r a := by
      intro y hy; obtain ⟨v, -, hp, he⟩ := section_mem hΛ hd hDp hv hu ⟨le_rfl, hu.2⟩ hy
      exact ⟨(u₀, v), hp, he⟩
    have hX0c : ContinuousOn (fun y => bondiX D r φ a (uB D r u₀, y) ^ 2) (Icc 0 (r (u₀, a))) :=
      (hXc.comp (continuousOn_const.prodMk continuousOn_id) hsec0).pow 2
    have hbdd : BddAbove ((fun y => bondiX D r φ a (uB D r u₀, y) ^ 2) '' Icc 0 (r (u₀, a))) :=
      (isCompact_Icc.image_of_continuousOn hX0c).bddAbove
    have hS0_nn : 0 ≤ ∫ y in (0 : ℝ)..r (u₀, a),
        partialV (bondiImage D r a) (bondiPsi D r φ a) (uB D r u₀, y) ^ 2 :=
      intervalIntegral.integral_nonneg hrs0 (fun y _ => sq_nonneg _)
    have hsup_le : f u₀ ≤ A / 10 := by
      refine csSup_le ⟨|0 * bondiX D r φ a (uB D r u₀, 0)|, 0, ⟨le_rfl, hrs0⟩, rfl⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      have hyX2 : bondiX D r φ a (uB D r u₀, y) ^ 2 ≤ A ^ 2 / 1000 :=
        (le_csSup hbdd ⟨y, hy, rfl⟩).trans (by linarith)
      have hsq : (y * bondiX D r φ a (uB D r u₀, y)) ^ 2 ≤ (A / 10) ^ 2 := by
        have h1 : y ^ 2 ≤ r (u₀, a) ^ 2 := pow_le_pow_left₀ hy.1 hy.2 2
        have h2 : r (u₀, a) ^ 2 ≤ 1 := by nlinarith [hnum_s1.1]
        calc (y * bondiX D r φ a (uB D r u₀, y)) ^ 2
            = y ^ 2 * bondiX D r φ a (uB D r u₀, y) ^ 2 := by ring
          _ ≤ 1 * (A ^ 2 / 1000) := mul_le_mul (h1.trans h2) hyX2 (sq_nonneg _) zero_le_one
          _ ≤ (A / 10) ^ 2 := by nlinarith
      calc |y * bondiX D r φ a (uB D r u₀, y)|
          = Real.sqrt ((y * bondiX D r φ a (uB D r u₀, y)) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt ((A / 10) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = A / 10 := Real.sqrt_sq (by positivity)
    linarith
  have hboot_of_f : ∀ t ∈ Ico u₀ a, (∀ s ∈ Icc u₀ t, f s ≤ A) →
      ∀ q ∈ truncatedDomain D r u₀ t a, |q.2 * bondiX D r φ a q| ≤ A := by
    intro t ht hfs q hq
    obtain ⟨⟨s, v⟩, ⟨hs0, hst, hsv, hva⟩, rfl⟩ := hq
    have hsI : s ∈ Ico u₀ a := ⟨hs0, hst.trans_lt ht.2⟩
    have hs0' : s ∈ Ico 0 a := ⟨hu.1.trans hsI.1, hsI.2⟩
    have hsec : ∀ y ∈ Icc 0 (r (s, a)), (uB D r s, y) ∈ bondiImage D r a := by
      intro y hy; obtain ⟨v', -, hp, he⟩ := section_mem hΛ hd hDp hv hu hsI hy; exact ⟨(s, v'), hp, he⟩
    have hfsc : ContinuousOn (fun y => |y * bondiX D r φ a (uB D r s, y)|) (Icc 0 (r (s, a))) :=
      (continuousOn_id.mul (hXc.comp (continuousOn_const.prodMk continuousOn_id) hsec)).abs
    have hbdd : BddAbove ((fun y => |y * bondiX D r φ a (uB D r s, y)|) '' Icc 0 (r (s, a))) :=
      (isCompact_Icc.image_of_continuousOn hfsc).bddAbove
    have hry : r (s, v) ∈ Icc 0 (r (s, a)) :=
      ⟨slice_radius_nonneg hd hΛ hDp hv hu ⟨hs0, hsI.2.le⟩ hsI.2 ⟨hsv, hva⟩,
        (radius_slice_strictMono hd hDp hv hs0').monotoneOn ⟨hsv, hva⟩ ⟨hsI.2.le, le_rfl⟩ hva⟩
    exact (le_csSup hbdd ⟨r (s, v), hry, rfl⟩).trans (hfs s ⟨hs0, hst⟩)
  have hclosed : ∀ u₁ ∈ Ico u₀ a, ∀ q ∈ truncatedDomain D r u₀ u₁ a,
      |q.2 * bondiX D r φ a q| ≤ A := by
    intro u₁ hu₁
    have hf_cont : ContinuousOn f (Icc u₀ u₁) :=
      mgH1Bootstrap_modelSliceSup hΛ hd ha hDp hv hu.1 hu₁.1 hu₁.2
    have himp : ∀ t ∈ Icc u₀ u₁, (∀ s ∈ Icc u₀ t, f s ≤ A) → f t ≤ (34 / 1000 : ℝ) * A := by
      intro t ht hfs
      have htI : t ∈ Ico u₀ a := ⟨ht.1, ht.2.trans_lt hu₁.2⟩
      have h7 := mgH1Bootstrap_step7_dev hΛ hρ₀ hm hd hf hDp hv ha2 hu hδ hS1 hA hinit ht.1 htI.2
        (hboot_of_f t htI hfs)
      have hrt0 : 0 ≤ r (t, a) :=
        (hd.2.2.2.2.2.2.1 _ (slice_mem hDp ⟨hu.1.trans ht.1, htI.2⟩ ⟨htI.2.le, le_rfl⟩)).1
      refine csSup_le ⟨|0 * bondiX D r φ a (uB D r t, 0)|, 0, ⟨le_rfl, hrt0⟩, rfl⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      have hyb := h7.2.2.2.2 t ⟨ht.1, le_rfl⟩ y hy
      exact hyb.1.trans hyb.2.1
    have hcl := mgH1Bootstrap_closedInterval hu₁.1 hA hf_cont hf_u0_lt himp
    exact hboot_of_f u₁ hu₁ (fun s hs => (hcl s hs).trans (by linarith))
  refine ⟨?_, ?_⟩
  · ext u₁
    simp only [mem_ofPred_eq, mem_Ico]
    exact ⟨fun h => h.1, fun h => ⟨h, hclosed u₁ h⟩⟩
  · intro u₁ hu₁
    have h7 := mgH1Bootstrap_step7_dev hΛ hρ₀ hm hd hf hDp hv ha2 hu hδ hS1 hA hinit hu₁.1 hu₁.2
      (hclosed u₁ hu₁)
    refine ⟨h7.1, h7.2.1, h7.2.2.1, h7.2.2.2.1, fun y hy => ?_⟩
    have hpt := pointwise_rX_le_sqrt_S hΛ hd hDp hv hu hu₁ hy
    have hb := h7.2.2.2.2 u₁ ⟨hu₁.1, le_rfl⟩ y hy
    exact ⟨hpt.1, hpt.2, hb.2.1, hb.2.2⟩

/-- Step 8 part 2 ( L422): identification of `Bulk(u₁)` with the 2D Lebesgue integral
over `truncatedDomain D r u₀ u₁ a` and monotone convergence as `u₁ ↑ a` to `Bulk(𝒟(u₀))`. -/
lemma mgH1Bootstrap_monotone_dev
    {δ : ℝ} (hδ : δ = 1 - Elem.dataMass Λ R φd ρ₀)
    (hS1 : r (u₀, a) ≤ δ ^ 3 / (2000 * (1 + |Λ|)))
    {A : ℝ} (hA : 0 < A)
    (hinit : sSup ((fun y => bondiX D r φ a (uB D r u₀, y) ^ 2) '' Icc 0 (r (u₀, a))) +
        ∫ y in (0 : ℝ)..r (u₀, a), partialV (bondiImage D r a) (bondiPsi D r φ a) (uB D r u₀, y) ^ 2 ≤
      A ^ 2 / 1000) :
    let U := bondiImage D r a
    let ps := bondiPsi D r φ a
    let X := bondiX D r φ a
    let S : ℝ → ℝ := fun u => ∫ y in (0 : ℝ)..r (u, a), partialV U ps (uB D r u, y) ^ 2
    let bulkDens : ℝ × ℝ → ℝ := fun q => partialV U ps q ^ 2 / q.2 + ps q ^ 2 / q.2 ^ 3
    let Bulk : ℝ → ℝ := fun u =>
      ∫ s in (uB D r u₀)..(uB D r u),
        ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s (r (u₀, a)), bulkDens (s, y)
    MonotoneOn Bulk (Ico u₀ a) ∧
    IntegrableOn bulkDens (bondiDomain D r u₀ a) volume ∧
    Tendsto Bulk (𝓝[<] a) (𝓝 (∫ q in bondiDomain D r u₀ a, bulkDens q)) ∧
    ∫ q in bondiDomain D r u₀ a, bulkDens q ≤ (18 / 1000 : ℝ) * A ^ 2 ∧
    sSup (S '' Ico u₀ a) ≤ (11 / 10000 : ℝ) * A ^ 2 ∧
    sSup (S '' Ico u₀ a) + ∫ q in bondiDomain D r u₀ a, bulkDens q ≤ A ^ 2 / 5 ∧
    ∀ q ∈ bondiDomain D r u₀ a,
      |q.2 * X q| ≤ (34 / 1000 : ℝ) * A ∧ |q.2 * X q| ≤ A / 2 := by
  dsimp only
  have ha : 0 < a := hu.1.trans_lt hu.2
  have hcl := mgH1Bootstrap_closure_dev hΛ hρ₀ hm hd hf hDp hv ha2 hu hδ hS1 hA hinit
  set U := bondiImage D r a
  set ps := bondiPsi D r φ a
  set X := bondiX D r φ a
  set S : ℝ → ℝ := fun u => ∫ y in (0 : ℝ)..r (u, a), partialV U ps (uB D r u, y) ^ 2
  set bulkDens : ℝ × ℝ → ℝ := fun q => partialV U ps q ^ 2 / q.2 + ps q ^ 2 / q.2 ^ 3
  set R₁ : ℝ → ℝ := fun s => generatorRadius hd hDp hv hu s (r (u₀, a))
  set Bulk : ℝ → ℝ := fun u =>
    ∫ s in (uB D r u₀)..(uB D r u), ∫ y in (0 : ℝ)..R₁ s, bulkDens (s, y)
  have hrs_pos : 0 < r (u₀, a) := by
    have hz : r (u₀, u₀) = 0 :=
      (hd.2.2.2.2.2.2.1 _ (slice_mem hDp hu ⟨le_rfl, hu.2.le⟩)).2.mpr rfl
    have := radius_slice_strictMono hd hDp hv hu ⟨le_rfl, hu.2.le⟩ ⟨hu.2.le, le_rfl⟩ hu.2
    simpa [hz] using this
  have hrs_mem : r (u₀, a) ∈ Ioc 0 (r (u₀, a)) := ⟨hrs_pos, le_rfl⟩
  have hV_outer : generatorV hd hDp hv hu (r (u₀, a)) (outerInitialRadius_mem hd hDp hu) = a :=
    generatorV_outer hd hDp hv hu
  have hXc : ContinuousOn X U := fun q hq =>
    (bondiX_differentiableWithinAt hΛ hd ha hDp hv hq).continuousWithinAt
  have hXrc : ContinuousOn (partialV U X) U := bondiX_partialV_continuousOn (φ := φ) hΛ hd ha hDp hv
  set Gbulk : ℝ × ℝ → ℝ := fun q => (3 / 2 * X q + q.2 * partialV U X q) ^ 2 + X q ^ 2
  have hGbulkc : ContinuousOn Gbulk U :=
    (((continuousOn_const.mul hXc).add (continuousOn_snd.mul hXrc)).pow 2).add (hXc.pow 2)
  have hbulk_eq : ∀ q ∈ U, 0 < q.2 → bulkDens q = Gbulk q := by
    intro q hq hq0
    dsimp only [bulkDens, Gbulk]
    rw [psi_deriv_sq_div hΛ hd hDp hv hq hq0, bondiPsi_sq (D := D) (r := r) (φ := φ) (a := a) hq0.le]
    have hq0' := hq0.ne'; field_simp; rfl
  have hnull_zero : volume {q : ℝ × ℝ | q.2 = 0} = 0 := by
    have heq : {q : ℝ × ℝ | q.2 = 0} = (univ : Set ℝ) ×ˢ ({0} : Set ℝ) := by ext ⟨x, y⟩; simp
    rw [heq, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  have hm' := uB_strictMono hd hDp hΛ ha.le
  have hom_facts : ∀ u₁ ∈ Ico u₀ a,
      IsCompact (truncatedDomain D r u₀ u₁ a) ∧
      MeasurableSet (truncatedDomain D r u₀ u₁ a) ∧
      truncatedDomain D r u₀ u₁ a ⊆ U ∧
      IntegrableOn bulkDens (truncatedDomain D r u₀ u₁ a) volume ∧
      ∫ q in truncatedDomain D r u₀ u₁ a, bulkDens q = Bulk u₁ := by
    intro u₁ hu₁
    have huv_le : u₁ ≤ generatorV hd hDp hv hu (r (u₀, a)) ⟨hrs_mem.1.le, hrs_mem.2⟩ := by
      change u₁ ≤ generatorV hd hDp hv hu (r (u₀, a)) (outerInitialRadius_mem hd hDp hu)
      rw [hV_outer]; exact hu₁.2.le
    have hR_facts := generatorRadius_slice_facts hΛ hρ₀ hm hd hDp hv ha2 hu hrs_mem hu₁.1 hu₁.2 huv_le
    have hK_null : IsCompact (truncatedNullDomain u₀ u₁ a) := by
      have hsub : truncatedNullDomain u₀ u₁ a ⊆ Icc u₀ u₁ ×ˢ Icc u₀ a := fun ⟨t, v⟩ ht =>
        ⟨⟨ht.1, ht.2.1⟩, ⟨ht.1.trans ht.2.2.1, ht.2.2.2⟩⟩
      have hcl : IsClosed (truncatedNullDomain u₀ u₁ a) := by
        have h1 : IsClosed {q : ℝ × ℝ | u₀ ≤ q.1} := isClosed_le continuous_const continuous_fst
        have h2 : IsClosed {q : ℝ × ℝ | q.1 ≤ u₁} := isClosed_le continuous_fst continuous_const
        have h3 : IsClosed {q : ℝ × ℝ | q.1 ≤ q.2} := isClosed_le continuous_fst continuous_snd
        have h4 : IsClosed {q : ℝ × ℝ | q.2 ≤ a} := isClosed_le continuous_snd continuous_const
        change IsClosed ({q : ℝ × ℝ | u₀ ≤ q.1 ∧ q.1 ≤ u₁ ∧ q.1 ≤ q.2 ∧ q.2 ≤ a})
        exact (h1.inter (h2.inter (h3.inter h4)))
      exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hcl hsub
    have hchart_cont : ContinuousOn (chartMap (uB D r) r) (truncatedNullDomain u₀ u₁ a) := by
      have hsub : truncatedNullDomain u₀ u₁ a ⊆ deltaP a := fun ⟨t, v⟩ ht =>
        mem_deltaP_iff.mpr ⟨hu.1.trans ht.1, ht.2.2.1, ht.2.2.2, ht.2.1.trans_lt hu₁.2⟩
      have hrc : ContinuousOn r D := hd.2.2.2.2.2.1.2.2.2.1.continuousOn
      have huBc : ContinuousOn (uB D r) (Icc 0 a) := uB_continuous hd hDp hΛ ha.le
      exact (huBc.comp continuousOn_fst (fun p hp =>
        ⟨(mem_deltaP_iff.1 (hsub hp)).1, (mem_deltaP_iff.1 (hsub hp)).2.2.2.le⟩)).prodMk
        (hrc.comp continuousOn_id (fun p hp => hDp (hsub hp)))
    have hK_om : IsCompact (truncatedDomain D r u₀ u₁ a) := hK_null.image_of_continuousOn hchart_cont
    have hsubU : truncatedDomain D r u₀ u₁ a ⊆ U := by
      rintro _ ⟨⟨t, v⟩, ht, rfl⟩
      exact mem_image_of_mem _ (mem_deltaP_iff.mpr ⟨hu.1.trans ht.1, ht.2.2.1, ht.2.2.2,
        ht.2.1.trans_lt hu₁.2⟩)
    have hG_int : IntegrableOn Gbulk (truncatedDomain D r u₀ u₁ a) volume :=
      (hGbulkc.mono hsubU).integrableOn_compact hK_om
    have hbd_ae : EqOn bulkDens Gbulk (truncatedDomain D r u₀ u₁ a \ {q | q.2 = 0}) := by
      intro q hq
      obtain ⟨⟨t, v⟩, ht, htv⟩ := hq.1
      have hr0 : 0 ≤ q.2 := by
        rw [← htv]; exact (hd.2.2.2.2.2.2.1 _ (hDp (mem_deltaP_iff.mpr
          ⟨hu.1.trans ht.1, ht.2.2.1, ht.2.2.2, ht.2.1.trans_lt hu₁.2⟩))).1
      exact hbulk_eq q (hsubU hq.1) (lt_of_le_of_ne hr0 (fun h => hq.2 h.symm))
    have hmem1 : truncatedDomain D r u₀ u₁ a ∈ ae (volume.restrict (truncatedDomain D r u₀ u₁ a)) :=
      ae_restrict_mem hK_om.measurableSet
    have hmem2 : {q : ℝ × ℝ | q.2 = 0}ᶜ ∈ ae (volume.restrict (truncatedDomain D r u₀ u₁ a)) := by
      rw [mem_ae_iff, compl_compl, Measure.restrict_apply' hK_om.measurableSet]
      exact measure_mono_null inter_subset_left hnull_zero
    have h_ae : ∀ᵐ q ∂(volume.restrict (truncatedDomain D r u₀ u₁ a)), bulkDens q = Gbulk q := by
      filter_upwards [hmem1, hmem2] with q hq1 hq2; exact hbd_ae ⟨hq1, hq2⟩
    have hbulk_int : IntegrableOn bulkDens (truncatedDomain D r u₀ u₁ a) volume :=
      hG_int.congr_fun_ae (h_ae.mono fun _ h => h.symm)
    have hEq_int : ∫ q in truncatedDomain D r u₀ u₁ a, bulkDens q =
        ∫ q in truncatedDomain D r u₀ u₁ a, Gbulk q := integral_congr_ae h_ae
    have hs01 : uB D r u₀ ≤ uB D r u₁ :=
      hm'.monotoneOn ⟨hu.1, hu.2.le⟩ ⟨hu.1.trans hu₁.1, hu₁.2.le⟩ hu₁.1
    have hOm_char : ∀ s y, (s, y) ∈ truncatedDomain D r u₀ u₁ a ↔
        s ∈ Icc (uB D r u₀) (uB D r u₁) ∧ y ∈ Icc 0 (R₁ s) := by
      intro s y
      rw [mgDomain_truncated hd hΛ hDp hv hu.1 hu₁.1 hu₁.2 hu₁.2.le le_rfl]
      constructor
      · rintro ⟨hs_img, hs0, hs1, hy0, hyR⟩
        have hsI : s ∈ Icc (uB D r u₀) (uB D r u₁) := ⟨hs0, hs1⟩
        obtain ⟨t, ht, hts⟩ := uB_exists_time hd hΛ hDp hv hu hu₁.1 hu₁.2 hsI
        have htI : t ∈ Ico 0 a := ⟨hu.1.trans ht.1, ht.2.trans_lt hu₁.2⟩
        have heInv : timeInverse D r a s (image_mono Ico_subset_Icc_self hs_img) = t :=
          hm'.injOn (timeInverse_spec _).1 ⟨htI.1, htI.2.le⟩ ((timeInverse_spec _).2.trans hts.symm)
        rw [heInv] at hyR
        have hR1_eq : R₁ s = r (t, a) := by
          dsimp only [R₁]; rw [← hts]; exact generatorRadius_outer' hΛ hd hDp hv hu hu₁.1 hu₁.2 ht
        exact ⟨hsI, hy0, hR1_eq ▸ hyR⟩
      · rintro ⟨hsI, hy0, hyR⟩
        obtain ⟨t, ht, hts⟩ := uB_exists_time hd hΛ hDp hv hu hu₁.1 hu₁.2 hsI
        have htI : t ∈ Ico 0 a := ⟨hu.1.trans ht.1, ht.2.trans_lt hu₁.2⟩
        have hs_img : s ∈ uB D r '' Ico 0 a := ⟨t, htI, hts⟩
        have heInv : timeInverse D r a s (image_mono Ico_subset_Icc_self hs_img) = t :=
          hm'.injOn (timeInverse_spec _).1 ⟨htI.1, htI.2.le⟩ ((timeInverse_spec _).2.trans hts.symm)
        have hR1_eq : R₁ s = r (t, a) := by
          dsimp only [R₁]; rw [← hts]; exact generatorRadius_outer' hΛ hd hDp hv hu hu₁.1 hu₁.2 ht
        refine ⟨hs_img, hsI.1, hsI.2, hy0, ?_⟩
        rw [heInv, ← hR1_eq]; exact hyR
    have hFubini : ∫ q in truncatedDomain D r u₀ u₁ a, Gbulk q = Bulk u₁ := by
      set Om := truncatedDomain D r u₀ u₁ a
      rw [← integral_indicator hK_om.measurableSet]
      have hint_ind : Integrable (Om.indicator Gbulk) ((volume : Measure ℝ).prod volume) := by
        rw [← Measure.volume_eq_prod]; exact (integrable_indicator_iff hK_om.measurableSet).2 hG_int
      rw [Measure.volume_eq_prod, integral_prod _ hint_ind]
      have hslice_y : ∀ s, (∫ y, Om.indicator Gbulk (s, y)) =
          (Icc (uB D r u₀) (uB D r u₁)).indicator
            (fun s => ∫ y in (0 : ℝ)..R₁ s, bulkDens (s, y)) s := by
        intro s
        by_cases hs : s ∈ Icc (uB D r u₀) (uB D r u₁)
        · rw [indicator_of_mem hs]
          obtain ⟨t, ht, hts⟩ := uB_exists_time hd hΛ hDp hv hu hu₁.1 hu₁.2 hs
          have hRnn : 0 ≤ R₁ s := by rw [← hts]; exact (hR_facts.1 t ht).2.1
          have hRa : R₁ s ≤ r (t, a) := by rw [← hts]; exact (hR_facts.1 t ht).2.2.2
          have e_ind : ∀ y, Om.indicator Gbulk (s, y) = (Icc 0 (R₁ s)).indicator (fun y => Gbulk (s, y)) y := by
            intro y
            by_cases hy : y ∈ Icc 0 (R₁ s)
            · rw [indicator_of_mem ((hOm_char s y).2 ⟨hs, hy⟩), indicator_of_mem hy]
            · rw [indicator_of_notMem (fun h => hy ((hOm_char s y).1 h).2), indicator_of_notMem hy]
          simp_rw [e_ind]
          rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
            ← intervalIntegral.integral_of_le hRnn, intervalIntegral.integral_of_le hRnn,
            intervalIntegral.integral_of_le hRnn]
          refine setIntegral_congr_fun measurableSet_Ioc (fun y hy => ?_)
          obtain ⟨v, -, hp, he⟩ := section_mem hΛ hd hDp hv hu ⟨ht.1, ht.2.trans_lt hu₁.2⟩
            ⟨hy.1.le, hy.2.trans hRa⟩
          rw [← hts]; exact (hbulk_eq (uB D r t, y) ⟨(t, v), hp, he⟩ hy.1).symm
        · rw [indicator_of_notMem hs]
          have e_zero : ∀ y, Om.indicator Gbulk (s, y) = 0 := fun y =>
            indicator_of_notMem (fun h => hs ((hOm_char s y).1 h).1) _
          simp [e_zero]
      simp_rw [hslice_y]
      rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hs01]
    exact ⟨hK_om, hK_om.measurableSet, hsubU, hbulk_int, hEq_int.trans hFubini⟩
  have hbulk_nonneg_on : ∀ {q : ℝ × ℝ}, 0 ≤ q.2 → 0 ≤ bulkDens q := fun {q} hq => by
    dsimp only [bulkDens]; positivity
  have hdom_nonneg : ∀ q ∈ bondiDomain D r u₀ a, 0 ≤ bulkDens q := by
    rintro _ ⟨⟨t, v⟩, ht, rfl⟩
    exact hbulk_nonneg_on (hd.2.2.2.2.2.2.1 _ (hDp (mem_deltaP_iff.mpr
      ⟨hu.1.trans ht.1, ht.2.1, ht.2.2.1, ht.2.2.2⟩))).1
  have hBulk_mono : MonotoneOn Bulk (Ico u₀ a) := by
    intro u₁ hu₁ u₂ hu₂ h12
    have h1 := hom_facts u₁ hu₁
    have h2 := hom_facts u₂ hu₂
    rw [← h1.2.2.2.2, ← h2.2.2.2.2]
    refine setIntegral_mono_set h2.2.2.2.1 ?_ (Eventually.of_forall ?_)
    · filter_upwards [ae_restrict_mem h2.2.1] with q hq
      obtain ⟨p, hp, rfl⟩ := hq
      exact hbulk_nonneg_on (hd.2.2.2.2.2.2.1 _ (hDp (mem_deltaP_iff.mpr
        ⟨hu.1.trans hp.1, hp.2.2.1, hp.2.2.2, hp.2.1.trans_lt hu₂.2⟩))).1
    · rintro q ⟨p, hp, rfl⟩
      exact ⟨p, ⟨hp.1, hp.2.1.trans h12, hp.2.2.1, hp.2.2.2⟩, rfl⟩
  set uSeq : ℕ → ℝ := fun n => a - (a - u₀) / (n + 1 : ℝ)
  have huSeq_mem : ∀ n : ℕ, uSeq n ∈ Ico u₀ a := fun n => by
    have hn : (1 : ℝ) ≤ n + 1 := by exact_mod_cast Nat.succ_pos n
    have hau : 0 < a - u₀ := sub_pos.mpr hu.2
    have hdiv : (a - u₀) / (n + 1 : ℝ) ≤ a - u₀ := div_le_self hau.le hn
    have hpos : 0 < (a - u₀) / (n + 1 : ℝ) := div_pos hau (by positivity)
    exact ⟨by dsimp only [uSeq]; linarith, by dsimp only [uSeq]; linarith⟩
  have huSeq_mono : Monotone uSeq := fun m n hmn => by
    dsimp only [uSeq]
    have hau : 0 ≤ a - u₀ := sub_nonneg.mpr hu.2.le
    have hmn' : (m + 1 : ℝ) ≤ n + 1 := by exact_mod_cast Nat.succ_le_succ hmn
    have hdiv : (a - u₀) / (n + 1 : ℝ) ≤ (a - u₀) / (m + 1 : ℝ) :=
      div_le_div_of_nonneg_left hau (by positivity) hmn'
    linarith
  have huSeq_union : (⋃ n : ℕ, truncatedDomain D r u₀ (uSeq n) a) = bondiDomain D r u₀ a := by
    ext q; simp only [mem_iUnion]; constructor
    · rintro ⟨n, p, hp, rfl⟩; exact ⟨p, ⟨hp.1, hp.2.2.1, hp.2.2.2, hp.2.1.trans_lt (huSeq_mem n).2⟩, rfl⟩
    · rintro ⟨⟨t, v⟩, ⟨ht0, htv, hva, hta⟩, rfl⟩
      have hpos : 0 < a - t := sub_pos.mpr hta
      obtain ⟨n, hn⟩ := exists_nat_gt ((a - u₀) / (a - t))
      have hle : (a - u₀) / (n + 1 : ℝ) ≤ a - t := by
        rw [div_le_iff₀ (by positivity)]
        have hn1 : (a - u₀) / (a - t) < n + 1 := hn.trans (by linarith)
        have := (div_lt_iff₀ hpos).1 hn1; nlinarith
      exact ⟨n, (t, v), ⟨ht0, by dsimp only [uSeq]; linarith, htv, hva⟩, rfl⟩
  have hDom_meas : MeasurableSet (bondiDomain D r u₀ a) := by
    rw [← huSeq_union]; exact MeasurableSet.iUnion (fun n => (hom_facts (uSeq n) (huSeq_mem n)).2.1)
  have hDom_subU : bondiDomain D r u₀ a ⊆ U := by
    rintro _ ⟨⟨t, v⟩, ht, rfl⟩
    exact mem_image_of_mem _ (mem_deltaP_iff.mpr ⟨hu.1.trans ht.1, ht.2.1, ht.2.2.1, ht.2.2.2⟩)
  have hDom_ae : ∀ᵐ q ∂(volume.restrict (bondiDomain D r u₀ a)), bulkDens q = Gbulk q := by
    have hmem1 : bondiDomain D r u₀ a ∈ ae (volume.restrict (bondiDomain D r u₀ a)) :=
      ae_restrict_mem hDom_meas
    have hmem2 : {q : ℝ × ℝ | q.2 = 0}ᶜ ∈ ae (volume.restrict (bondiDomain D r u₀ a)) := by
      rw [mem_ae_iff, compl_compl, Measure.restrict_apply' hDom_meas]
      exact measure_mono_null inter_subset_left hnull_zero
    filter_upwards [hmem1, hmem2] with q hq1 hq2
    obtain ⟨⟨t, v⟩, ht, htv⟩ := hq1
    have hr0 : 0 ≤ q.2 := by
      rw [← htv]; exact (hd.2.2.2.2.2.2.1 _ (hDp (mem_deltaP_iff.mpr
        ⟨hu.1.trans ht.1, ht.2.1, ht.2.2.1, ht.2.2.2⟩))).1
    exact hbulk_eq q (hDom_subU ⟨(t, v), ht, htv⟩) (lt_of_le_of_ne hr0 (fun h => hq2 h.symm))
  have hG_aem : AEStronglyMeasurable Gbulk (volume.restrict (bondiDomain D r u₀ a)) :=
    (hGbulkc.mono hDom_subU).aestronglyMeasurable hDom_meas
  have hbulk_aem : AEStronglyMeasurable bulkDens (volume.restrict (bondiDomain D r u₀ a)) :=
    hG_aem.congr (hDom_ae.mono fun _ h => h.symm)
  set fnn : ℝ × ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal (bulkDens q)
  have hOm_mono : Monotone (fun n : ℕ => truncatedDomain D r u₀ (uSeq n) a) := by
    intro m n hmn q ⟨p, hp, hq⟩
    exact ⟨p, ⟨hp.1, hp.2.1.trans (huSeq_mono hmn), hp.2.2.1, hp.2.2.2⟩, hq⟩
  have hlint_sup : (∫⁻ q in bondiDomain D r u₀ a, fnn q) =
      ⨆ n : ℕ, ∫⁻ q in truncatedDomain D r u₀ (uSeq n) a, fnn q := by
    rw [← huSeq_union]; exact setLIntegral_iUnion_of_directed fnn hOm_mono.directed_le
  have hlint_n : ∀ n : ℕ,
      (∫⁻ q in truncatedDomain D r u₀ (uSeq n) a, fnn q) = ENNReal.ofReal (Bulk (uSeq n)) := by
    intro n
    have hf_n := hom_facts (uSeq n) (huSeq_mem n)
    rw [← hf_n.2.2.2.2]
    have hnn_n : 0 ≤ᵐ[volume.restrict (truncatedDomain D r u₀ (uSeq n) a)] bulkDens := by
      filter_upwards [ae_restrict_mem hf_n.2.1] with q ⟨⟨t, v⟩, ht, htv⟩
      exact hbulk_nonneg_on (htv ▸ (hd.2.2.2.2.2.2.1 _ (hDp (mem_deltaP_iff.mpr
        ⟨hu.1.trans ht.1, ht.2.2.1, ht.2.2.2, ht.2.1.trans_lt (huSeq_mem n).2⟩))).1)
    exact (ofReal_integral_eq_lintegral_ofReal hf_n.2.2.2.1 hnn_n).symm
  have hlint_le : (∫⁻ q in bondiDomain D r u₀ a, fnn q) ≤
      ENNReal.ofReal ((18 / 1000 : ℝ) * A ^ 2) := by
    rw [hlint_sup]; refine iSup_le (fun n => ?_)
    rw [hlint_n n]; exact ENNReal.ofReal_le_ofReal (hcl.2 (uSeq n) (huSeq_mem n)).2.1
  have hDom_nn : 0 ≤ᵐ[volume.restrict (bondiDomain D r u₀ a)] bulkDens := by
    filter_upwards [ae_restrict_mem hDom_meas] with q hq; exact hdom_nonneg q hq
  have hfin_int : HasFiniteIntegral bulkDens (volume.restrict (bondiDomain D r u₀ a)) := by
    change (∫⁻ q in bondiDomain D r u₀ a, ‖bulkDens q‖ₑ) < ⊤
    have he_eq : (∫⁻ q in bondiDomain D r u₀ a, ‖bulkDens q‖ₑ) =
        ∫⁻ q in bondiDomain D r u₀ a, fnn q := by
      refine lintegral_congr_ae ?_
      filter_upwards [hDom_nn] with q hq
      rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg hq]
    rw [he_eq]; exact hlint_le.trans_lt ENNReal.ofReal_lt_top
  have hbulk_dom_int : IntegrableOn bulkDens (bondiDomain D r u₀ a) volume := ⟨hbulk_aem, hfin_int⟩
  have hDom_ofReal : ENNReal.ofReal (∫ q in bondiDomain D r u₀ a, bulkDens q) =
      ∫⁻ q in bondiDomain D r u₀ a, fnn q :=
    ofReal_integral_eq_lintegral_ofReal hbulk_dom_int hDom_nn
  have hDom_int_nn : 0 ≤ ∫ q in bondiDomain D r u₀ a, bulkDens q :=
    setIntegral_nonneg hDom_meas (fun q hq => hdom_nonneg q hq)
  have hDom_le : ∫ q in bondiDomain D r u₀ a, bulkDens q ≤ (18 / 1000 : ℝ) * A ^ 2 := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), hDom_ofReal]; exact hlint_le
  have hseq_lim : Tendsto (fun n : ℕ => Bulk (uSeq n)) atTop
      (𝓝 (∫ q in bondiDomain D r u₀ a, bulkDens q)) := by
    have hmono_lint : Monotone (fun n : ℕ => ∫⁻ q in truncatedDomain D r u₀ (uSeq n) a, fnn q) :=
      fun m n hmn => lintegral_mono_set (hOm_mono hmn)
    have ht_enn : Tendsto (fun n : ℕ => ∫⁻ q in truncatedDomain D r u₀ (uSeq n) a, fnn q) atTop
        (𝓝 (∫⁻ q in bondiDomain D r u₀ a, fnn q)) := by
      rw [hlint_sup]; exact tendsto_atTop_iSup hmono_lint
    have ht_real := (ENNReal.tendsto_toReal (hDom_ofReal ▸ ENNReal.ofReal_ne_top)).comp ht_enn
    rw [← hDom_ofReal, ENNReal.toReal_ofReal hDom_int_nn] at ht_real
    refine ht_real.congr (fun n => ?_)
    dsimp only [Function.comp_def]
    rw [hlint_n n, ENNReal.toReal_ofReal ?_]
    rw [← (hom_facts (uSeq n) (huSeq_mem n)).2.2.2.2]
    exact setIntegral_nonneg (hom_facts (uSeq n) (huSeq_mem n)).2.1 (fun q hq =>
      hdom_nonneg q (huSeq_union ▸ mem_iUnion.2 ⟨n, hq⟩))
  have hBulk_le_dom : ∀ u₁ ∈ Ico u₀ a, Bulk u₁ ≤ ∫ q in bondiDomain D r u₀ a, bulkDens q := by
    intro u₁ hu₁
    rw [← (hom_facts u₁ hu₁).2.2.2.2]
    refine setIntegral_mono_set hbulk_dom_int hDom_nn (Eventually.of_forall ?_)
    rintro q ⟨p, hp, rfl⟩; exact ⟨p, ⟨hp.1, hp.2.2.1, hp.2.2.2, hp.2.1.trans_lt hu₁.2⟩, rfl⟩
  have hBulk_tendsto : Tendsto Bulk (𝓝[<] a) (𝓝 (∫ q in bondiDomain D r u₀ a, bulkDens q)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    rw [Metric.tendsto_nhds] at hseq_lim
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hseq_lim ε hε)
    have hN_dist := hN N le_rfl
    rw [Real.dist_eq, abs_lt] at hN_dist
    have huN : uSeq N ∈ Ico u₀ a := huSeq_mem N
    refine mem_nhdsLT_iff_exists_Ioo_subset.2 ⟨uSeq N, huN.2, fun u₁ hu₁ => ?_⟩
    have hu₁_mem : u₁ ∈ Ico u₀ a := ⟨huN.1.trans hu₁.1.le, hu₁.2⟩
    have hlow : Bulk (uSeq N) ≤ Bulk u₁ := hBulk_mono huN hu₁_mem hu₁.1.le
    have hhigh : Bulk u₁ ≤ ∫ q in bondiDomain D r u₀ a, bulkDens q := hBulk_le_dom u₁ hu₁_mem
    dsimp only [mem_ofPred_eq]; rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
  have hS_sup : sSup (S '' Ico u₀ a) ≤ (11 / 10000 : ℝ) * A ^ 2 := by
    refine csSup_le ⟨S u₀, u₀, ⟨le_rfl, hu.2⟩, rfl⟩ ?_
    rintro _ ⟨u₁, hu₁, rfl⟩; exact (hcl.2 u₁ hu₁).1
  have hSum_le : sSup (S '' Ico u₀ a) + ∫ q in bondiDomain D r u₀ a, bulkDens q ≤ A ^ 2 / 5 := by
    have hA2 : 0 ≤ A ^ 2 := sq_nonneg A; linarith
  have hpt_dom : ∀ q ∈ bondiDomain D r u₀ a,
      |q.2 * X q| ≤ (34 / 1000 : ℝ) * A ∧ |q.2 * X q| ≤ A / 2 := by
    rintro q ⟨⟨t, v⟩, ⟨ht0, htv, hva, hta⟩, rfl⟩
    have ht0' : t ∈ Ico 0 a := ⟨hu.1.trans ht0, hta⟩
    have hry : r (t, v) ∈ Icc 0 (r (t, a)) :=
      ⟨slice_radius_nonneg hd hΛ hDp hv hu ⟨ht0, hta.le⟩ hta ⟨htv, hva⟩,
        (radius_slice_strictMono hd hDp hv ht0').monotoneOn ⟨htv, hva⟩ ⟨hta.le, le_rfl⟩ hva⟩
    have hpt := (hcl.2 t ⟨ht0, hta⟩).2.2.2.2 (r (t, v)) hry
    exact ⟨hpt.2.1.trans hpt.2.2.1, hpt.2.1.trans (hpt.2.2.1.trans hpt.2.2.2)⟩
  exact ⟨hBulk_mono, hbulk_dom_int, hBulk_tendsto, hDom_le, hS_sup, hSum_le, hpt_dom⟩

end BootstrapClosureAndMonotone

section RootTheorems

open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290 Ms237

/-- Graph node `MG-H1#bootstrap` (Steps 5, 7, 8),
development form: under `(S1)` at `u₀ ∈ [0, a)`, initial `A`-bound at `u₀`, `C³` data `φd`,
and the `MG-GEOM` / `MG-DOMAIN` / `MG-S7-REG` setting (`Δ_p(a) ⊆ D`, `∂_v r > 0` on `Δ_p(a)`,
`a ≤ 2 ρ₀`, `𝔪(φ_d, ρ₀) < 1`, `δ = 1 - 𝔪(φ_d, ρ₀)`):
1. The bootstrap set `𝔅` of times `u₁ ∈ [u₀, a)` with `|rX| ≤ A` on `𝒟(u₁, r_*)` equals `[u₀, a)`.
2. For every `u₁ ∈ [u₀, a)`: `S(u₁) ≤ 0.0011 A²`, `Bulk(u₁) ≤ 0.018 A²`,
   `√(S(u₁)) ≤ 0.034 A`, `S(u₁) + Bulk(u₁) ≤ A² / 5`, and at every `y ∈ [0, r(u₁, a)]`,
   `|y X(u_B(u₁), y)| = |ψ(u_B(u₁), y)| / √y` (for `y > 0`) `≤ √(S(u₁)) ≤ 0.034 A ≤ A / 2`.
3. Monotone convergence as `u₁ ↑ a`: `Bulk` is monotone on `[u₀, a)`, `bulkDens` is
   integrable on `bondiDomain D r u₀ a`, `Bulk(u₁) → Bulk(𝒟(u₀))` as `u₁ ↑ a`,
   `Bulk(𝒟(u₀)) ≤ 0.018 A²`, `sup (u ∈ [u₀, a)) S(u) ≤ 0.0011 A²`,
   `sup (u ∈ [u₀, a)) S(u) + Bulk(𝒟(u₀)) ≤ A² / 5`, and `|rX| ≤ 0.034 A ≤ A / 2`
   throughout `𝒟(u₀)`. -/
theorem mgH1Bootstrap_dev {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a ρ₀ : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ) (hf : ContDiffOn ℝ 3 φd (Icc 0 R))
    (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) (ha2 : a ≤ 2 * ρ₀)
    {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a)
    {δ : ℝ} (hδ : δ = 1 - Elem.dataMass Λ R φd ρ₀)
    (hS1 : r (u₀, a) ≤ δ ^ 3 / (2000 * (1 + |Λ|)))
    {A : ℝ} (hA : 0 < A)
    (hinit : sSup ((fun y => bondiX D r φ a (uB D r u₀, y) ^ 2) '' Icc 0 (r (u₀, a))) +
        ∫ y in (0 : ℝ)..r (u₀, a), partialV (bondiImage D r a) (bondiPsi D r φ a) (uB D r u₀, y) ^ 2 ≤
      A ^ 2 / 1000) :
    let U := bondiImage D r a
    let ps := bondiPsi D r φ a
    let X := bondiX D r φ a
    let B : Set ℝ := {u₁ ∈ Ico u₀ a | ∀ q ∈ truncatedDomain D r u₀ u₁ a, |q.2 * X q| ≤ A}
    let S : ℝ → ℝ := fun u => ∫ y in (0 : ℝ)..r (u, a), partialV U ps (uB D r u, y) ^ 2
    let bulkDens : ℝ × ℝ → ℝ := fun q => partialV U ps q ^ 2 / q.2 + ps q ^ 2 / q.2 ^ 3
    let Bulk : ℝ → ℝ := fun u =>
      ∫ s in (uB D r u₀)..(uB D r u),
        ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s (r (u₀, a)), bulkDens (s, y)
    B = Ico u₀ a ∧
    (∀ u₁ ∈ Ico u₀ a,
      S u₁ ≤ (11 / 10000 : ℝ) * A ^ 2 ∧
      Bulk u₁ ≤ (18 / 1000 : ℝ) * A ^ 2 ∧
      Real.sqrt (S u₁) ≤ (34 / 1000 : ℝ) * A ∧
      S u₁ + Bulk u₁ ≤ A ^ 2 / 5 ∧
      ∀ y ∈ Icc 0 (r (u₁, a)),
        (0 < y → |y * X (uB D r u₁, y)| = |ps (uB D r u₁, y)| / Real.sqrt y) ∧
        |y * X (uB D r u₁, y)| ≤ Real.sqrt (S u₁) ∧
        Real.sqrt (S u₁) ≤ (34 / 1000 : ℝ) * A ∧
        (34 / 1000 : ℝ) * A ≤ A / 2) ∧
    (MonotoneOn Bulk (Ico u₀ a) ∧
    IntegrableOn bulkDens (bondiDomain D r u₀ a) volume ∧
    Tendsto Bulk (𝓝[<] a) (𝓝 (∫ q in bondiDomain D r u₀ a, bulkDens q)) ∧
    ∫ q in bondiDomain D r u₀ a, bulkDens q ≤ (18 / 1000 : ℝ) * A ^ 2 ∧
    sSup (S '' Ico u₀ a) ≤ (11 / 10000 : ℝ) * A ^ 2 ∧
    sSup (S '' Ico u₀ a) + ∫ q in bondiDomain D r u₀ a, bulkDens q ≤ A ^ 2 / 5 ∧
    ∀ q ∈ bondiDomain D r u₀ a,
      |q.2 * X q| ≤ (34 / 1000 : ℝ) * A ∧ |q.2 * X q| ≤ A / 2) :=
  ⟨(mgH1Bootstrap_closure_dev hΛ hρ₀ hm hd hf hDp hv ha2 hu hδ hS1 hA hinit).1,
   (mgH1Bootstrap_closure_dev hΛ hρ₀ hm hd hf hDp hv ha2 hu hδ hS1 hA hinit).2,
   mgH1Bootstrap_monotone_dev hΛ hρ₀ hm hd hf hDp hv ha2 hu hδ hS1 hA hinit⟩

/-- Graph node `MG-H1#bootstrap` (Steps 5, 7, 8; WCC2
l.1079-1081, l.1119-1123, l.1139-1143): in the `MG-CENTRE-REDUCTION` / `MG-SHRINK-1` /
`MG-S7-REG` setting (`D` maximal, `Λ < 0`, `C³` data `φd`, `ρ₀ ∈ (0, R]`, `𝔪(φ_d, ρ₀) < 1`,
`u* = a`, `δ = 1 - 𝔪(φ_d, ρ₀)`, `u₀ ∈ [0, u*)` satisfying `(S1)`, `A > 0` with initial
`sup X² + S(u₀) ≤ A²/1000`):
1. The bootstrap set `𝔅` of times `u₁ ∈ [u₀, u*)` with `|rX| ≤ A` on `𝒟(u₁, r_*)` equals `[u₀, u*)`.
2. For every `u₁ ∈ [u₀, u*)`: `S(u₁) ≤ 0.0011 A²`, `Bulk(u₁) ≤ 0.018 A²`,
   `√(S(u₁)) ≤ 0.034 A`, `S(u₁) + Bulk(u₁) ≤ A² / 5`, and at every `y ∈ [0, r(u₁, u*)]`,
   `|y X(u_B(u₁), y)| = |ψ(u_B(u₁), y)| / √y` (for `y > 0`) `≤ √(S(u₁)) ≤ 0.034 A ≤ A / 2`.
3. Monotone convergence as `u₁ ↑ u*`: `Bulk` is monotone on `[u₀, u*)`, `bulkDens` is
   integrable on `bondiDomain D r u₀ u*`, `Bulk(u₁) → Bulk(𝒟(u₀))` as `u₁ ↑ u*`,
   `Bulk(𝒟(u₀)) ≤ 0.018 A²`, `sup (u ∈ [u₀, u*)) S(u) ≤ 0.0011 A²`,
   `sup (u ∈ [u₀, u*)) S(u) + Bulk(𝒟(u₀)) ≤ A² / 5`, and `|rX| ≤ 0.034 A ≤ A / 2`
   throughout `𝒟(u₀)`. -/
theorem mgH1Bootstrap {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hmax : IsMaximalDevelopment k Λ R φd D Ω r φ) (hΛ : Λ < 0)
    (hf : ContDiffOn ℝ 3 φd (Icc 0 R))
    {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    {a vp : ℝ}
    (haFirst : IsLeast {u | ∃ v, (u, v) ∈ (domainOfDependence R \ D) ∩
      {q : ℝ × ℝ | q.2 ≤ 2 * ρ₀}} a)
    (hvFirst : IsLeast {v | (a, v) ∈ (domainOfDependence R \ D) ∩
      {q : ℝ × ℝ | q.2 ≤ 2 * ρ₀}} vp)
    {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a)
    {δ : ℝ} (hδ : δ = 1 - Elem.dataMass Λ R φd ρ₀)
    (hS1 : r (u₀, a) ≤ δ ^ 3 / (2000 * (1 + |Λ|)))
    {A : ℝ} (hA : 0 < A)
    (hinit : sSup ((fun y => bondiX D r φ a (uB D r u₀, y) ^ 2) '' Icc 0 (r (u₀, a))) +
        ∫ y in (0 : ℝ)..r (u₀, a), partialV (bondiImage D r a) (bondiPsi D r φ a) (uB D r u₀, y) ^ 2 ≤
      A ^ 2 / 1000) :
    let hd := hmax.1
    let hcentre := Fs224.mgCentreReduction hmax hΛ hρ₀ hm haFirst hvFirst
    let hDp : deltaP a ⊆ D := fun _ hq => (hcentre.2.2.2.1 hq).1
    let hv : ∀ q ∈ deltaP a, 0 < partialV D r q := fun q hq =>
      ((Mg155.mgReg_regularRegion hΛ hd hρ₀ hm).2.2 q
        (hcentre.2.2.2.1 hq).1 (hcentre.2.2.2.1 hq).2).1
    let U := bondiImage D r a
    let ps := bondiPsi D r φ a
    let X := bondiX D r φ a
    let B : Set ℝ := {u₁ ∈ Ico u₀ a | ∀ q ∈ truncatedDomain D r u₀ u₁ a, |q.2 * X q| ≤ A}
    let S : ℝ → ℝ := fun u => ∫ y in (0 : ℝ)..r (u, a), partialV U ps (uB D r u, y) ^ 2
    let bulkDens : ℝ × ℝ → ℝ := fun q => partialV U ps q ^ 2 / q.2 + ps q ^ 2 / q.2 ^ 3
    let Bulk : ℝ → ℝ := fun u =>
      ∫ s in (uB D r u₀)..(uB D r u),
        ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s (r (u₀, a)), bulkDens (s, y)
    B = Ico u₀ a ∧
    (∀ u₁ ∈ Ico u₀ a,
      S u₁ ≤ (11 / 10000 : ℝ) * A ^ 2 ∧
      Bulk u₁ ≤ (18 / 1000 : ℝ) * A ^ 2 ∧
      Real.sqrt (S u₁) ≤ (34 / 1000 : ℝ) * A ∧
      S u₁ + Bulk u₁ ≤ A ^ 2 / 5 ∧
      ∀ y ∈ Icc 0 (r (u₁, a)),
        (0 < y → |y * X (uB D r u₁, y)| = |ps (uB D r u₁, y)| / Real.sqrt y) ∧
        |y * X (uB D r u₁, y)| ≤ Real.sqrt (S u₁) ∧
        Real.sqrt (S u₁) ≤ (34 / 1000 : ℝ) * A ∧
        (34 / 1000 : ℝ) * A ≤ A / 2) ∧
    (MonotoneOn Bulk (Ico u₀ a) ∧
    IntegrableOn bulkDens (bondiDomain D r u₀ a) volume ∧
    Tendsto Bulk (𝓝[<] a) (𝓝 (∫ q in bondiDomain D r u₀ a, bulkDens q)) ∧
    ∫ q in bondiDomain D r u₀ a, bulkDens q ≤ (18 / 1000 : ℝ) * A ^ 2 ∧
    sSup (S '' Ico u₀ a) ≤ (11 / 10000 : ℝ) * A ^ 2 ∧
    sSup (S '' Ico u₀ a) + ∫ q in bondiDomain D r u₀ a, bulkDens q ≤ A ^ 2 / 5 ∧
    ∀ q ∈ bondiDomain D r u₀ a,
      |q.2 * X q| ≤ (34 / 1000 : ℝ) * A ∧ |q.2 * X q| ≤ A / 2) := by
  intro hd hcentre hDp hv
  exact mgH1Bootstrap_dev hΛ hd hf hρ₀ hm hDp hv hcentre.2.2.2.2.1 hu hδ hS1 hA hinit

end RootTheorems

end CriticalCollapse.Mgh1b296

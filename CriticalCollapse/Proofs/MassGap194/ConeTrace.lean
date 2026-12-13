module

public import CriticalCollapse.Proofs.MassGap194.DataCone
public import CriticalCollapse.Proofs.MassGap194.GeomLine
public import CriticalCollapse.Proofs.Gt06b.GT06
public import CriticalCollapse.Proofs.LocPos.DataMass

@[expose] public section

namespace CriticalCollapse.MassGap194

open Set Mg155 Cont180 MeasureTheory Filter Topology

/-- A primitive of a `C¹` function on `[0,L]` is `C²` on `[0,L]`. -/
lemma primitive_contDiffOn_two {L : ℝ} (hL : 0 < L) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (Icc 0 L)) :
    ContDiffOn ℝ 2 (fun s => ∫ t in (0 : ℝ)..s, g t) (Icc 0 L) := by
  set c : ℝ → ℝ := fun x => max 0 (min x L)
  have hcm : ∀ x, c x ∈ Icc 0 L := fun x =>
    ⟨le_max_left _ _, max_le hL.le (min_le_right _ _)⟩
  have hcid : ∀ x ∈ Icc 0 L, c x = x := fun x hx => by
    simp only [c, min_eq_left hx.2, max_eq_right hx.1]
  set gt : ℝ → ℝ := fun x => g (c x)
  have hgt : Continuous gt :=
    hg.continuousOn.comp_continuous (continuous_const.max (continuous_id.min continuous_const)) hcm
  have hP : ∀ s, HasDerivAt (fun s => ∫ t in (0 : ℝ)..s, gt t) (gt s) s := fun s =>
    (hgt.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hEq : EqOn (fun s => ∫ t in (0 : ℝ)..s, g t) (fun s => ∫ t in (0 : ℝ)..s, gt t)
      (Icc 0 L) := fun s hs => by
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [uIcc_of_le hs.1] at ht
    simp only [gt, hcid t ⟨ht.1, ht.2.trans hs.2⟩]
  have hU := uniqueDiffOn_Icc hL
  have h2 : ContDiffOn ℝ (1 + 1) (fun s => ∫ t in (0 : ℝ)..s, g t) (Icc 0 L) := by
    rw [contDiffOn_succ_iff_derivWithin hU]
    refine ⟨fun s hs => ((hP s).differentiableAt.differentiableWithinAt).congr hEq (hEq hs),
      by simp, ?_⟩
    refine hg.congr (fun s hs => ?_)
    rw [derivWithin_congr hEq (hEq hs), (hP s).hasDerivWithinAt.derivWithin (hU s hs)]
    simp only [gt, hcid s hs]
  exact h2

section Cone

variable {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ} {a : ℝ}
variable (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ) (ha : 0 < a)
  (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q)
include hΛ h ha hDp hv

omit hΛ hv in
lemma a_le_two_R : a ≤ 2 * R := by
  have hp : ((0 : ℝ), a) ∈ deltaP a := mem_deltaP_iff.2 ⟨le_rfl, ha.le, le_rfl, ha⟩
  exact (h.2.1 (hDp hp)).2.2

/-- (MG-DATA-MASS, GT-06): on the data cone `u_B = 0`, for `0 ≤ s ≤ a/2`,
`(0,s)` is a Bondi point, `X(0,s) = φ_d'(s)` and
`γ̄(0,s) = 1 + 2|Λ| ∫₀ˢ Ω_d²(t) t dt`. -/
lemma cone_values {s : ℝ} (hs : s ∈ Icc 0 (a / 2)) :
    ((0 : ℝ), s) ∈ bondiImage D r a ∧
    bondiX D r φ a (0, s) = derivWithin φd (Icc 0 R) s ∧
    bondiGamBar D r a (0, s) =
      1 + 2 * |Λ| * ∫ t in (0 : ℝ)..s, Elem.dataOmega2 R φd t * t := by
  obtain ⟨hSU, hs', hinj, hΨ, hcd, hcv, hAS⟩ := bondi_ctx hΛ h ha hDp hv
  have hsolD := h.2.2.2.2.2.1
  have haR := a_le_two_R h ha hDp
  have hp : ((0 : ℝ), 2 * s) ∈ deltaP a :=
    mem_deltaP_iff.2 ⟨le_rfl, by linarith [hs.1], by linarith [hs.2], ha⟩
  have hv2 : 2 * s ∈ Icc 0 (2 * R) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hr : r (0, 2 * s) = s := by
    have := (h.2.2.2.2.2.2.2.2 (0, 2 * s) ⟨rfl, hv2.1, hv2.2⟩).1
    rw [this]; ring
  have huB : uB D r 0 = 0 := by simp [uB]
  have hΦ : chartMap (uB D r) r (0, 2 * s) = (0, s) := by
    simp only [chartMap, huB, hr]
  have hmem : ((0 : ℝ), s) ∈ bondiImage D r a := hΦ ▸ mem_image_of_mem _ hp
  have hφV : partialV (deltaP a) φ (0, 2 * s) = partialV D φ (0, 2 * s) :=
    Model2.partialV_subset hDp hSU hp (dn_dφ hsolD (hDp hp))
  have hX := val_X (φ := φ) hΛ h ha hDp hv hp
  have hgb := val_gb (φ := φ) hΛ h ha hDp hv hp
  rw [hΦ] at hX hgb
  refine ⟨hmem, ?_, ?_⟩
  · rw [hX, hφV, (hAS _ hp).1, Gt06b.gt06_coneScalarDerivative h hv2,
      Gt06b.gt06_coneRadiusDerivative h hv2]
    rw [show 2 * s / 2 = s by ring]
    ring
  · rw [hgb, (hAS _ hp).2.1, LocPos.mgDataMass_conePartialU hΛ h hv2]
    have hc : bondiC D r (0, 2 * s) = 1 := by
      simp only [bondiC]
      rw [Gt06b.gt06_coneRadiusDerivative h ⟨le_rfl, by linarith [h.1]⟩]
      norm_num
    rw [hc, show 2 * s / 2 = s by ring]
    ring

end Cone

end CriticalCollapse.MassGap194

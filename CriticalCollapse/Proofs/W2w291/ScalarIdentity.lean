module

public import CriticalCollapse.Proofs.Mgp282.ScalarIdentity

@[expose] public section

namespace CriticalCollapse.W2w291

open Set BondiS210 Mg155 Cont180 Mgp282 Gt36P.Chart

/-- The complement of the centre line `Γ = {u = v}` is open in `ℝ × ℝ`. -/
lemma isOpen_compl_centerLine : IsOpen (centerLineᶜ) :=
  (isClosed_eq continuous_fst continuous_snd).isOpen_compl

/-- Graph node `W2:identity-for-psi`: in any development `D`, the positive-radius
subset `D \ centerLine` inherits unique within-domain derivatives directly from
`IsDevelopment` (no extra `UniqueDiffOn` hypothesis needed). -/
lemma uniqueDiffOn_diff_centerLine {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (h : IsDevelopment k Λ R φd D Ω2 r φ) :
    UniqueDiffOn ℝ (D \ centerLine) :=
  h.2.2.2.2.2.1.2.1.inter isOpen_compl_centerLine

/-- Graph node `W2:identity-for-psi`: in any development `D`, the positive-radius
locus `{p ∈ D | 0 < r p}` equals `D \ centerLine`. -/
lemma posRadius_eq_diff_centerLine {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (h : IsDevelopment k Λ R φd D Ω2 r φ) :
    {p ∈ D | 0 < r p} = D \ centerLine := by
  ext p
  constructor
  · rintro ⟨hp, hr⟩
    exact ⟨hp, fun hpc => hr.ne' ((h.2.2.2.2.2.2.1 p hp).2.mpr hpc)⟩
  · rintro ⟨hp, hpc⟩
    have hr := h.2.2.2.2.2.2.1 p hp
    exact ⟨hp, lt_of_le_of_ne hr.1 (fun h0 => hpc (hr.2.mp h0.symm))⟩

/-- Graph node `W2:identity-for-psi` (WCC2 identity for psi, L1058-L1063,
proof `L1064-L1075`):
on the full positive-radius Bondi domain `U := bondiImage D r (D \ centerLine)`
corresponding to every source point with `r > 0` in `D`, `ψ = r^(3/2) ∂_r φ`
satisfies the classical energy identity and its geometric potential identity.
Nondegeneracy (`UniqueDiffOn ℝ (D \ centerLine)`) and pastness are derived
directly from `IsDevelopment`. -/
theorem w2IdentityForPsi {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ)
    (hf : ContDiffOn ℝ 3 φd (Icc 0 R)) (hv : ∀ q ∈ D, 0 < partialV D r q) :
    let U := bondiImage D r (D \ centerLine)
    let X := bondiX D r φ (D \ centerLine)
    let gb := bondiGamBar D r (D \ centerLine)
    let gam := bondiGam D Ω2 r (D \ centerLine)
    let ps := scalarPsi X
    ∀ q ∈ U,
      ((partialU U (fun t => partialV U ps t ^ 2) q -
        gb q / 2 * partialV U (fun t => partialV U ps t ^ 2) q) +
        gb q / q.2 * partialV U ps q ^ 2 -
        3 * gb q / (8 * q.2 ^ 2) * partialV U (fun t => ps t ^ 2) q -
        2 * partialV U gb q * partialV U ps q ^ 2 +
        ps q * partialV U ps q * (partialV U gb q / q.2 - partialV U (partialV U gb) q) = 0) ∧
      (partialV U gb q / q.2 - partialV U (partialV U gb) q = -|Λ| * gam q * ps q ^ 2 / q.2) :=
  Mgp282.w2IdentityForPsi hΛ h hf Subset.rfl h.2.2.2.1 hv (uniqueDiffOn_diff_centerLine h)

/-- Graph node `W2:identity-for-psi` (`wcc.tex#identity-for-psi@L1058-L1063`): source-point form quantifying explicitly over
every `p ∈ D` with `0 < r p` in the positive-radius Bondi domain
`U = bondiImage D r {p ∈ D | 0 < r p}`. -/
theorem w2IdentityForPsi_source {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ)
    (hf : ContDiffOn ℝ 3 φd (Icc 0 R)) (hv : ∀ q ∈ D, 0 < partialV D r q) :
    let S := {p ∈ D | 0 < r p}
    let U := bondiImage D r S
    let X := bondiX D r φ S
    let gb := bondiGamBar D r S
    let gam := bondiGam D Ω2 r S
    let ps := scalarPsi X
    ∀ p ∈ D, 0 < r p →
      let q := chartMap (uB D r) r p
      q ∈ U ∧
      ((partialU U (fun t => partialV U ps t ^ 2) q -
        gb q / 2 * partialV U (fun t => partialV U ps t ^ 2) q) +
        gb q / q.2 * partialV U ps q ^ 2 -
        3 * gb q / (8 * q.2 ^ 2) * partialV U (fun t => ps t ^ 2) q -
        2 * partialV U gb q * partialV U ps q ^ 2 +
        ps q * partialV U ps q * (partialV U gb q / q.2 - partialV U (partialV U gb) q) = 0) ∧
      (partialV U gb q / q.2 - partialV U (partialV U gb) q = -|Λ| * gam q * ps q ^ 2 / q.2) := by
  dsimp only
  have hEq : {p ∈ D | 0 < r p} = D \ centerLine := posRadius_eq_diff_centerLine h
  have hmain := w2IdentityForPsi hΛ h hf hv
  intro p hp hr
  have hpS : p ∈ {p ∈ D | 0 < r p} := ⟨hp, hr⟩
  have hqU : chartMap (uB D r) r p ∈ bondiImage D r {p ∈ D | 0 < r p} :=
    mem_image_of_mem _ hpS
  rw [hEq] at hqU ⊢
  exact ⟨hqU, hmain (chartMap (uB D r) r p) hqU⟩

/-- Graph node `W2:identity-for-psi`: for `Λ < 0`, the positive Bondi region
`{p ∈ D | 0 < partialV D r p}` is past-closed in `domainOfDependence R`,
by `∂_u ∂_v r ≤ 0` (`gt08_radiusMixedEquation`) along `v = const` and
Raychaudhuri monotonicity (`gt36_positiveRegion_sections`) along `u = const`. -/
lemma positiveBondiRegion_isPast {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ) :
    ∀ p ∈ positiveBondiRegion D r, ∀ q ∈ domainOfDependence R,
      q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ positiveBondiRegion D r := by
  rintro ⟨u, v⟩ ⟨hpD, hpv⟩ ⟨u', v'⟩ hqT hu' hv'
  have hqD : (u', v') ∈ D := h.2.2.2.1 (u, v) hpD (u', v') hqT hu' hv'
  have hpT := h.2.1 hpD
  have huvD : (u', v) ∈ D :=
    h.2.2.2.1 (u, v) hpD (u', v) ⟨hqT.1, hqT.2.1.trans hv', hpT.2.2⟩ hu' le_rfl
  have hdiagD : (u', u') ∈ D :=
    h.2.2.2.1 (u', v') hqD (u', u') ⟨hqT.1, le_rfl, hqT.2.1.trans hqT.2.2⟩ le_rfl hqT.2.1
  have hs := h.2.2.2.2.2.1
  have hr2 : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by
    have hk := hs.1; norm_cast at hk ⊢; omega)
  have hdv1 : ContDiffOn ℝ 1 (partialV D r) D :=
    DoubleNull.contDiffOn_partialV (n := 1) hr2 hs.2.1
  have hseg : ∀ s ∈ uIcc u' u, (s, v) ∈ D := by
    intro s hsI
    rw [uIcc_of_le hu'] at hsI
    exact h.2.2.2.1 (u, v) hpD (s, v)
      ⟨hqT.1.trans hsI.1, (hsI.2.trans hpT.2.1), hpT.2.2⟩ hsI.2 le_rfl
  have hftc := Energy2.integral_partialU_segment hs.2.1 hdv1 hseg
  have hInt : ∫ s in u'..u, partialU D (partialV D r) (s, v) ≤ 0 := by
    have hneg : 0 ≤ ∫ s in u'..u, -partialU D (partialV D r) (s, v) := by
      apply intervalIntegral.integral_nonneg hu'
      intro s hsI
      have hq := hseg s (by rw [uIcc_of_le hu']; exact hsI)
      linarith [(BpMon4.gt08_radiusMixedEquation h hΛ hq).2.1]
    rw [intervalIntegral.integral_neg] at hneg
    linarith
  have huv_pos : 0 < partialV D r (u', v) := by
    rw [hftc] at hInt
    linarith
  have hdiag_pos : 0 < partialV D r (u', u') :=
    (BpMon4.gt08_diagonalLowerBound h hΛ hdiagD hdiagD).2
  exact (gt36_positiveRegion_sections h u').out ⟨hdiagD, hdiag_pos⟩ ⟨huvD, huv_pos⟩
    ⟨hqT.2.1, hv'⟩

/-- Graph node `W2:identity-for-psi`: the off-centre positive Bondi region
`positiveBondiRegion D r \ centerLine` inherits unique within-domain derivatives
directly from `IsDevelopment`. -/
lemma positiveBondiRegion_uniqueDiffOn_diff_centerLine {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (h : IsDevelopment k Λ R φd D Ω2 r φ) :
    UniqueDiffOn ℝ (positiveBondiRegion D r \ centerLine) :=
  (gt36_positiveRegion_relOpen h.2.2.2.2.2.1 h.2.2.1).2.inter isOpen_compl_centerLine

/-- Graph node `W2:identity-for-psi` (`wcc.tex#identity-for-psi@L1058-L1063`): unconditional version on the full
off-centre positive Bondi region `positiveBondiRegion D r \ centerLine` of any
`C^k` development of `C^3` data, without assuming `∂_v r > 0` on all of `D`. -/
theorem w2IdentityForPsi_positiveBondiRegion {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ)
    (hf : ContDiffOn ℝ 3 φd (Icc 0 R)) :
    let P := positiveBondiRegion D r
    let U := bondiImage D r (P \ centerLine)
    let X := bondiX D r φ (P \ centerLine)
    let gb := bondiGamBar D r (P \ centerLine)
    let gam := bondiGam D Ω2 r (P \ centerLine)
    let ps := scalarPsi X
    ∀ q ∈ U,
      ((partialU U (fun t => partialV U ps t ^ 2) q -
        gb q / 2 * partialV U (fun t => partialV U ps t ^ 2) q) +
        gb q / q.2 * partialV U ps q ^ 2 -
        3 * gb q / (8 * q.2 ^ 2) * partialV U (fun t => ps t ^ 2) q -
        2 * partialV U gb q * partialV U ps q ^ 2 +
        ps q * partialV U ps q * (partialV U gb q / q.2 - partialV U (partialV U gb) q) = 0) ∧
      (partialV U gb q / q.2 - partialV U (partialV U gb) q = -|Λ| * gam q * ps q ^ 2 / q.2) :=
  Mgp282.w2IdentityForPsi hΛ h hf (fun _ hq => hq.1) (positiveBondiRegion_isPast hΛ h)
    (fun _ hq => hq.2) (positiveBondiRegion_uniqueDiffOn_diff_centerLine h)

end CriticalCollapse.W2w291

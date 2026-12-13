module

public import CriticalCollapse.Proofs.Mgi284.WeightedRadial
public import CriticalCollapse.Proofs.Mgi284.Algebra
public import CriticalCollapse.Proofs.Mgp282.H1Slice

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set MeasureTheory Mg155 Cont180 Mgv242 Mgp282

/-- Graph node `MG-H1-IMP#weighted-energy`:
the actual Bondi fields satisfy weighted Hardy, exact radial integration by parts,
and coercivity on every positive radial slice. All regularity, centre behaviour,
and density integrability follow from the development; no energy premise is added. -/
theorem mgH1Imp_hardyIbp_slice {k : ℕ} {Λ R ρ : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a ρ₀ t b : ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω r φ)
    (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    (ha : 0 < a) (ha2 : a ≤ 2 * ρ₀)
    (hDp : deltaP a ⊆ D) (hv : ∀ p ∈ deltaP a, 0 < partialV D r p)
    (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (ht : t ∈ Ico 0 a) (hb : b ∈ Ioc 0 (r (t, a))) :
    let U := bondiImage D r a
    let gb := bondiGamBar D r a
    let ps := bondiPsi D r φ a
    let s := uB D r t
    let B := b ^ (-ρ) * (gb (s,b) * ps (s,b) ^ 2 / b ^ 2)
    let P := fun y => y ^ (-ρ) * (gb (s,y) * partialV U ps (s,y) ^ 2 / y)
    let Q := fun y => y ^ (-ρ) * (gb (s,y) * ps (s,y) ^ 2 / y ^ 3)
    let Gm := fun y => y ^ (-ρ) * (partialV U gb (s,y) * ps (s,y) ^ 2 / y ^ 2)
    let T := fun y => y ^ (-ρ) * (3 * gb (s,y) / (8 * y ^ 2) * partialV U (fun q => ps q ^ 2) (s,y))
    (B + (1 + ρ) * (∫ y in 0..b, Q y) ≤ (∫ y in 0..b, P y) + ∫ y in 0..b, Gm y) ∧
    ((∫ y in 0..b, T y) = 3 / 8 * B +
      (3 * (2 + ρ) * (∫ y in 0..b, Q y) - 3 * (∫ y in 0..b, Gm y)) / 8) ∧
    ((1 - ρ / 2) * (∫ y in 0..b, P y) - (∫ y in 0..b, T y) ≥
      (1 - ρ / 2 - (7 + 3 * ρ) / (8 * (1 + ρ))) * (∫ y in 0..b, P y) +
        (∫ y in 0..b, Q y) / 8 - (∫ y in 0..b, Gm y) / 2) := by
  dsimp only
  let U := bondiImage D r a
  let gb := bondiGamBar D r a
  let X := bondiX D r φ a
  let ps := bondiPsi D r φ a
  let s := uB D r t
  let X0 := fun y => X (s,y)
  let Xr := fun y => partialV U X (s,y)
  let g0 := fun y => gb (s,y)
  let gr := fun y => partialV U gb (s,y)
  have hsec : MapsTo (fun y : ℝ => (s,y)) (Icc 0 b) U := by
    intro y hy
    obtain ⟨v, _, hp, he⟩ := section_mem hΛ h hDp hv ⟨le_rfl, ha⟩ ht ⟨hy.1, hy.2.trans hb.2⟩
    exact ⟨(t,v), hp, he⟩
  have hXd : ∀ y ∈ Icc 0 b, HasDerivWithinAt X0 (Xr y) (Icc 0 b) y := fun y hy =>
    MassGap194.line_deriv (bondiX_differentiableWithinAt (φ := φ) hΛ h ha hDp hv (hsec hy)) hsec
  have hXrc : ContinuousOn Xr (Icc 0 b) :=
    (bondiX_partialV_continuousOn (φ := φ) hΛ h ha hDp hv).comp
      (continuousOn_const.prodMk continuousOn_id) hsec
  have hgeo := fullBondi_geometric_regularity hΛ h ha hDp hv
  have hgd : ∀ y ∈ Icc 0 b, HasDerivWithinAt g0 (gr y) (Icc 0 b) y := fun y hy =>
    MassGap194.line_deriv (hgeo.1 (s,y) (hsec hy)) hsec
  have hgrc : ContinuousOn gr (Icc 0 b) := hgeo.2.2.comp
    (continuousOn_const.prodMk continuousOn_id) hsec
  have hgpos : ∀ y ∈ Icc 0 b, 0 ≤ g0 y ∧ 0 ≤ gr y := by
    intro y hy
    obtain ⟨v, hvI, hp, he⟩ := section_mem hΛ h hDp hv ⟨le_rfl, ha⟩ ht ⟨hy.1, hy.2.trans hb.2⟩
    have hg := mgGeom_noC3 hΛ hρ₀ hm h ha hDp hv (t,v) hp (hvI.2.trans ha2)
    rw [he] at hg
    exact ⟨le_trans (by norm_num) hg.2.1.1, hg.2.2.2.1.1⟩
  have hr := mgH1Imp_hardyIbp_radial hb.1 hρ1 hXd hXrc hgd hgrc (fun y hy => (hgpos y hy).1)
  dsimp only at hr
  have hq : ∀ y ∈ Icc 0 b, ps (s,y) ^ 2 = y ^ 3 * X0 y ^ 2 := fun y hy =>
    bondiPsi_sq (D := D) (r := r) (φ := φ) (a := a) (q := (s,y)) hy.1
  have eB : b ^ (-ρ) * (gb (s,b) * ps (s,b) ^ 2 / b ^ 2) = g0 b * b ^ (1 - ρ) * X0 b ^ 2 := by
    rw [hq b ⟨hb.1.le,le_rfl⟩, sub_eq_add_neg, Real.rpow_add hb.1, Real.rpow_one]
    dsimp only [g0]
    field_simp [hb.1.ne']
  have eP : (∫ y in 0..b, y ^ (-ρ) * (gb (s,y) * partialV U ps (s,y) ^ 2 / y)) =
      ∫ y in 0..b, y ^ (-ρ) * (g0 y * (3 / 2 * X0 y + y * Xr y) ^ 2) := by
    apply intervalIntegral.integral_congr_uIoo
    intro y hy
    rw [uIoo_of_le hb.1.le] at hy
    change y ^ (-ρ) * (gb (s,y) * partialV U ps (s,y) ^ 2 / y) = _
    rw [mul_div_assoc, psi_deriv_sq_div hΛ h hDp hv (hsec ⟨hy.1.le,hy.2.le⟩) hy.1]
  have eQ : (∫ y in 0..b, y ^ (-ρ) * (gb (s,y) * ps (s,y) ^ 2 / y ^ 3)) =
      ∫ y in 0..b, y ^ (-ρ) * (g0 y * X0 y ^ 2) := by
    apply intervalIntegral.integral_congr_uIoo
    intro y hy
    rw [uIoo_of_le hb.1.le] at hy
    change y ^ (-ρ) * (gb (s,y) * ps (s,y) ^ 2 / y ^ 3) = _
    rw [hq y ⟨hy.1.le,hy.2.le⟩]
    dsimp only [g0]
    field_simp [hy.1.ne']
  have eG : (∫ y in 0..b, y ^ (-ρ) * (partialV U gb (s,y) * ps (s,y) ^ 2 / y ^ 2)) =
      ∫ y in 0..b, y ^ (-ρ) * (gr y * y * X0 y ^ 2) := by
    apply intervalIntegral.integral_congr_uIoo
    intro y hy
    rw [uIoo_of_le hb.1.le] at hy
    change y ^ (-ρ) * (partialV U gb (s,y) * ps (s,y) ^ 2 / y ^ 2) = _
    rw [hq y ⟨hy.1.le,hy.2.le⟩]
    dsimp only [gr]
    field_simp [hy.1.ne']
  have eT : (∫ y in 0..b, y ^ (-ρ) * (3 * gb (s,y) / (8 * y ^ 2) * partialV U (fun q => ps q ^ 2) (s,y))) =
      ∫ y in 0..b, y ^ (-ρ) * (9 / 8 * g0 y * X0 y ^ 2 + 3 / 4 * g0 y * y * X0 y * Xr y) := by
    apply intervalIntegral.integral_congr_uIoo
    intro y hy
    rw [uIoo_of_le hb.1.le] at hy
    have hd := (mgH1Transport_density_two hΛ h ha hDp hv).1 (s,y) (hsec ⟨hy.1.le,hy.2.le⟩) hy.1
    calc
      _ = y ^ (-ρ) * (3 / 8 * gb (s,y) * (partialV U (fun q => ps q ^ 2) (s,y) / y ^ 2)) := by ring
      _ = _ := by rw [hd]; ring
  rw [eB, eP, eQ, eG, eT]
  refine ⟨hr.2.2.2.2.1, hr.2.2.2.2.2, ?_⟩
  apply mgH1Imp_coercivity (B := g0 b * b ^ (1 - ρ) * X0 b ^ 2) hρ
  · exact mul_nonneg (mul_nonneg (hgpos b ⟨hb.1.le,le_rfl⟩).1 (Real.rpow_nonneg hb.1.le _)) (sq_nonneg _)
  · exact intervalIntegral.integral_nonneg hb.1.le (fun y hy =>
      mul_nonneg (Real.rpow_nonneg hy.1 _) (mul_nonneg (mul_nonneg (hgpos y hy).2 hy.1) (sq_nonneg _)))
  · exact hr.2.2.2.2.1
  · exact hr.2.2.2.2.2

/-- Graph node `MG-H1-IMP#weighted-energy`:
the slice clauses also cover a generator that has reached the centre. -/
theorem mgH1Imp_hardyIbp_slice_nonneg {k : ℕ} {Λ R ρ : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a ρ₀ t b : ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω r φ)
    (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    (ha : 0 < a) (ha2 : a ≤ 2 * ρ₀)
    (hDp : deltaP a ⊆ D) (hv : ∀ p ∈ deltaP a, 0 < partialV D r p)
    (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (ht : t ∈ Ico 0 a) (hb : b ∈ Icc 0 (r (t, a))) :
    let U := bondiImage D r a
    let gb := bondiGamBar D r a
    let ps := bondiPsi D r φ a
    let s := uB D r t
    let B := b ^ (-ρ) * (gb (s,b) * ps (s,b) ^ 2 / b ^ 2)
    let P := fun y => y ^ (-ρ) * (gb (s,y) * partialV U ps (s,y) ^ 2 / y)
    let Q := fun y => y ^ (-ρ) * (gb (s,y) * ps (s,y) ^ 2 / y ^ 3)
    let Gm := fun y => y ^ (-ρ) * (partialV U gb (s,y) * ps (s,y) ^ 2 / y ^ 2)
    let T := fun y => y ^ (-ρ) * (3 * gb (s,y) / (8 * y ^ 2) * partialV U (fun q => ps q ^ 2) (s,y))
    (B + (1 + ρ) * (∫ y in 0..b, Q y) ≤ (∫ y in 0..b, P y) + ∫ y in 0..b, Gm y) ∧
    ((∫ y in 0..b, T y) = 3 / 8 * B +
      (3 * (2 + ρ) * (∫ y in 0..b, Q y) - 3 * (∫ y in 0..b, Gm y)) / 8) ∧
    ((1 - ρ / 2) * (∫ y in 0..b, P y) - (∫ y in 0..b, T y) ≥
      (1 - ρ / 2 - (7 + 3 * ρ) / (8 * (1 + ρ))) * (∫ y in 0..b, P y) +
        (∫ y in 0..b, Q y) / 8 - (∫ y in 0..b, Gm y) / 2) := by
  rcases eq_or_lt_of_le hb.1 with hb0 | hbp
  · subst b
    simp
  · exact mgH1Imp_hardyIbp_slice hΛ h hρ₀ hm ha ha2 hDp hv hρ hρ1 ht ⟨hbp, hb.2⟩

end CriticalCollapse.Mgi284

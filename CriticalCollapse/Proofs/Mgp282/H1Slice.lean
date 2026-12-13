module

public import CriticalCollapse.Proofs.Mgp282.H1Hardy
public import CriticalCollapse.Proofs.Mgp282.FullBondiRegularity

@[expose] public section
namespace CriticalCollapse.Mgp282
open Set Filter Topology MeasureTheory Mg155 Cont180

/-- Graph node MG-H1#hardy-ibp (MASS-GAP L388–398), the complete fixed
Bondi-slice clauses: Hardy, the exact radial IBP formula, and one-eighth
coercivity, with the actual source densities. The time integration of the
coercivity inequality is separate. All derivative and integrability inputs
are derived from the frozen development and landed geometric bounds. -/
theorem mgH1HardyIbp_slice {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ} {a ρ₀ t b : ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ)
    (hρ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    (ha : 0 < a) (ha2 : a ≤ 2 * ρ₀)
    (hDp : deltaP a ⊆ D) (hv : ∀ p ∈ deltaP a, 0 < partialV D r p)
    (ht : t ∈ Ico 0 a) (hb : b ∈ Ioc 0 (r (t,a))) :
    let U := bondiImage D r a
    let gb := bondiGamBar D r a
    let ps := Mgv242.bondiPsi D r φ a
    let s := uB D r t
    let B := gb (s,b) * ps (s,b) ^ 2 / b ^ 2
    let P := fun y => gb (s,y) * partialV U ps (s,y) ^ 2 / y
    let Q := fun y => gb (s,y) * ps (s,y) ^ 2 / y ^ 3
    let Gm := fun y => partialV U gb (s,y) * ps (s,y) ^ 2 / y ^ 2
    let T := fun y => 3 * gb (s,y) / (8 * y ^ 2) * partialV U (fun q => ps q ^ 2) (s,y)
    (B + (∫ y in 0..b, Q y) ≤ (∫ y in 0..b, P y) + ∫ y in 0..b, Gm y) ∧
    ((∫ y in 0..b, T y) = 3 / 8 * B +
      (6 * (∫ y in 0..b, Q y) - 3 * (∫ y in 0..b, Gm y)) / 8) ∧
    ((∫ y in 0..b, P y) - (∫ y in 0..b, T y) ≥
      ((∫ y in 0..b, P y) + (∫ y in 0..b, Q y)) / 8 - (∫ y in 0..b, Gm y) / 2) := by
  dsimp only
  let U := bondiImage D r a
  let gb := bondiGamBar D r a
  let X := bondiX D r φ a
  let ps := Mgv242.bondiPsi D r φ a
  let s := uB D r t
  let X0 := fun y => X (s,y)
  let Xr := fun y => partialV U X (s,y)
  let g0 := fun y => gb (s,y)
  let gr := fun y => partialV U gb (s,y)
  have hsec : MapsTo (fun y : ℝ => (s,y)) (Icc 0 b) U := by
    intro y hy
    obtain ⟨v, _, hp, he⟩ := Mgv242.section_mem hΛ h hDp hv (show (0:ℝ) ∈ Ico 0 a from ⟨le_rfl,ha⟩)
      ht (show y ∈ Icc 0 (r (t,a)) from ⟨hy.1,hy.2.trans hb.2⟩)
    exact ⟨(t,v), hp, he⟩
  have hXd : ∀ y ∈ Icc 0 b, HasDerivWithinAt X0 (Xr y) (Icc 0 b) y := fun y hy =>
    MassGap194.line_deriv (Mgv242.bondiX_differentiableWithinAt (φ := φ) hΛ h ha hDp hv (hsec hy)) hsec
  have hXrc : ContinuousOn Xr (Icc 0 b) :=
    (Mgv242.bondiX_partialV_continuousOn (φ := φ) hΛ h ha hDp hv).comp
      (continuousOn_const.prodMk continuousOn_id) hsec
  have hgeo := fullBondi_geometric_regularity hΛ h ha hDp hv
  have hgd : ∀ y ∈ Icc 0 b, HasDerivWithinAt g0 (gr y) (Icc 0 b) y := fun y hy =>
    MassGap194.line_deriv (hgeo.1 (s,y) (hsec hy)) hsec
  have hgrc : ContinuousOn gr (Icc 0 b) := hgeo.2.2.comp
    (continuousOn_const.prodMk continuousOn_id) hsec
  have hgn : ∀ y ∈ Icc 0 b, 0 ≤ g0 y := by
    intro y hy
    obtain ⟨v, hvI, hp, he⟩ := Mgv242.section_mem hΛ h hDp hv (show (0:ℝ) ∈ Ico 0 a from ⟨le_rfl,ha⟩)
      ht (show y ∈ Icc 0 (r (t,a)) from ⟨hy.1,hy.2.trans hb.2⟩)
    have hg := Mgv242.mgGeom_noC3 hΛ hρ hm h ha hDp hv (t,v) hp (hvI.2.trans ha2)
    have hpos := hg.2.1.1
    rw [he] at hpos
    exact le_trans (by norm_num) hpos
  have hpoly := mgH1HardyIbp_radial hb.1 hXd hXrc hgd hgrc hgn
  have hq : ∀ y ∈ Icc 0 b, ps (s,y) ^ 2 = y ^ 3 * X0 y ^ 2 := fun y hy =>
    Mgv242.bondiPsi_sq (D := D) (r := r) (φ := φ) (a := a) (q := (s,y)) hy.1
  have eB : gb (s,b) * ps (s,b) ^ 2 / b ^ 2 = g0 b * b * X0 b ^ 2 := by
    rw [hq b ⟨hb.1.le,le_rfl⟩]
    have hb0 := hb.1.ne'
    dsimp only [g0]
    field_simp
  have eP : (∫ y in 0..b, gb (s,y) * partialV U ps (s,y) ^ 2 / y) =
      ∫ y in 0..b, g0 y * (3 / 2 * X0 y + y * Xr y) ^ 2 := by
    apply intervalIntegral.integral_congr_uIoo
    intro y hy
    rw [uIoo_of_le hb.1.le] at hy
    change gb (s,y) * partialV U ps (s,y) ^ 2 / y = g0 y * (3 / 2 * X0 y + y * Xr y) ^ 2
    rw [mul_div_assoc, Mgv242.psi_deriv_sq_div hΛ h hDp hv (hsec ⟨hy.1.le,hy.2.le⟩) hy.1]
  have eQ : (∫ y in 0..b, gb (s,y) * ps (s,y) ^ 2 / y ^ 3) =
      ∫ y in 0..b, g0 y * X0 y ^ 2 := by
    apply intervalIntegral.integral_congr_uIoo
    intro y hy
    rw [uIoo_of_le hb.1.le] at hy
    change gb (s,y) * ps (s,y) ^ 2 / y ^ 3 = g0 y * X0 y ^ 2
    rw [hq y ⟨hy.1.le,hy.2.le⟩]
    have hy0 := hy.1.ne'
    dsimp only [g0, gr]
    field_simp
  have eG : (∫ y in 0..b, partialV U gb (s,y) * ps (s,y) ^ 2 / y ^ 2) =
      ∫ y in 0..b, gr y * y * X0 y ^ 2 := by
    apply intervalIntegral.integral_congr_uIoo
    intro y hy
    rw [uIoo_of_le hb.1.le] at hy
    change partialV U gb (s,y) * ps (s,y) ^ 2 / y ^ 2 = gr y * y * X0 y ^ 2
    rw [hq y ⟨hy.1.le,hy.2.le⟩]
    have hy0 := hy.1.ne'
    dsimp only [g0, gr]
    field_simp
  have eT : (∫ y in 0..b, 3 * gb (s,y) / (8 * y ^ 2) * partialV U (fun q => ps q ^ 2) (s,y)) =
      ∫ y in 0..b, 9 / 8 * g0 y * X0 y ^ 2 + 3 / 4 * g0 y * y * X0 y * Xr y := by
    apply intervalIntegral.integral_congr_uIoo
    intro y hy
    rw [uIoo_of_le hb.1.le] at hy
    have hd := (mgH1Transport_density_two hΛ h ha hDp hv).1 (s,y) (hsec ⟨hy.1.le,hy.2.le⟩) hy.1
    calc
      _ = 3 / 8 * gb (s,y) * (partialV U (fun q => ps q ^ 2) (s,y) / y ^ 2) := by ring
      _ = _ := by rw [hd]; ring
  rw [eB, eP, eQ, eG, eT]
  exact hpoly

end CriticalCollapse.Mgp282

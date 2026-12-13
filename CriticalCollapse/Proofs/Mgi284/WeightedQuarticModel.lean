module

public import CriticalCollapse.Proofs.Mgi284.WeightedQuartic
public import CriticalCollapse.Proofs.Mgi284.WeightedSlice
public import CriticalCollapse.Proofs.Mgh1o297.MgH1

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set MeasureTheory Mg155 Cont180 Mgv242 Mgp282

/-- Graph node `MG-H1-IMP#weighted-energy`:
weighted quartic integration by parts for the actual Bondi fields on a radial
slice, with the nonpositive gamma derivative term discarded. The displayed
polynomial density is the quartic part of the weighted transport identity. -/
theorem mgH1Imp_quartic_model_slice {k : ℕ} {Λ R ρ : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a ρ₀ t b : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    (ha : 0 < a) (ha2 : a ≤ 2 * ρ₀)
    (hDp : deltaP a ⊆ D) (hv : ∀ p ∈ deltaP a, 0 < partialV D r p)
    (hρ : ρ < 1) (ht : t ∈ Ico 0 a) (hb : b ∈ Ioc 0 (r (t,a))) :
    let U := bondiImage D r a
    let X := bondiX D r φ a
    let gam := bondiGam D Ω r a
    let ps := bondiPsi D r φ a
    let s := uB D r t
    (∫ y in 0..b, y ^ (-ρ) * (|Λ| * gam (s,y) * y ^ 4 * X (s,y) ^ 3 *
        (3 / 2 * X (s,y) + y * partialV U X (s,y)))) ≤
      b ^ (-ρ) * (|Λ| * gam (s,b) * ps (s,b) ^ 4 / (4 * b)) +
      (1 + ρ) * (∫ y in 0..b, y ^ (-ρ) *
        (|Λ| * gam (s,y) * ps (s,y) ^ 4 / (4 * y ^ 2))) := by
  dsimp only
  let U := bondiImage D r a
  let X := bondiX D r φ a
  let gam := bondiGam D Ω r a
  let ps := bondiPsi D r φ a
  let s := uB D r t
  have hsec : MapsTo (fun y : ℝ => (s,y)) (Icc 0 b) U := by
    intro y hy
    obtain ⟨v, _, hp, he⟩ := section_mem hΛ hd hDp hv ⟨le_rfl,ha⟩ ht
      ⟨hy.1,hy.2.trans hb.2⟩
    exact ⟨(t,v),hp,he⟩
  have hgeo := fullBondi_geometric_regularity hΛ hd ha hDp hv
  have hXd : ∀ y ∈ Icc 0 b, HasDerivWithinAt (fun z => X (s,z))
      (partialV U X (s,y)) (Icc 0 b) y := fun y hy =>
    MassGap194.line_deriv (bondiX_differentiableWithinAt (φ := φ) hΛ hd ha hDp hv (hsec hy)) hsec
  have hXrc := (bondiX_partialV_continuousOn (φ := φ) hΛ hd ha hDp hv).comp
    (continuousOn_const.prodMk continuousOn_id) hsec
  have hgd : ∀ y ∈ Icc 0 b, HasDerivWithinAt (fun z => gam (s,z))
      (partialV U gam (s,y)) (Icc 0 b) y := fun y hy =>
    MassGap194.line_deriv (hgeo.2.1 (s,y) (hsec hy)) hsec
  have hgr : ∀ y ∈ Icc 0 b,
      partialV U gam (s,y) = y * X (s,y) ^ 2 * gam (s,y) := by
    intro y hy
    have he := Mgh1b296.bondiGam_partialV_eq hΛ hd ha hDp hv (hsec hy)
    change partialV U gam (s,y) = _ at he
    rw [he]
    ring
  have hXc : ContinuousOn (fun y => X (s,y)) (Icc 0 b) :=
    fun y hy => (hXd y hy).continuousWithinAt
  have hgc : ContinuousOn (fun y => gam (s,y)) (Icc 0 b) :=
    fun y hy => (hgd y hy).continuousWithinAt
  have hgrc : ContinuousOn (fun y => partialV U gam (s,y)) (Icc 0 b) :=
    ((continuousOn_id.mul (hXc.pow 2)).mul hgc).congr (fun y hy => hgr y hy)
  have hgrn : ∀ y ∈ Icc 0 b, 0 ≤ partialV U gam (s,y) := by
    intro y hy
    exact Mgh1b296.bondiGam_partialV_nonneg hΛ hρ₀ hm hd ha hDp hv ha2 (hsec hy)
  have hq := (mgH1Imp_quartic_radial hb.1 hρ (abs_nonneg Λ) hXd hXrc hgd hgrc hgrn).2
  have hp4 : ∀ (y : ℝ), 0 < y → y ^ (4 - ρ) = y ^ (-ρ) * y ^ 4 := by
    intro y hy
    rw [show (4 - ρ : ℝ) = -ρ + 4 by ring, Real.rpow_add hy ]
    norm_num
  have hp5 : b ^ (5 - ρ) = b ^ (-ρ) * b ^ 5 := by
    rw [show (5 - ρ : ℝ) = -ρ + 5 by ring, Real.rpow_add hb.1 ]
    norm_num
  have hs4 : ∀ y ∈ Icc 0 b, ps (s,y) ^ 4 = y ^ 6 * X (s,y) ^ 4 := by
    intro y hy
    have hh := bondiPsi_sq (D := D) (r := r) (φ := φ) (a := a) (q := (s,y)) hy.1
    change ps (s,y) ^ 2 = y ^ 3 * X (s,y) ^ 2 at hh
    calc _ = (ps (s,y) ^ 2) ^ 2 := by ring
         _ = _ := by rw [hh]; ring
  have eA : (∫ y in 0..b, y ^ (-ρ) * (|Λ| * gam (s,y) * y ^ 4 * X (s,y) ^ 3 *
      (3 / 2 * X (s,y) + y * partialV U X (s,y)))) =
      ∫ y in 0..b, |Λ| * gam (s,y) * y ^ (4 - ρ) * X (s,y) ^ 3 *
        (3 / 2 * X (s,y) + y * partialV U X (s,y)) := by
    apply intervalIntegral.integral_congr_uIoo
    intro y hy
    rw [uIoo_of_le hb.1.le] at hy
    dsimp only
    rw [hp4 y hy.1]
    ring
  have eB : b ^ (-ρ) * (|Λ| * gam (s,b) * ps (s,b) ^ 4 / (4 * b)) =
      |Λ| * gam (s,b) * b ^ (5 - ρ) * X (s,b) ^ 4 / 4 := by
    rw [hs4 b ⟨hb.1.le,le_rfl⟩,hp5]
    field_simp
  have eC : (∫ y in 0..b, y ^ (-ρ) * (|Λ| * gam (s,y) * ps (s,y) ^ 4 / (4 * y ^ 2))) =
      ∫ y in 0..b, |Λ| * gam (s,y) * y ^ (4 - ρ) * X (s,y) ^ 4 / 4 := by
    apply intervalIntegral.integral_congr_uIoo
    intro y hy
    rw [uIoo_of_le hb.1.le] at hy
    dsimp only
    rw [hs4 y ⟨hy.1.le,hy.2.le⟩,hp4 y hy.1]
    field_simp
  rw [eA,eB,eC]
  exact hq

end CriticalCollapse.Mgi284

module

public import CriticalCollapse.Proofs.Mgi284.H2CentreTime
public import CriticalCollapse.Proofs.Mgi284.H2CoeffRadial

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290

/-- Graph node `MG-H2#coeff-kappa`:
the actual within-domain time derivative of gamma is gamma times the source
radial primitive of 2r X ∂r w. The centre normalization fixes the integration
constant; every regularity premise is derived from the development. -/
theorem mgH2_gamma_time_primitive {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a t b : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (ha : 0 < a) (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q)
    (ht : t ∈ Ico 0 a) (hb : b ∈ Ioc 0 (r (t,a))) :
    let U := bondiImage D r a
    let gam := bondiGam D Ω r a
    let X := bondiX D r φ a
    let w := bondiW D r φ a
    let s := uB D r t
    partialU U gam (s,b) = gam (s,b) *
      ∫ y in (0 : ℝ)..b, 2 * y * X (s,y) * partialV U w (s,y) := by
  dsimp only
  let U := bondiImage D r a
  let gam := bondiGam D Ω r a
  let X := bondiX D r φ a
  let w := bondiW D r φ a
  let lg := fun q => Real.log (gam q)
  let L := partialU U lg
  let s := uB D r t
  have hU := Mgh2292.bondiImage_uniqueDiffOn_full hΛ hd ha hDp hv
  have hgampos : ∀ q ∈ U, 0 < gam q := by
    rintro _ ⟨p,hp,rfl⟩
    change 0 < bondiGammaB D Ω r (Function.invFunOn (chartMap (uB D r) r) (deltaP a) (chartMap (uB D r) r p))
    rw [left_inv hΛ hd ha hDp hv hp]
    exact (MassGap194.geom_dn hΛ hd ha hDp hv hp).2.2.1
  have hγsource := mgH2_gamma_source_C2 hΛ hd ha hDp hv
  have hlogsource : ContDiffOn ℝ 2 (fun p => Real.log (bondiGammaB D Ω r p)) (deltaP a) :=
    hγsource.log (fun p hp => (MassGap194.geom_dn hΛ hd ha hDp hv hp).2.2.1.ne')
  have hlog2 : ContDiffOn ℝ 2 lg U := Mgh2292.bondiPullback_contDiffOn_full hΛ hd ha hDp hv
    (n := 2) (Nat.le_trans hd.2.2.2.2.2.1.1 (Nat.le_succ k)) hlogsource
  have hL1 : ContDiffOn ℝ 1 L U := DoubleNull.contDiffOn_partialU (n := 1) hlog2 hU
  have hγ2 := mgH2_full_gamma_C2 hΛ hd ha hDp hv
  have hγdiff := hγ2.differentiableOn (by norm_num)
  obtain ⟨hw1,hX1⟩ := Mgh2292.fullBondi_w_X_C1 hΛ hd ha hDp hv
  have hXdiff := hX1.differentiableOn (by norm_num)
  have hφsource : ContDiffOn ℝ 2 φ (deltaP a) :=
    (hd.2.2.2.2.2.1.2.2.2.2.1.of_le (by exact_mod_cast hd.2.2.2.2.2.1.1)).mono hDp
  have hXcomm : ∀ q ∈ U, partialU U X q = partialV U w q :=
    mgH2_fullBondi_commute hΛ hd ha hDp hv hφsource
  have hlogcomm : ∀ q ∈ U, partialU U (partialV U lg) q = partialV U L q :=
    mgH2_fullBondi_commute hΛ hd ha hDp hv hlogsource
  have hB2 : EqOn (partialV U lg) (fun q => q.2 * X q ^ 2) U :=
    clause_B2 hΛ hd ha hDp hv
  have hLval : ∀ q ∈ U, L q = (gam q)⁻¹ * partialU U gam q := by
    intro q hq
    exact partialU_comp_real (hU q hq) (Real.hasDerivAt_log (hgampos q hq).ne') (hγdiff q hq)
  have hLr : ∀ q ∈ U, partialV U L q = 2 * q.2 * X q * partialV U w q := by
    intro q hq
    have hp := partialU_comp_real (hU q hq) (hasDerivAt_pow 2 (X q)) (hXdiff q hq)
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one] at hp
    rw [← hlogcomm q hq,Calc.partialU_congr hB2 hq,
      DoubleNull.partialU_mul (f := fun z : ℝ × ℝ => z.2) (g := fun z => X z ^ 2)
        (hU q hq) differentiableWithinAt_snd ((hXdiff q hq).pow 2),
      radial_partialU (hU q hq),hp,hXcomm q hq]
    ring
  have hsec : MapsTo (fun y : ℝ => (s,y)) (Icc 0 b) U := by
    intro y hy
    obtain ⟨v,_,hp,he⟩ := section_mem hΛ hd hDp hv ⟨le_rfl,ha⟩ ht ⟨hy.1,hy.2.trans hb.2⟩
    exact ⟨(t,v),hp,he⟩
  have hLc : ContinuousOn (fun y => L (s,y)) (Icc 0 b) := hL1.continuousOn.comp
    (continuousOn_const.prodMk continuousOn_id) hsec
  have hL0 : L (s,0) = 0 := by
    rw [hLval _ (hsec ⟨le_rfl,hb.1.le⟩),(mgH2_centre_gamma_time hΛ hd ha hDp hv ht).1,mul_zero]
  have hwr := (Mgh2292.fullBondi_partials_continuousOn hΛ hd ha hDp hv).2.1
  have hXc := hX1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) hsec
  have hwrc := hwr.comp (continuousOn_const.prodMk continuousOn_id) hsec
  have hi : IntervalIntegrable (fun y => 2 * y * X (s,y) * partialV U w (s,y)) volume 0 b :=
    (((continuousOn_const.mul continuousOn_id).mul hXc).mul hwrc).intervalIntegrable_of_Icc hb.1.le
  have hdL : ∀ y ∈ Ioo 0 b, HasDerivAt (fun z => L (s,z))
      (2 * y * X (s,y) * partialV U w (s,y)) y := by
    intro y hy
    have hh := MassGap194.line_deriv (hL1.differentiableOn (by norm_num) _ (hsec ⟨hy.1.le,hy.2.le⟩)) hsec
    rw [hLr _ (hsec ⟨hy.1.le,hy.2.le⟩)] at hh
    exact hh.hasDerivAt (Icc_mem_nhds hy.1 hy.2)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb.1.le hLc hdL hi
  rw [hL0,sub_zero,hLval _ (hsec ⟨hb.1.le,le_rfl⟩)] at hFTC
  rw [hFTC]
  have hne := (hgampos _ (hsec ⟨hb.1.le,le_rfl⟩)).ne'
  field_simp
  dsimp only [gam,s,U]
  ring

end CriticalCollapse.Mgi284

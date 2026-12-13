module

public import CriticalCollapse.Proofs.Mgi284.H2Primitive

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290

/-- Graph node `MG-H2#coeff-kappa`:
the two mixed within-domain derivatives of gamma-bar both equal |Λ|r ∂uγ
on the full centre-inclusive source Bondi domain. -/
theorem mgH2_gammaBar_mixed {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (ha : 0 < a) (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) :
    let U := bondiImage D r a
    let gb := bondiGamBar D r a
    let gam := bondiGam D Ω r a
    ∀ q ∈ U,
      partialU U (partialV U gb) q = |Λ| * q.2 * partialU U gam q ∧
      partialV U (partialU U gb) q = |Λ| * q.2 * partialU U gam q := by
  dsimp only
  let U := bondiImage D r a
  let gb := bondiGamBar D r a
  let gam := bondiGam D Ω r a
  have hs := hd.2.2.2.2.2.1
  have hk2 : (2 : WithTop ℕ∞) ≤ k := by exact_mod_cast hs.1
  have hr3 : ContDiffOn ℝ 3 r D := hs.2.2.2.1.of_le
    (by exact_mod_cast (show 3 ≤ k + 1 by have := hs.1; omega))
  have hUD := (DoubleNull.contDiffOn_partialU (n := 2) hr3 hs.2.1).mono hDp
  have hcd := (uB_integrand_contDiffOn hd hDp).of_le hk2
  have hc2 : ContDiffOn ℝ 2 (bondiC D r) (deltaP a) := hcd.comp contDiffOn_fst (fun q hq => fst_mem_Ico hq)
  obtain ⟨_,_,_,_,hc0,_,_⟩ := bondi_ctx hΛ hd ha hDp hv
  have hsrc : ContDiffOn ℝ 2 (bondiGammabarB D r) (deltaP a) :=
    (contDiffOn_const.mul hUD).div hc2 (fun q hq => (hc0 q hq).2.ne')
  have hcomm : ∀ q ∈ U, partialU U (partialV U gb) q = partialV U (partialU U gb) q :=
    mgH2_fullBondi_commute hΛ hd ha hDp hv hsrc
  have hU := Mgh2292.bondiImage_uniqueDiffOn_full hΛ hd ha hDp hv
  have hgam := (mgH2_full_gamma_C2 hΛ hd ha hDp hv).differentiableOn (by norm_num)
  have hB3 : EqOn (partialV U gb) (fun q => |Λ| * q.2 * gam q) U := clause_B3 hΛ hd ha hDp hv
  intro q hq
  have he : partialU U (partialV U gb) q = |Λ| * q.2 * partialU U gam q := by
    rw [Calc.partialU_congr hB3 hq,
      DoubleNull.partialU_mul (f := fun z : ℝ × ℝ => |Λ| * z.2) (g := gam) (hU q hq)
        (differentiableWithinAt_snd.const_mul |Λ|) (hgam q hq),
      GT03.partialU_const_mul |Λ| (hU q hq) differentiableWithinAt_snd,radial_partialU (hU q hq)]
    ring
  exact ⟨he,(hcomm q hq).symm.trans he⟩

/-- Graph node `MG-H2#coeff-kappa`:
the actual gamma-bar time derivative is the radial primitive of |Λ|r ∂uγ;
the centre term vanishes by the normalized centre value. -/
theorem mgH2_gammaBar_time_primitive {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a t b : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (ha : 0 < a) (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q)
    (ht : t ∈ Ico 0 a) (hb : b ∈ Ioc 0 (r (t,a))) :
    let U := bondiImage D r a
    let gb := bondiGamBar D r a
    let gam := bondiGam D Ω r a
    let s := uB D r t
    partialU U gb (s,b) = ∫ y in (0 : ℝ)..b, |Λ| * y * partialU U gam (s,y) := by
  dsimp only
  let U := bondiImage D r a
  let gb := bondiGamBar D r a
  let gam := bondiGam D Ω r a
  let s := uB D r t
  have hU := Mgh2292.bondiImage_uniqueDiffOn_full hΛ hd ha hDp hv
  have hg2 := Mgh2292.fullBondi_gb_C2 hΛ hd ha hDp hv
  have hgu1 : ContDiffOn ℝ 1 (partialU U gb) U := DoubleNull.contDiffOn_partialU (n := 1) hg2 hU
  have hgam2 := mgH2_full_gamma_C2 hΛ hd ha hDp hv
  have hgamu1 := DoubleNull.contDiffOn_partialU (n := 1) hgam2 hU
  have hsec : MapsTo (fun y : ℝ => (s,y)) (Icc 0 b) U := by
    intro y hy
    obtain ⟨v,_,hp,he⟩ := section_mem hΛ hd hDp hv ⟨le_rfl,ha⟩ ht ⟨hy.1,hy.2.trans hb.2⟩
    exact ⟨(t,v),hp,he⟩
  have hgc := hgu1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) hsec
  have hγuc := hgamu1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) hsec
  have hi : IntervalIntegrable (fun y => |Λ| * y * partialU U gam (s,y)) volume 0 b :=
    ((continuousOn_const.mul continuousOn_id).mul hγuc).intervalIntegrable_of_Icc hb.1.le
  have hderiv : ∀ y ∈ Ioo 0 b, HasDerivAt (fun z => partialU U gb (s,z))
      (|Λ| * y * partialU U gam (s,y)) y := by
    intro y hy
    have hh := MassGap194.line_deriv (hgu1.differentiableOn (by norm_num) _ (hsec ⟨hy.1.le,hy.2.le⟩)) hsec
    rw [(mgH2_gammaBar_mixed hΛ hd ha hDp hv _ (hsec ⟨hy.1.le,hy.2.le⟩)).2] at hh
    exact hh.hasDerivAt (Icc_mem_nhds hy.1 hy.2)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb.1.le hgc hderiv hi
  dsimp only [Function.comp_apply,id_eq] at he
  rw [(mgH2_centre_gamma_time hΛ hd ha hDp hv ht).2,sub_zero] at he
  exact he.symm

end CriticalCollapse.Mgi284

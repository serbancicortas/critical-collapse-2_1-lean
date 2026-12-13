module

public import CriticalCollapse.Proofs.Mgi284.H2CoefficientModel

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290

/-- Graph node `MG-PSI-SOURCE#sharp`, H4MG-CLOSE L176–182: the three
coefficient bounds on a full radial slice, with c₁ derived from the supplied
H1/H2 constants. No smallness or truncation-energy hypothesis is used. -/
theorem mgPsiSource_sharp_coefficients_of_slice_inputs
    {k : ℕ} {Λ R A At E : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a ρ₀ t : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q)
    (ha2 : a ≤ 2 * ρ₀) (ht : t ∈ Ico 0 a)
    (hA : 0 ≤ A) (hAt : 0 ≤ At) (hE : 0 ≤ E)
    (hpt : ∀ y ∈ Ioc 0 (r (t,a)),
      |bondiX D r φ a (uB D r t,y)| ≤ (A + At) * y ^ (-1 + (1 / 100 : ℝ) / 2))
    (henergy : (∫ y in (0 : ℝ)..r (t,a),
      y * partialV (bondiImage D r a) (bondiW D r φ a) (uB D r t,y) ^ 2) ≤ E ^ 2) :
    let ρ : ℝ := 1 / 100
    let δ := 1 - Elem.dataMass Λ R φd ρ₀
    let U := bondiImage D r a
    let gam := bondiGam D Ω r a
    let gb := bondiGamBar D r a
    let c1 := 4 * (A + At) / (δ * Real.sqrt ρ)
    ∀ b ∈ Ioc 0 (r (t,a)),
      |partialU U gam (uB D r t,b)| ≤ c1 * b ^ (ρ / 2) * E ∧
      |partialU U (partialV U gb) (uB D r t,b)| ≤ |Λ| * c1 * b ^ (1 + ρ / 2) * E ∧
      |partialU U gb (uB D r t,b)| ≤ |Λ| * c1 / 2 * b ^ (2 + ρ / 2) * E := by
  dsimp only
  let ρ : ℝ := 1 / 100
  let δ := 1 - Elem.dataMass Λ R φd ρ₀
  let U := bondiImage D r a
  let gam := bondiGam D Ω r a
  let gb := bondiGamBar D r a
  let w := bondiW D r φ a
  let X := bondiX D r φ a
  let s := uB D r t
  let c1 := 4 * (A + At) / (δ * Real.sqrt ρ)
  have ha : 0 < a := ht.1.trans_lt ht.2
  have hzero : (0 : ℝ) ∈ Ico 0 a := ⟨le_rfl,ha⟩
  have hδ : 0 < δ := (mgReg_regularRegion hΛ hd hρ₀ hm).1
  have hc1 : 0 ≤ c1 := by dsimp only [c1,ρ]; positivity
  have hsec : MapsTo (fun y : ℝ => (s,y)) (Icc 0 (r (t,a))) U := by
    intro y hy
    obtain ⟨v,_,hp,he⟩ := section_mem hΛ hd hDp hv hzero ht hy
    exact ⟨(t,v),hp,he⟩
  have hXc := (Mgh2292.fullBondi_w_X_C1 hΛ hd ha hDp hv).2.continuousOn.comp
    (continuousOn_const.prodMk continuousOn_id) hsec
  have hwrc := (Mgh2292.fullBondi_partials_continuousOn hΛ hd ha hDp hv).2.1.comp
    (continuousOn_const.prodMk continuousOn_id) hsec
  have hcoeff : ∀ c ∈ Ioc 0 (r (t,a)), |partialU U gam (s,c)| ≤ c1 * c ^ (ρ / 2) * E := by
    intro c hc
    have hsub : Icc 0 c ⊆ Icc 0 (r (t,a)) := Icc_subset_Icc_right hc.2
    obtain ⟨v,hvI,hp,he⟩ := section_mem hΛ hd hDp hv hzero ht ⟨hc.1.le,hc.2⟩
    have hg := mgGeom_noC3 hΛ hρ₀ hm hd ha hDp hv (t,v) hp (hvI.2.trans ha2)
    rw [he] at hg
    have hi : IntervalIntegrable (fun y => y * partialV U w (s,y) ^ 2) volume 0 (r (t,a)) :=
      (continuousOn_id.mul (hwrc.pow 2)).intervalIntegrable_of_Icc
      (hc.1.le.trans hc.2)
    have hEc : (∫ y in (0 : ℝ)..c, y * partialV U w (s,y) ^ 2) ≤ E ^ 2 := by
      apply le_trans ?_ henergy
      exact intervalIntegral.integral_mono_interval le_rfl hc.1.le hc.2
        (ae_restrict_of_forall_mem measurableSet_Ioc
          (fun y hy => mul_nonneg hy.1.le (sq_nonneg _))) hi
    rw [mgH2_gamma_time_primitive hΛ hd ha hDp hv ht hc]
    exact mgH2_coefficient_radial hc.1 (by norm_num [ρ]) (add_nonneg hA hAt) hE hδ
      (le_trans (by norm_num) hg.2.2.1.1) hg.2.2.1.2 (hXc.mono hsub) (hwrc.mono hsub)
      (fun y hy => hpt y ⟨hy.1,hy.2.trans hc.2⟩) hEc
  intro b hb
  refine ⟨hcoeff b hb,?_,?_⟩
  · rw [(mgH2_gammaBar_mixed hΛ hd ha hDp hv _ (hsec ⟨hb.1.le,hb.2⟩)).1,
      abs_mul,abs_mul,abs_abs,abs_of_pos hb.1]
    have hh := mul_le_mul_of_nonneg_left (hcoeff b hb) (mul_nonneg (abs_nonneg Λ) hb.1.le)
    have hp : b ^ (1 + ρ / 2) = b * b ^ (ρ / 2) := by rw [Real.rpow_add hb.1,Real.rpow_one]
    rw [hp]
    convert hh using 1; ring
  · have hU := Mgh2292.bondiImage_uniqueDiffOn_full hΛ hd ha hDp hv
    have hgc := (DoubleNull.contDiffOn_partialU (n := 1) (mgH2_full_gamma_C2 hΛ hd ha hDp hv) hU).continuousOn.comp
      (continuousOn_const.prodMk continuousOn_id) (hsec.mono_left (Icc_subset_Icc_right hb.2))
    rw [mgH2_gammaBar_time_primitive hΛ hd ha hDp hv ht hb]
    exact mgH2_gammaBar_radial_bound hb.1 (by norm_num [ρ]) (abs_nonneg Λ) hc1 hE hgc
      (fun c hc => hcoeff c ⟨hc.1,hc.2.trans hb.2⟩)

end CriticalCollapse.Mgi284

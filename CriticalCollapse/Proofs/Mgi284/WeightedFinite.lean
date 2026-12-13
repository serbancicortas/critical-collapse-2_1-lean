module

public import CriticalCollapse.Proofs.Mgi284.WeightedIdentity
public import CriticalCollapse.Proofs.Mgi284.WeightedCalculus
public import CriticalCollapse.Proofs.Mgi284.WeightedCoercivity
public import CriticalCollapse.Proofs.Mgi284.WeightedQuarticIntegrated

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290

/-- Graph nodes `MG-H1-IMP#weighted-energy` and `MG-H1-IMP`: the weighted energy estimate on every full-cone truncation, at the
fixed source weight ρ=1/100. All transport, Hardy, quartic, and geometric inputs
are proved from the development and the original MG-H1 initial cone. -/
theorem mgH1Imp_finite_energy {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a ρ₀ : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hf : ContDiffOn ℝ 3 φd (Icc 0 R))
    (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) (ha2 : a ≤ 2 * ρ₀)
    {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a)
    {δ : ℝ} (hδ : δ = 1 - Elem.dataMass Λ R φd ρ₀)
    (hS1 : r (u₀,a) ≤ δ ^ 3 / (2000 * (1 + |Λ|)))
    {A At : ℝ} (hA : 0 < A) (_hAt : 0 < At)
    (hinit : sSup ((fun y => bondiX D r φ a (uB D r u₀,y) ^ 2) '' Icc 0 (r (u₀,a))) +
      (∫ y in (0 : ℝ)..r (u₀,a), partialV (bondiImage D r a) (bondiPsi D r φ a) (uB D r u₀,y) ^ 2) ≤ A ^ 2 / 1000)
    (hinitw : (∫ y in (0 : ℝ)..r (u₀,a), y ^ (-(1 / 100 : ℝ)) *
      partialV (bondiImage D r a) (bondiPsi D r φ a) (uB D r u₀,y) ^ 2) ≤ At ^ 2 / 1000)
    {u₁ : ℝ} (h01 : u₀ ≤ u₁) (h1a : u₁ < a) :
    let U := bondiImage D r a
    let ps := bondiPsi D r φ a
    let R₁ := fun s => generatorRadius hd hDp hv hu s (r (u₀,a))
    (∫ y in (0 : ℝ)..r (u₁,a), y ^ (-(1 / 100 : ℝ)) * partialV U ps (uB D r u₁,y) ^ 2) +
      (∫ s in (uB D r u₀)..(uB D r u₁), ∫ y in (0 : ℝ)..R₁ s,
        y ^ (-(1 / 100 : ℝ)) * (partialV U ps (s,y) ^ 2 / y + ps (s,y) ^ 2 / y ^ 3)) / 10 ≤
      At ^ 2 / 1000 + (13 / 10000000 : ℝ) * A ^ 2 := by
  dsimp only
  let ρ : ℝ := 1 / 100
  let U := bondiImage D r a
  let ps := bondiPsi D r φ a
  let X := bondiX D r φ a
  let gb := bondiGamBar D r a
  let gam := bondiGam D Ω r a
  let rs := r (u₀,a)
  let R₁ := fun s => generatorRadius hd hDp hv hu s rs
  let s0 := uB D r u₀
  let s1 := uB D r u₁
  let I := fun F : ℝ × ℝ → ℝ => ∫ s in s0..s1, ∫ y in (0 : ℝ)..R₁ s, y ^ (-ρ) * F (s,y)
  let BP := fun q : ℝ × ℝ => (3 / 2 * X q + q.2 * partialV U X q) ^ 2
  let BQ := fun q : ℝ × ℝ => X q ^ 2
  let P := fun q => gb q * BP q
  let Q := fun q => gb q * BQ q
  let Gm := fun q : ℝ × ℝ => partialV U gb q * q.2 * X q ^ 2
  let T := fun q : ℝ × ℝ => 9 / 8 * gb q * X q ^ 2 + 3 / 4 * gb q * q.2 * X q * partialV U X q
  let Ge := fun q : ℝ × ℝ => 3 / 2 * partialV U gb q * partialV U ps q ^ 2
  let Qu := fun q : ℝ × ℝ => |Λ| * gam q * q.2 ^ 4 * X q ^ 3 * (3 / 2 * X q + q.2 * partialV U X q)
  let Lhs := fun q => (1 - ρ / 2) * P q - T q
  let S := fun t => ∫ y in (0 : ℝ)..r (t,a), y ^ (-ρ) * partialV U ps (uB D r t,y) ^ 2
  have ha : 0 < a := hu.1.trans_lt hu.2
  have hreg := mgReg_regularRegion hΛ hd hρ₀ hm
  have hd0 : 0 < δ := hδ ▸ hreg.1
  have hd1 : δ ≤ 1 := hδ ▸ hreg.2.1
  have hrpos : 0 < rs := by
    have hz : r (u₀,u₀) = 0 := (hd.2.2.2.2.2.2.1 _ (slice_mem hDp hu ⟨le_rfl,hu.2.le⟩)).2.mpr rfl
    simpa only [hz] using (radius_slice_strictMono hd hDp hv hu ⟨le_rfl,hu.2.le⟩ ⟨hu.2.le,le_rfl⟩ hu.2)
  have hrs : rs ∈ Ioc 0 (r (u₀,a)) := ⟨hrpos,le_rfl⟩
  have h1v : u₁ ≤ generatorV hd hDp hv hu rs ⟨hrs.1.le,hrs.2⟩ := by
    rw [generatorV_outer hd hDp hv hu]
    exact h1a.le
  have hR := generatorRadius_slice_facts hΛ hρ₀ hm hd hDp hv ha2 hu hrs h01 h1a h1v
  have hs01 : s0 ≤ s1 := (uB_strictMono hd hDp hΛ ha.le).monotoneOn
    ⟨hu.1,hu.2.le⟩ ⟨hu.1.trans h01,h1a.le⟩ h01
  have hgeo := fullBondi_geometric_regularity hΛ hd ha hDp hv
  have hgc : ContinuousOn gb U := hgeo.1.continuousOn
  have hgamc : ContinuousOn gam U := hgeo.2.1.continuousOn
  have hgrc : ContinuousOn (partialV U gb) U := hgeo.2.2
  have hXc : ContinuousOn X U := fun q hq => (bondiX_differentiableWithinAt (φ := φ) hΛ hd ha hDp hv hq).continuousWithinAt
  have hXrc := bondiX_partialV_continuousOn (φ := φ) hΛ hd ha hDp hv
  have hpsrc := bondiPsi_partialV_continuousOn (φ := φ) hΛ hd ha hDp hv
  have hBPc : ContinuousOn BP U := ((continuousOn_const.mul hXc).add (continuousOn_snd.mul hXrc)).pow 2
  have hBQc : ContinuousOn BQ U := hXc.pow 2
  have hPc : ContinuousOn P U := hgc.mul hBPc
  have hQc : ContinuousOn Q U := hgc.mul hBQc
  have hGmc : ContinuousOn Gm U := (hgrc.mul continuousOn_snd).mul (hXc.pow 2)
  have hTc : ContinuousOn T U := ((continuousOn_const.mul hgc).mul (hXc.pow 2)).add
    ((((continuousOn_const.mul hgc).mul continuousOn_snd).mul hXc).mul hXrc)
  have hGec : ContinuousOn Ge U := (continuousOn_const.mul hgrc).mul (hpsrc.pow 2)
  have hQuc : ContinuousOn Qu U := ((((continuousOn_const.mul hgamc).mul (continuousOn_snd.pow 4)).mul (hXc.pow 3)).mul
    ((continuousOn_const.mul hXc).add (continuousOn_snd.mul hXrc)))
  have hLc : ContinuousOn Lhs U := (continuousOn_const.mul hPc).sub hTc
  have hlin := fun {F G : ℝ × ℝ → ℝ} (hF : ContinuousOn F U) (hG : ContinuousOn G U) (c d : ℝ) =>
    mgH1Imp_weighted_bulk_linear hΛ hρ₀ hm hd hDp hv ha2 hu hrs h01 h1a h1v (show ρ < 1 by norm_num [ρ]) hF hG c d
  have hcongr := fun {F G : ℝ × ℝ → ℝ} (he : ∀ q ∈ U, 0 < q.2 → F q = G q) =>
    mgH1Imp_iterated_congr hΛ hρ₀ hm hd hDp hv ha2 hu hrs h01 h1a h1v he
  have hBPeq : ∀ q ∈ U, 0 < q.2 → partialV U ps q ^ 2 / q.2 = BP q :=
    fun q hq hq0 => psi_deriv_sq_div hΛ hd hDp hv hq hq0
  have hBQeq : ∀ q ∈ U, 0 < q.2 → ps q ^ 2 / q.2 ^ 3 = BQ q := by
    intro q _ hq0
    dsimp only [BQ]
    rw [bondiPsi_sq (D := D) (r := r) (φ := φ) (a := a) hq0.le]
    field_simp
    rfl
  have hGmeq : ∀ q ∈ U, 0 < q.2 → partialV U gb q * ps q ^ 2 / q.2 ^ 2 = Gm q := by
    intro q _ hq0
    dsimp only [Gm]
    rw [bondiPsi_sq (D := D) (r := r) (φ := φ) (a := a) hq0.le]
    field_simp
    rfl
  have hTeq : ∀ q ∈ U, 0 < q.2 → 3 * gb q / (8 * q.2 ^ 2) * partialV U (fun z => ps z ^ 2) q = T q := by
    intro q hq hq0
    have hh := (mgH1Transport_density_two hΛ hd ha hDp hv).1 q hq hq0
    dsimp only [T]
    calc _ = 3 / 8 * gb q * (partialV U (fun z => ps z ^ 2) q / q.2 ^ 2) := by ring
         _ = _ := by rw [hh]; ring
  have hPeq : ∀ q ∈ U, 0 < q.2 → gb q * partialV U ps q ^ 2 / q.2 = P q := by
    intro q hq hq0
    dsimp only [P]
    rw [mul_div_assoc,hBPeq q hq hq0]
  have hQeq : ∀ q ∈ U, 0 < q.2 → gb q * ps q ^ 2 / q.2 ^ 3 = Q q := by
    intro q hq hq0
    dsimp only [Q]
    rw [mul_div_assoc,hBQeq q hq hq0]
  have hrawP := hcongr (fun q hq hq0 => congrArg (fun z => q.2 ^ (-ρ) * z) (hPeq q hq hq0))
  have hrawQ := hcongr (fun q hq hq0 => congrArg (fun z => q.2 ^ (-ρ) * z) (hQeq q hq hq0))
  have hrawG := hcongr (fun q hq hq0 => congrArg (fun z => q.2 ^ (-ρ) * z) (hGmeq q hq hq0))
  have hrawL := hcongr (fun q hq hq0 => show (1 - ρ / 2) * (q.2 ^ (-ρ) * (gb q * partialV U ps q ^ 2 / q.2)) -
      q.2 ^ (-ρ) * (3 * gb q / (8 * q.2 ^ 2) * partialV U (fun z => ps z ^ 2) q) = q.2 ^ (-ρ) * Lhs q from by
        rw [hPeq q hq hq0,hTeq q hq hq0]; dsimp only [Lhs]; ring)
  have hco := mgH1Imp_coercivity_integrated hΛ hρ₀ hm hd hDp hv ha2 (show 0 ≤ ρ by norm_num [ρ])
    (show ρ < 1 by norm_num [ρ]) hu hrs h01 h1a h1v
  dsimp only at hco
  rw [hrawL,hrawP,hrawQ,hrawG] at hco
  have hmem : ∀ t ∈ Icc u₀ u₁, ∀ y ∈ Ioo 0 (R₁ (uB D r t)),
      (uB D r t,y) ∈ U ∧ y ≤ rs ∧ 1 ≤ gb (uB D r t,y) := by
    intro t ht y hy
    obtain ⟨v,hvI,hp,he⟩ := section_mem hΛ hd hDp hv hu ⟨ht.1,ht.2.trans_lt h1a⟩
      ⟨hy.1.le,hy.2.le.trans (hR.1 t ht).2.2.2⟩
    have hg := mgGeom_noC3 hΛ hρ₀ hm hd ha hDp hv (t,v) hp (hvI.2.trans ha2)
    rw [he] at hg
    exact ⟨⟨(t,v),hp,he⟩,hy.2.le.trans (hR.1 t ht).2.2.1,hg.2.1.1⟩
  have hmono := fun {F G : ℝ × ℝ → ℝ} (hF : ContinuousOn F U) (hG : ContinuousOn G U)
      (hle : ∀ t ∈ Icc u₀ u₁, ∀ y ∈ Ioo 0 (R₁ (uB D r t)), F (uB D r t,y) ≤ G (uB D r t,y)) =>
    mgH1Imp_weighted_double_mono hΛ hρ₀ hm hd hDp hv ha2 hu hrs h01 h1a h1v (show ρ < 1 by norm_num [ρ])
      hF (fun _ _ _ => rfl) hG (fun _ _ _ => rfl)
      (fun t ht y hy => mul_le_mul_of_nonneg_left (hle t ht y hy) (Real.rpow_nonneg hy.1.le (-ρ)))
  have hP : I BP ≤ I P := hmono hBPc hPc (fun t ht y hy =>
    le_mul_of_one_le_left (sq_nonneg _) (hmem t ht y hy).2.2)
  have hQ : I BQ ≤ I Q := hmono hBQc hQc (fun t ht y hy =>
    le_mul_of_one_le_left (sq_nonneg _) (hmem t ht y hy).2.2)
  have hnn : ∀ F : ℝ × ℝ → ℝ, (∀ q, 0 ≤ F q) → 0 ≤ I F := by
    intro F hF
    exact intervalIntegral.integral_nonneg hs01 (fun s hs => by
      obtain ⟨t,ht,rfl⟩ := uB_exists_time hd hΛ hDp hv hu h01 h1a hs
      exact intervalIntegral.integral_nonneg (hR.1 t ht).2.1 (fun y hy =>
        mul_nonneg (Real.rpow_nonneg hy.1 (-ρ)) (hF _)))
  have hBPn : 0 ≤ I BP := hnn BP (fun _ => sq_nonneg _)
  have hBQn : 0 ≤ I BQ := hnn BQ (fun _ => sq_nonneg _)
  have hPn : 0 ≤ I P := hBPn.trans hP
  have hco' : I P / 9 + I Q / 8 - I Gm / 2 ≤ I Lhs := by
    change _ ≤ I Lhs at hco
    dsimp only [ρ] at hco
    norm_num at hco
    nlinarith only [hco,hPn]
  let c := |Λ| * rs ^ 2 / δ ^ 2
  let c0 := |Λ| * rs ^ 2 / δ
  have hc : c ≤ 1 / 4000000 := (Ms237.shrink1_numerics hd0 hd1 hrpos.le hS1).2
  have hc0 : c0 ≤ c := div_le_div_of_nonneg_left (by positivity) (pow_pos hd0 2)
    (sq δ ▸ mul_le_of_le_one_right hd0.le hd1)
  have hGm : I Gm / 2 ≤ c * I BQ := by
    have he := hmono hGmc ((hBQc.const_mul c0).const_mul 2) (fun t ht y hy => ?_)
    swap
    · have hM := hmem t ht y hy
      have hg := (mgH1Imp_geometric (ρ := 0) hΛ hρ₀ hm hd ha hDp hv ha2 hM.1 hy.1 hM.2.1).2
      dsimp only at hg
      rw [← hδ,neg_zero,Real.rpow_zero,one_mul,hGmeq _ hM.1 hy.1,hBQeq _ hM.1 hy.1] at hg
      dsimp only [c0]
      linarith only [hg]
    have hl := hlin hBQc hBQc (2 * c0) 0
    have heq : I (fun q => 2 * (c0 * BQ q)) = 2 * c0 * I BQ := by
      simpa only [zero_mul,add_zero,mul_assoc] using hl
    change I Gm ≤ I (fun q => 2 * (c0 * BQ q)) at he
    rw [heq] at he
    have hh := mul_le_mul_of_nonneg_right hc0 hBQn
    nlinarith only [he,hh]
  have hGe : I Ge ≤ 3 * c * I BP := by
    have he := hmono hGec (hBPc.const_mul (3 * c0)) (fun t ht y hy => ?_)
    swap
    · have hM := hmem t ht y hy
      have hg := (mgH1Imp_geometric (ρ := 0) hΛ hρ₀ hm hd ha hDp hv ha2 hM.1 hy.1 hM.2.1).1
      dsimp only at hg
      rw [← hδ,neg_zero,Real.rpow_zero,one_mul,hBPeq _ hM.1 hy.1] at hg
      dsimp only [Ge,c0]
      convert hg using 1
      ring
    have hl := hlin hBPc hBPc (3 * c0) 0
    have heq : I (fun q => 3 * c0 * BP q) = 3 * c0 * I BP := by
      simpa only [zero_mul,add_zero] using hl
    change I Ge ≤ I (fun q => 3 * c0 * BP q) at he
    rw [heq] at he
    have hh := mul_le_mul_of_nonneg_right hc0 hBPn
    nlinarith only [he,hh]
  have hH1 : ∀ q ∈ bondiDomain D r u₀ a, |q.2 * X q| ≤ (34 / 1000 : ℝ) * A :=
    fun q hq => (Mgh1o297.mgH1_dev hΛ hd hf hρ₀ hm hDp hv ha2 hu hδ hS1 hA hinit).1 q hq |>.1
  have hquart := mgH1Imp_quartic_ibp_integrated hΛ hd hρ₀ hm hDp hv ha2 (show ρ < 1 by norm_num [ρ]) hu h01 h1a
  have hbd := mgH1Imp_quarticBoundary_integrated hΛ hd hρ₀ hm hDp hv ha2
    (show 0 ≤ ρ by norm_num [ρ]) (show ρ < 1 by norm_num [ρ]) hu h01 h1a
  have hbu := mgH1Imp_quarticBulk_integrated hΛ hd hρ₀ hm hDp hv ha2
    (show 0 ≤ ρ by norm_num [ρ]) (show ρ < 1 by norm_num [ρ]) hu h01 h1a hH1
  have hsmall := mgH1Imp_quarticBulk_small (A := A) hd0 hd1 hrpos.le hS1
  dsimp only at hquart hbd hbu
  rw [← hδ] at hbd hbu
  have hrawBP := hcongr (fun q hq hq0 => congrArg (fun z => q.2 ^ (-ρ) * z) (hBPeq q hq hq0))
  rw [hrawBP] at hbd
  have hQu : I Qu ≤ 2 * c * I BP + (13 / 10000000 : ℝ) * A ^ 2 := by
    change I Qu ≤ _ at hquart
    change _ ≤ (2 * |Λ| * rs ^ 2 / δ ^ 2) * I BP at hbd
    have hh := hbu.trans hsmall
    have hcoeff : (2 * |Λ| * rs ^ 2 / δ ^ 2) * I BP = 2 * c * I BP := by dsimp only [c]; ring
    rw [hcoeff] at hbd
    linarith only [hquart,hbd,hh]
  have htr := mgH1Imp_weighted_transport hΛ hd hf hρ₀ hm hDp hv ha2
    (show 0 ≤ ρ by norm_num [ρ]) (show ρ < 1 by norm_num [ρ]) hu hrs h01 h1a h1v
  dsimp only at htr
  rw [generatorRadius_outer' hΛ hd hDp hv hu h01 h1a ⟨h01,le_rfl⟩,
    generatorRadius_outer' hΛ hd hDp hv hu h01 h1a ⟨le_rfl,h01⟩] at htr
  have hlinGeQu := hlin hGec hQuc 1 1
  have hlinL := hlin hLc (hGec.add hQuc) (-1) 1
  change I (fun q => -1 * Lhs q + 1 * (Ge q + Qu q)) =
    -1 * I Lhs + 1 * I (fun q => Ge q + Qu q) at hlinL
  have hsplit : I (fun q => -(1 - ρ / 2) * P q + T q + (Ge q + Qu q)) = -I Lhs + I Ge + I Qu := by
    have he : (fun q => -(1 - ρ / 2) * P q + T q + (Ge q + Qu q)) =
        (fun q => -1 * Lhs q + 1 * (Ge q + Qu q)) := by funext q; dsimp only [Lhs]; ring
    rw [he,hlinL]
    have he2 : I (fun q => Ge q + Qu q) = I Ge + I Qu := by simpa only [one_mul] using hlinGeQu
    rw [he2]
    ring
  change S u₁ - S u₀ = I (fun q => -(1 - ρ / 2) * P q + T q + (Ge q + Qu q)) at htr
  rw [hsplit] at htr
  have hfinal : S u₁ + (I BP + I BQ) / 10 ≤ At ^ 2 / 1000 + (13 / 10000000 : ℝ) * A ^ 2 := by
    have hcP := mul_le_mul_of_nonneg_right hc hBPn
    have hcQ := mul_le_mul_of_nonneg_right hc hBQn
    change S u₀ ≤ At ^ 2 / 1000 at hinitw
    nlinarith only [hco',htr,hP,hQ,hGm,hGe,hQu,hinitw,hcP,hcQ,hBPn,hBQn]
  have hsum := hlin hBPc hBQc 1 1
  have hbulk := hcongr (fun q hq hq0 => show q.2 ^ (-ρ) * (partialV U ps q ^ 2 / q.2 + ps q ^ 2 / q.2 ^ 3) =
      q.2 ^ (-ρ) * (BP q + BQ q) from by rw [hBPeq q hq hq0,hBQeq q hq hq0])
  rw [hbulk]
  have he : I (fun q => BP q + BQ q) = I BP + I BQ := by simpa only [one_mul] using hsum
  change S u₁ + I (fun q => BP q + BQ q) / 10 ≤ _
  rw [he]
  exact hfinal

end CriticalCollapse.Mgi284

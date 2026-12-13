module

public import CriticalCollapse.Proofs.Mgh1290.Transport
public import CriticalCollapse.Proofs.Mgi284.WeightedCentre
public import CriticalCollapse.Proofs.Mgi284.GeneratorWeight
public import CriticalCollapse.Proofs.W2c291.Composition

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290 Mixed204

/-- Graph node `MG-H1-IMP#weighted-energy`:
the generator-wise weighted transport integral up to the earlier of final slice
and centre arrival. The endpoint energy is the existing centre-inclusive carrier;
weighted density integrability follows from dr/ds≤-1/2 and ρ<1. -/
theorem mgH1Imp_generator_transport_integrated {k : ℕ} {Λ R ρ : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a ρ₀ : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hf : ContDiffOn ℝ 3 φd (Icc 0 R))
    (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) (ha2 : a ≤ 2 * ρ₀)
    (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a) {r₁ : ℝ} (hr₁ : r₁ ∈ Ioc 0 (r (u₀,a)))
    {u₁ : ℝ} (h01 : u₀ < u₁) (h1a : u₁ < a)
    {r₀ : ℝ} (hr₀ : r₀ ∈ Ioo 0 r₁) :
    let U := bondiImage D r a
    let gb := bondiGamBar D r a
    let X := bondiX D r φ a
    let gam := bondiGam D Ω r a
    let ps := bondiPsi D r φ a
    let s0 := uB D r u₀
    let b := min (generatorEndTime D r u₀ a r₀) (uB D r u₁)
    let Pext := fun q : ℝ × ℝ => gb q * (3 / 2 * X q + q.2 * partialV U X q) ^ 2
    let Text := fun q : ℝ × ℝ => 9 / 8 * gb q * X q ^ 2 + 3 / 4 * gb q * q.2 * X q * partialV U X q
    let Rext := fun q : ℝ × ℝ => 3 / 2 * partialV U gb q * partialV U ps q ^ 2 +
      |Λ| * gam q * q.2 ^ 4 * X q ^ 3 * (3 / 2 * X q + q.2 * partialV U X q)
    let χ := fun s => (s, generatorRadius hd hDp hv hu s r₀)
    (χ b).2 ^ (-ρ) * partialV U ps (χ b) ^ 2 * volumeForm hd hDp hv hu b r₀ -
      (χ s0).2 ^ (-ρ) * partialV U ps (χ s0) ^ 2 * volumeForm hd hDp hv hu s0 r₀ =
    ∫ s in s0..b, (χ s).2 ^ (-ρ) * volumeForm hd hDp hv hu s r₀ *
      (-(1 - ρ / 2) * Pext (χ s) + Text (χ s) + Rext (χ s)) := by
  dsimp only
  have ha : 0 < a := hu.1.trans_lt hu.2
  have hm' := uB_strictMono hd hDp hΛ ha.le
  have hr₀' : r₀ ∈ Ico 0 (r (u₀, a)) := ⟨hr₀.1.le, hr₀.2.trans_le hr₁.2⟩
  have hr₀c : r₀ ∈ Icc 0 (r (u₀, a)) := ⟨hr₀'.1, hr₀'.2.le⟩
  obtain ⟨v₀, hv₀I, hv₀eq, htimes, -, hv₀a⟩ := mgDomain_interiorGenerator hd hΛ hDp hv hu hr₀'
  have hv₀pos : u₀ < v₀ := by
    have hspec := generatorV_spec hd hDp hv hu hr₀c
    rw [hv₀eq] at hspec
    have hz : r (u₀, u₀) = 0 :=
      (hd.2.2.2.2.2.2.1 _ (slice_mem hDp hu ⟨le_rfl, hu.2.le⟩)).2.mpr rfl
    apply lt_of_le_of_ne hv₀I.1
    intro he
    rw [← he, hz] at hspec
    exact hr₀.1.ne hspec.2
  set s0 := uB D r u₀
  set s1 := uB D r u₁
  set send := generatorEndTime D r u₀ a r₀
  set b := min send s1
  have hsend_eq : send = uB D r v₀ := by
    dsimp only [send]
    unfold generatorEndTime
    rw [← generatorV_eq_sliceInverse hd hDp hv hu hr₀c, hv₀eq]
  have hs0b : s0 < b := by
    refine lt_min ?_ ?_
    · rw [hsend_eq]
      exact hm' ⟨hu.1, hu.2.le⟩ ⟨hu.1.trans hv₀I.1, hv₀I.2.le⟩ hv₀pos
    · exact hm' ⟨hu.1, hu.2.le⟩ ⟨hu.1.trans h01.le, h1a.le⟩ h01
  have hsub : Icc s0 b ⊆ generatorTimes hd hDp hv hu r₀ hr₀c := by
    rw [htimes, ← hsend_eq]
    exact Icc_subset_Icc_right (min_le_left _ _)
  set U := bondiImage D r a
  set S := deltaP a \ centerLine
  set Uoff := BondiS210.bondiImage D r S
  set gb := bondiGamBar D r a
  set X := bondiX D r φ a
  set gam := bondiGam D Ω r a
  set ps := bondiPsi D r φ a
  set χ : ℝ → ℝ × ℝ := fun s => (s, generatorRadius hd hDp hv hu s r₀)
  set v : ℝ → ℝ := fun s => volumeForm hd hDp hv hu s r₀
  -- Curve values and domain membership on `[s0, b]`
  have hχ_eq : ∀ s (hs : s ∈ generatorTimes hd hDp hv hu r₀ hr₀c),
      χ s = chi hd hDp hv hu r₀ hr₀c s hs := by
    intro s hs
    apply Prod.ext
    · rfl
    · exact generatorRadius_chi hd hΛ hDp hv hu hr₀c hs
  have hχ_mem : ∀ s ∈ Icc s0 b, χ s ∈ U := by
    intro s hs
    have hs' := hsub hs
    obtain ⟨t, ht, rfl⟩ := hs'
    have hs'' : uB D r t ∈ generatorTimes hd hDp hv hu r₀ hr₀c := ⟨t, ht, rfl⟩
    rw [hχ_eq _ hs'', chi_eq_chartMap hd hΛ hDp hv hu hr₀c ht hs'']
    have hV := generatorV_spec hd hDp hv hu hr₀c
    exact mem_image_of_mem _ (mem_deltaP_iff.mpr ⟨hu.1.trans ht.1.1, ht.1.2, hV.1.2, ht.2⟩)
  -- Continuity of `χ`, `v`, and `s ↦ ∂_r ψ(χ s)^2 * v s` on `Icc s0 b`
  have hχ_cont : ContinuousOn χ (Icc s0 b) := by
    refine continuousOn_id.prodMk ?_
    set T : ℝ → ℝ := Function.invFunOn (uB D r) (Icc 0 a)
    have hTc : ContinuousOn T (uB D r '' Icc 0 a) :=
      Gt36P.Chart.gt36_continuousOn_invFunOn isCompact_Icc (uB_continuous hd hDp hΛ ha.le)
        hm'.injOn
    have hTt : ∀ t ∈ Icc 0 a, T (uB D r t) = t := fun t ht => hm'.injOn.leftInvOn_invFunOn ht
    have hs_img : ∀ s ∈ Icc s0 b, s ∈ uB D r '' Icc 0 a := by
      intro s hs
      obtain ⟨t, ht, hts⟩ := hsub hs
      exact ⟨t, ⟨hu.1.trans ht.1.1, ht.2.le⟩, hts⟩
    have hrc : ContinuousOn r D := hd.2.2.2.2.2.1.2.2.2.1.continuousOn
    have hRc : ContinuousOn (fun s => r (T s, v₀)) (Icc s0 b) := by
      refine hrc.comp ((hTc.mono hs_img).prodMk continuousOn_const) (fun s hs => ?_)
      obtain ⟨t, ht, hts⟩ := hsub hs
      have hTs : T s = t := by rw [← hts]; exact hTt t ⟨hu.1.trans ht.1.1, ht.2.le⟩
      rw [hTs]
      exact hDp (mem_deltaP_iff.mpr ⟨hu.1.trans ht.1.1, by rw [← hv₀eq]; exact ht.1.2, hv₀I.2.le, ht.2⟩)
    refine hRc.congr (fun s hs => ?_)
    have hs' := hsub hs
    obtain ⟨t, ht, hts⟩ := hs'
    have hTs : T s = t := by rw [← hts]; exact hTt t ⟨hu.1.trans ht.1.1, ht.2.le⟩
    have hs'' : uB D r t ∈ generatorTimes hd hDp hv hu r₀ hr₀c := ⟨t, ht, rfl⟩
    dsimp only
    rw [hTs, ← hts, generatorRadius_chi hd hΛ hDp hv hu hr₀c hs'',
      chi_on_line hd hΛ hDp hv hu hr₀c ⟨hu.1.trans ht.1.1, ht.2.le⟩ hs'', hv₀eq]
  have hv_cont : ContinuousOn v (Icc s0 b) := by
    intro s hs
    exact (volumeForm_hasDeriv hd hΛ hDp hv hu hr₀c (hsub hs)).continuousWithinAt.mono hsub
  have hf_cont : ContinuousOn (fun s => partialV U ps (χ s) ^ 2 * v s) (Icc s0 b) :=
    (((bondiPsi_partialV_continuousOn (φ := φ) hΛ hd ha hDp hv).comp hχ_cont hχ_mem).pow 2).mul
      hv_cont
  -- Continuity of extended densities on `U` and `Icc s0 b`
  have hgeo := fullBondi_geometric_regularity hΛ hd ha hDp hv
  have hgc : ContinuousOn gb U := hgeo.1.continuousOn
  have hgamc : ContinuousOn gam U := hgeo.2.1.continuousOn
  have hgrc : ContinuousOn (partialV U gb) U := hgeo.2.2
  have hXc : ContinuousOn X U := fun q hq =>
    (bondiX_differentiableWithinAt hΛ hd ha hDp hv hq).continuousWithinAt
  have hXrc : ContinuousOn (partialV U X) U :=
    bondiX_partialV_continuousOn (φ := φ) hΛ hd ha hDp hv
  have hpsrc : ContinuousOn (partialV U ps) U :=
    bondiPsi_partialV_continuousOn (φ := φ) hΛ hd ha hDp hv
  set Pext : ℝ × ℝ → ℝ := fun q => gb q * (3 / 2 * X q + q.2 * partialV U X q) ^ 2
  set Text : ℝ × ℝ → ℝ := fun q =>
    9 / 8 * gb q * X q ^ 2 + 3 / 4 * gb q * q.2 * X q * partialV U X q
  set Rext : ℝ × ℝ → ℝ := fun q =>
    3 / 2 * partialV U gb q * partialV U ps q ^ 2 +
      |Λ| * gam q * q.2 ^ 4 * X q ^ 3 * (3 / 2 * X q + q.2 * partialV U X q)
  have hPc : ContinuousOn Pext U :=
    hgc.mul (((continuousOn_const.mul hXc).add (continuousOn_snd.mul hXrc)).pow 2)
  have hTc : ContinuousOn Text U :=
    ((continuousOn_const.mul hgc).mul (hXc.pow 2)).add
      ((((continuousOn_const.mul hgc).mul continuousOn_snd).mul hXc).mul hXrc)
  have hRc : ContinuousOn Rext U :=
    ((continuousOn_const.mul hgrc).mul (hpsrc.pow 2)).add
      (((((continuousOn_const.mul hgamc).mul (continuousOn_snd.pow 4)).mul (hXc.pow 3)).mul
        ((continuousOn_const.mul hXc).add (continuousOn_snd.mul hXrc))))
  have hD_cont : ContinuousOn (fun s => v s * (-(Pext (χ s) - Text (χ s)) + Rext (χ s))) (Icc s0 b) :=
    hv_cont.mul (((hPc.comp hχ_cont hχ_mem).sub (hTc.comp hχ_cont hχ_mem)).neg.add
      (hRc.comp hχ_cont hχ_mem))
  -- Pointwise derivative on `Ioo s0 b`
  have hderiv : ∀ s ∈ Ioo s0 b, HasDerivAt (fun t => partialV U ps (χ t) ^ 2 * v t)
      (v s * (-(Pext (χ s) - Text (χ s)) + Rext (χ s))) s ∧
      HasDerivAt χ (1, -gb (χ s) / 2) s ∧ 0 < (χ s).2 := by
    intro s hs
    have hsI : s ∈ Icc s0 b := ⟨hs.1.le, hs.2.le⟩
    have hsG : s ∈ generatorTimes hd hDp hv hu r₀ hr₀c := hsub hsI
    have hs_lt_end : s < send := hs.2.trans_le (min_le_left _ _)
    obtain ⟨t, ht, rfl⟩ := hsG
    have htv₀ : t < v₀ := by
      by_contra hge
      have hle : v₀ ≤ t := not_lt.mp hge
      have := hm'.monotoneOn ⟨hu.1.trans hv₀I.1, hv₀I.2.le⟩ ⟨hu.1.trans ht.1.1, ht.2.le⟩ hle
      rw [← hsend_eq] at this
      exact hs_lt_end.not_ge this
    have hpS : (t, v₀) ∈ S := mem_deltaT.mpr ⟨hu.1.trans ht.1.1, htv₀, hv₀I.2.le⟩
    have hχ_pt : χ (uB D r t) = chartMap (uB D r) r (t, v₀) := by
      rw [hχ_eq _ ⟨t, ht, rfl⟩, chi_eq_chartMap hd hΛ hDp hv hu hr₀c ht ⟨t, ht, rfl⟩, hv₀eq]
    have hχ_off : χ (uB D r t) ∈ Uoff := by
      rw [hχ_pt]
      exact ⟨(t, v₀), hpS, rfl⟩
    have hq0 : 0 < (χ (uB D r t)).2 := by
      have h' := hχ_off
      dsimp only [Uoff] at h'
      rw [bondiImage_sdiff_eq hd hDp] at h'
      exact h'.2
    have hnhds : generatorTimes hd hDp hv hu r₀ hr₀c ∈ 𝓝 (uB D r t) := by
      rw [htimes, ← hsend_eq]
      exact Icc_mem_nhds hs.1 hs_lt_end
    have hmap_off : MapsTo χ (Ioo s0 b) Uoff := by
      intro s' hs'
      have hs'G := hsub ⟨hs'.1.le, hs'.2.le⟩
      have hs'_lt : s' < send := hs'.2.trans_le (min_le_left _ _)
      obtain ⟨t', ht', rfl⟩ := hs'G
      have ht'v : t' < v₀ := by
        by_contra hge
        have := hm'.monotoneOn ⟨hu.1.trans hv₀I.1, hv₀I.2.le⟩ ⟨hu.1.trans ht'.1.1, ht'.2.le⟩
          (not_lt.mp hge)
        rw [← hsend_eq] at this
        exact hs'_lt.not_ge this
      rw [hχ_eq _ ⟨t', ht', rfl⟩, chi_eq_chartMap hd hΛ hDp hv hu hr₀c ht' ⟨t', ht', rfl⟩, hv₀eq]
      exact ⟨(t', v₀), mem_deltaT.mpr ⟨hu.1.trans ht'.1.1, ht'v, hv₀I.2.le⟩, rfl⟩
    have hχ_dwithin : HasDerivWithinAt χ (1, -BondiS210.bondiGamBar D r S (χ (uB D r t)) / 2)
        (generatorTimes hd hDp hv hu r₀ hr₀c) (uB D r t) := by
      have htan := chi_tangent hd hΛ hDp hv hu hr₀c ht χ hχ_eq
      rw [hv₀eq] at htan
      have hgb_val : bondiGammabarB D r (t, v₀) = BondiS210.bondiGamBar D r S (χ (uB D r t)) := by
        rw [hχ_pt]
        have hctx := BondiS210.bondi_ctx hΛ hd (deltaT_uniqueDiffOn ha) hDp (deltaP_past (R := R)) hv
        unfold BondiS210.bondiGamBar BondiS210.bondiPullback
        rw [hctx.2.2.1.leftInvOn_invFunOn hpS]
      rwa [hgb_val] at htan
    have hχ_doo : HasDerivWithinAt χ (1, -BondiS210.bondiGamBar D r S (χ (uB D r t)) / 2)
        (Ioo s0 b) (uB D r t) :=
      (hχ_dwithin.hasDerivAt hnhds).hasDerivWithinAt
    have hχAt := hχ_doo.hasDerivAt (isOpen_Ioo.mem_nhds hs)
    have hbr0 := bondi_sdiff_fields hΛ hd ha hDp hv hχ_off
    rw [hbr0.2.1] at hχAt
    refine ⟨?_, hχAt, hq0⟩
    have hv_dwithin : HasDerivWithinAt v
        (-(1 / 2) * partialV Uoff (BondiS210.bondiGamBar D r S) (χ (uB D r t)) * v (uB D r t))
        (generatorTimes hd hDp hv hu r₀ hr₀c) (uB D r t) := by
      have hvd := volumeForm_hasDeriv hd hΛ hDp hv hu hr₀c ⟨t, ht, rfl⟩
      rw [← hχ_eq _ ⟨t, ht, rfl⟩] at hvd
      have hbr := bondi_sdiff_fields hΛ hd ha hDp hv hχ_off
      rwa [← hbr.2.2.2.2.1] at hvd
    have hv_doo : HasDerivWithinAt v
        (-(1 / 2) * partialV Uoff (BondiS210.bondiGamBar D r S) (χ (uB D r t)) * v (uB D r t))
        (Ioo s0 b) (uB D r t) :=
      (hv_dwithin.hasDerivAt hnhds).hasDerivWithinAt
    have hprod := W2c291.mgH1Transport_modelProduct_from_W2 hΛ hd hf hDp (deltaP_past (R := R)) hv
      (deltaT_uniqueDiffOn ha) hs hmap_off hχ_doo hv_doo
    have hprodAt := hprod.hasDerivAt (isOpen_Ioo.mem_nhds hs)
    have hbr := bondi_sdiff_fields hΛ hd ha hDp hv hχ_off
    have hcongr : (fun t => partialV Uoff (scalarPsi (BondiS210.bondiX D r φ S)) (χ t) ^ 2 * v t) =ᶠ[𝓝 (uB D r t)]
        (fun t => partialV U ps (χ t) ^ 2 * v t) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with s' hs'
      have hs'off := hmap_off hs'
      rw [(bondi_sdiff_fields hΛ hd ha hDp hv hs'off).2.2.2.2.2.2.1]
    have hprodAt' := hprodAt.congr_of_eventuallyEq hcongr.symm
    have hw2 := (W2c291.w2IdentityForPsi_of_positiveBondiRegion hΛ hd hf hDp (deltaP_past (R := R)) hv (deltaT_uniqueDiffOn ha)
      (χ (uB D r t)) hχ_off).2
    have hpot : partialV Uoff (partialV Uoff (BondiS210.bondiGamBar D r S)) (χ (uB D r t)) -
        partialV Uoff (BondiS210.bondiGamBar D r S) (χ (uB D r t)) / (χ (uB D r t)).2 =
        |Λ| * BondiS210.bondiGam D Ω r S (χ (uB D r t)) *
          scalarPsi (BondiS210.bondiX D r φ S) (χ (uB D r t)) ^ 2 / (χ (uB D r t)).2 := by
      dsimp only [Uoff, S]
      linear_combination -hw2
    convert hprodAt' using 1
    rw [hpot]
    have hbr2 : BondiS210.bondiGamBar D r S (χ (uB D r t)) = gb (χ (uB D r t)) := hbr.2.1
    have hbr3 : BondiS210.bondiGam D Ω r S (χ (uB D r t)) = gam (χ (uB D r t)) := hbr.2.2.1
    have hbr4 : scalarPsi (BondiS210.bondiX D r φ S) (χ (uB D r t)) = ps (χ (uB D r t)) := hbr.2.2.2.1
    have hbr5 : partialV Uoff (BondiS210.bondiGamBar D r S) (χ (uB D r t)) =
        partialV U gb (χ (uB D r t)) := hbr.2.2.2.2.1
    have hbr7 : partialV Uoff (scalarPsi (BondiS210.bondiX D r φ S)) (χ (uB D r t)) =
        partialV U ps (χ (uB D r t)) := hbr.2.2.2.2.2.2.1
    have hbr8 : partialV Uoff (fun q' => scalarPsi (BondiS210.bondiX D r φ S) q' ^ 2) (χ (uB D r t)) =
        partialV U (fun q' => ps q' ^ 2) (χ (uB D r t)) := hbr.2.2.2.2.2.2.2
    rw [hbr2, hbr3, hbr4, hbr5, hbr7, hbr8]
    have hmemU : χ (uB D r t) ∈ U := hχ_mem _ hsI
    have hP_val : gb (χ (uB D r t)) / (χ (uB D r t)).2 * partialV U ps (χ (uB D r t)) ^ 2 =
        Pext (χ (uB D r t)) := by
      dsimp only [Pext]
      rw [div_mul_eq_mul_div, mul_div_assoc, psi_deriv_sq_div hΛ hd hDp hv hmemU hq0]
    have hT_val : 3 * gb (χ (uB D r t)) / (8 * (χ (uB D r t)).2 ^ 2) *
        partialV U (fun q' => ps q' ^ 2) (χ (uB D r t)) = Text (χ (uB D r t)) := by
      dsimp only [Text]
      have hd2 := (mgH1Transport_density_two hΛ hd ha hDp hv).1 (χ (uB D r t)) hmemU hq0
      calc
        3 * gb (χ (uB D r t)) / (8 * (χ (uB D r t)).2 ^ 2) *
            partialV U (fun q' => ps q' ^ 2) (χ (uB D r t))
          = 3 / 8 * gb (χ (uB D r t)) *
              (partialV U (fun q' => ps q' ^ 2) (χ (uB D r t)) / (χ (uB D r t)).2 ^ 2) := by ring
        _ = 3 / 8 * gb (χ (uB D r t)) *
              (3 * X (χ (uB D r t)) ^ 2 +
                2 * (χ (uB D r t)).2 * X (χ (uB D r t)) * partialV U X (χ (uB D r t))) := by
              rw [hd2]
        _ = _ := by ring
    have hQ_val : ps (χ (uB D r t)) * partialV U ps (χ (uB D r t)) *
        (|Λ| * gam (χ (uB D r t)) * ps (χ (uB D r t)) ^ 2 / (χ (uB D r t)).2) =
        |Λ| * gam (χ (uB D r t)) * (χ (uB D r t)).2 ^ 4 * X (χ (uB D r t)) ^ 3 *
          (3 / 2 * X (χ (uB D r t)) + (χ (uB D r t)).2 * partialV U X (χ (uB D r t))) := by
      have hsq : ps (χ (uB D r t)) ^ 2 = (χ (uB D r t)).2 ^ 3 * X (χ (uB D r t)) ^ 2 :=
        bondiPsi_sq (D := D) (r := r) (φ := φ) (a := a) hq0.le
      have hpeq := bondiPsi_partialV_eq (φ := φ) hΛ hd ha hDp hv hmemU
      have h32 : (χ (uB D r t)).2 ^ (3 / 2 : ℝ) =
          (χ (uB D r t)).2 * (χ (uB D r t)).2 ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_one_add' hq0.le (by norm_num)]; norm_num
      have h12 : ((χ (uB D r t)).2 ^ (1 / 2 : ℝ)) ^ 2 = (χ (uB D r t)).2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]; norm_num
      have hps_eq : ps (χ (uB D r t)) =
          (χ (uB D r t)).2 * (χ (uB D r t)).2 ^ (1 / 2 : ℝ) * X (χ (uB D r t)) := by
        dsimp only [ps, bondiPsi]
        rw [h32]
      rw [hpeq, hsq, h32, hps_eq]
      have hr0 := hq0.ne'
      calc
        (χ (uB D r t)).2 * (χ (uB D r t)).2 ^ (1 / 2 : ℝ) * X (χ (uB D r t)) *
            (3 / 2 * (χ (uB D r t)).2 ^ (1 / 2 : ℝ) * X (χ (uB D r t)) +
              (χ (uB D r t)).2 * (χ (uB D r t)).2 ^ (1 / 2 : ℝ) *
                partialV U X (χ (uB D r t))) *
            (|Λ| * gam (χ (uB D r t)) * ((χ (uB D r t)).2 ^ 3 * X (χ (uB D r t)) ^ 2) /
              (χ (uB D r t)).2)
          = |Λ| * gam (χ (uB D r t)) * (χ (uB D r t)).2 ^ 3 *
              (((χ (uB D r t)).2 ^ (1 / 2 : ℝ)) ^ 2) * X (χ (uB D r t)) ^ 3 *
              (3 / 2 * X (χ (uB D r t)) + (χ (uB D r t)).2 * partialV U X (χ (uB D r t))) := by
            field_simp
        _ = _ := by rw [h12]; ring
    dsimp only [Rext]
    rw [← hQ_val, neg_div, neg_mul, hP_val, hT_val]
    ring

  have hgb1 : ∀ s ∈ Icc s0 b, 1 ≤ gb (χ s) := by
    intro s hs
    obtain ⟨p, hp, he⟩ := hχ_mem s hs
    have hh := (mgGeom_noC3 hΛ hρ₀ hm hd ha hDp hv p hp
      ((mem_deltaP_iff.mp hp).2.2.1.trans ha2)).2.1.1
    rwa [he] at hh
  have hrad : ∀ s ∈ Ioo s0 b, HasDerivAt (fun t => (χ t).2) (-gb (χ s) / 2) s := by
    intro s hs
    exact (hasFDerivAt_snd (p := χ s)).comp_hasDerivAt s (hderiv s hs).2.1
  have hradb : 0 ≤ (χ b).2 := by
    obtain ⟨p, hp, he⟩ := hχ_mem b ⟨hs0b.le, le_rfl⟩
    rw [← he]
    exact (hd.2.2.2.2.2.2.1 p (hDp hp)).1
  have hwi := (mgH1Imp_generatorWeight_integrable hs0b hρ hρ1 hχ_cont.snd hradb hrad
    (fun s hs => by have hh := hgb1 s ⟨hs.1.le,hs.2.le⟩; linarith)).2
  have hwdc : ContinuousOn (fun s => v s *
      (-(1 - ρ / 2) * Pext (χ s) + Text (χ s) + Rext (χ s))) (Icc s0 b) :=
    hv_cont.mul (((continuousOn_const.mul (hPc.comp hχ_cont hχ_mem)).add
      (hTc.comp hχ_cont hχ_mem)).add (hRc.comp hχ_cont hχ_mem))
  have hwdi := hwi.mul_continuousOn (by have hh := hwdc; rwa [uIcc_of_le hs0b.le])
  have hwd : ∀ s ∈ Ioo s0 b, HasDerivAt
      (fun t => (χ t).2 ^ (-ρ) * partialV U ps (χ t) ^ 2 * v t)
      ((χ s).2 ^ (-ρ) * (v s *
        (-(1 - ρ / 2) * Pext (χ s) + Text (χ s) + Rext (χ s)))) s := by
    intro s hs
    have hpos := (hderiv s hs).2.2
    have hh := ((hrad s hs).rpow_const (p := -ρ) (Or.inl hpos.ne')).mul (hderiv s hs).1
    have hp : (χ s).2 ^ (-ρ - 1) = (χ s).2 ^ (-ρ) / (χ s).2 := by
      rw [sub_eq_add_neg, Real.rpow_add hpos, Real.rpow_neg_one, div_eq_mul_inv]
    have he := (div_eq_iff hpos.ne').mp (psi_deriv_sq_div (φ := φ) hΛ hd hDp hv
      (hχ_mem s ⟨hs.1.le,hs.2.le⟩) hpos)
    convert hh using 1
    · funext t; simp only [Pi.mul_apply]; ring
    · rw [hp, he]
      dsimp only [Pext]
      field_simp [hpos.ne']
      ring
  have hwfc : ContinuousOn (fun t => (χ t).2 ^ (-ρ) * partialV U ps (χ t) ^ 2 * v t) (Icc s0 b) :=
    ((mgH1Imp_weightedJet_continuousOn hΛ hd ha hDp hv hρ1).comp hχ_cont hχ_mem).mul hv_cont
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs0b.le hwfc hwd hwdi
  symm
  convert hh using 1
  apply intervalIntegral.integral_congr
  intro s hs
  ring

end CriticalCollapse.Mgi284

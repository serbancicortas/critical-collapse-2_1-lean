module

public import CriticalCollapse.Proofs.Mgp282.H1TransportModel
public import CriticalCollapse.Proofs.Mgp282.H1Centre
public import CriticalCollapse.Proofs.Mgp282.FullBondiRegularity
public import CriticalCollapse.Proofs.Mgv242.Main
public import CriticalCollapse.Proofs.Mgv242.Split
public import CriticalCollapse.Proofs.Mgv242.QuarticIntegrated
public import CriticalCollapse.Proofs.Mixed204.W3vSecond

@[expose] public section
namespace CriticalCollapse.Mgh1290
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mixed204

section Bridge

variable {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
  {Ω r φ : ℝ × ℝ → ℝ} {a : ℝ}
variable (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ) (ha : 0 < a)
  (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q)
include hΛ hd ha hDp hv

omit hΛ hd ha hDp hv in
/-- `Δ_p(a)` is past-closed in `domainOfDependence R`. -/
lemma deltaP_past :
    ∀ p ∈ deltaP a, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ deltaP a := by
  intro p hp q hq hq1 hq2
  rw [mem_deltaP_iff] at hp ⊢
  exact ⟨hq.1, hq.2.1, hq2.trans hp.2.2.1, hq1.trans_lt hp.2.2.2⟩

omit hΛ ha hv in
/-- The off-centre Bondi image `Φ(Δ_p(a) \ Γ)` is `Φ(Δ_p(a)) ∩ (q.2 > 0)`. -/
lemma bondiImage_sdiff_eq :
    BondiS210.bondiImage D r (deltaP a \ centerLine) =
      bondiImage D r a ∩ {q : ℝ × ℝ | 0 < q.2} := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hz := hd.2.2.2.2.2.2.1 p (hDp hp.1)
    exact ⟨⟨p, hp.1, rfl⟩, lt_of_le_of_ne hz.1 (fun h0 => hp.2 (hz.2.mp h0.symm))⟩
  · rintro ⟨⟨p, hp, rfl⟩, hq0⟩
    have hpnot : p ∉ centerLine := by
      intro hmem
      have hz := (hd.2.2.2.2.2.2.1 p (hDp hp)).2.mpr hmem
      exact hq0.ne' (show r p = 0 from hz)
    exact ⟨p, ⟨hp, hpnot⟩, rfl⟩

omit hΛ ha hv in
/-- Near any off-centre Bondi point, the off-centre Bondi domain and the full Bondi domain
agree as sets. -/
lemma bondiImage_sdiff_eventuallyEq {q : ℝ × ℝ}
    (hq : q ∈ BondiS210.bondiImage D r (deltaP a \ centerLine)) :
    BondiS210.bondiImage D r (deltaP a \ centerLine) =ᶠ[𝓝 q] bondiImage D r a := by
  have hq' := hq
  rw [bondiImage_sdiff_eq hd hDp] at hq' ⊢
  exact Filter.inter_eventuallyEqSet_left.mpr
    (Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_snd).mem_nhds hq'.2)
      (fun _ hx _ => hx))

/-- On the off-centre Bondi domain `Uoff`, `BondiS210.bondiPullback` and `Cont180.bondiPullback`
agree for every function `F`. -/
lemma bondiPullback_sdiff_eqOn (F : ℝ × ℝ → ℝ) :
    EqOn (BondiS210.bondiPullback D r (deltaP a \ centerLine) F)
      (bondiPullback D r a F) (BondiS210.bondiImage D r (deltaP a \ centerLine)) := by
  have hctx := BondiS210.bondi_ctx hΛ hd (deltaT_uniqueDiffOn ha) hDp (deltaP_past (R := R)) hv
  have hctx0 := bondi_ctx hΛ hd ha hDp hv
  rintro _ ⟨p, hp, rfl⟩
  unfold BondiS210.bondiPullback bondiPullback
  rw [hctx.2.2.1.leftInvOn_invFunOn hp, hctx0.2.2.1.leftInvOn_invFunOn hp.1]

/-- All scalar and geometric Bondi fields (`X`, `γ̄`, `γ`, `ψ`) and their partials on the
off-centre Bondi domain `Uoff` agree with those on the full Bondi domain `U` at every `q ∈ Uoff`. -/
lemma bondi_sdiff_fields {q : ℝ × ℝ}
    (hq : q ∈ BondiS210.bondiImage D r (deltaP a \ centerLine)) :
    let S := deltaP a \ centerLine
    let Uoff := BondiS210.bondiImage D r S
    let U := bondiImage D r a
    BondiS210.bondiX D r φ S q = bondiX D r φ a q ∧
    BondiS210.bondiGamBar D r S q = bondiGamBar D r a q ∧
    BondiS210.bondiGam D Ω r S q = bondiGam D Ω r a q ∧
    scalarPsi (BondiS210.bondiX D r φ S) q = bondiPsi D r φ a q ∧
    partialV Uoff (BondiS210.bondiGamBar D r S) q = partialV U (bondiGamBar D r a) q ∧
    partialV Uoff (partialV Uoff (BondiS210.bondiGamBar D r S)) q =
      partialV U (partialV U (bondiGamBar D r a)) q ∧
    partialV Uoff (scalarPsi (BondiS210.bondiX D r φ S)) q = partialV U (bondiPsi D r φ a) q ∧
    partialV Uoff (fun t => scalarPsi (BondiS210.bondiX D r φ S) t ^ 2) q =
      partialV U (fun t => bondiPsi D r φ a t ^ 2) q := by
  dsimp only
  set S := deltaP a \ centerLine
  set Uoff := BondiS210.bondiImage D r S
  set U := bondiImage D r a
  have hUeq : ∀ {q' : ℝ × ℝ}, q' ∈ Uoff → Uoff =ᶠ[𝓝 q'] U := fun hq' =>
    bondiImage_sdiff_eventuallyEq hd hDp hq'
  have hXeq : EqOn (BondiS210.bondiX D r φ S) (bondiX D r φ a) Uoff := by
    intro q' hq'
    unfold BondiS210.bondiX bondiX partialV
    have hpe : BondiS210.bondiPullback D r S φ =ᶠ[𝓝[Uoff] q'] bondiPullback D r a φ := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact bondiPullback_sdiff_eqOn hΛ hd ha hDp hv φ hy
    rw [hpe.fderivWithin_eq (bondiPullback_sdiff_eqOn hΛ hd ha hDp hv φ hq'),
      fderivWithin_congr_set (hUeq hq')]
  have hgb_eq : EqOn (BondiS210.bondiGamBar D r S) (bondiGamBar D r a) Uoff :=
    bondiPullback_sdiff_eqOn hΛ hd ha hDp hv (bondiGammabarB D r)
  have hgam_eq : EqOn (BondiS210.bondiGam D Ω r S) (bondiGam D Ω r a) Uoff :=
    bondiPullback_sdiff_eqOn hΛ hd ha hDp hv (bondiGammaB D Ω r)
  have hpsi_eq : EqOn (scalarPsi (BondiS210.bondiX D r φ S)) (bondiPsi D r φ a) Uoff := by
    intro q' hq'
    unfold scalarPsi bondiPsi
    rw [hXeq hq']
  have hpartialV_eq : ∀ {f g : ℝ × ℝ → ℝ}, EqOn f g Uoff → ∀ {q' : ℝ × ℝ}, q' ∈ Uoff →
      partialV Uoff f q' = partialV U g q' := by
    intro f g hfg q' hq'
    unfold partialV
    have hfg' : f =ᶠ[𝓝[Uoff] q'] g := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact hfg hy
    rw [hfg'.fderivWithin_eq (hfg hq'), fderivWithin_congr_set (hUeq hq')]
  have hgbr_eq : EqOn (partialV Uoff (BondiS210.bondiGamBar D r S))
      (partialV U (bondiGamBar D r a)) Uoff := fun q' hq' => hpartialV_eq hgb_eq hq'
  refine ⟨hXeq hq, hgb_eq hq, hgam_eq hq, hpsi_eq hq, hgbr_eq hq,
    hpartialV_eq hgbr_eq hq, hpartialV_eq hpsi_eq hq,
    hpartialV_eq (fun q' hq' => by simp only [hpsi_eq hq']) hq⟩

end Bridge

section GeneratorTransport

variable {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
  {Ω r φ : ℝ × ℝ → ℝ} {a : ℝ}
variable (hΛ : Λ < 0)
  (hd : IsDevelopment k Λ R φd D Ω r φ) (hf : ContDiffOn ℝ 3 φd (Icc 0 R))
  (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q)
  {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a) {r₁ : ℝ} (hr₁ : r₁ ∈ Ioc 0 (r (u₀, a)))
  {u₁ : ℝ} (h01 : u₀ < u₁) (h1a : u₁ < a)
  (h1v : u₁ ≤ generatorV hd hDp hv hu r₁ ⟨hr₁.1.le, hr₁.2⟩)
include hΛ hd hf hDp hv hu hr₁ h01 h1a h1v

omit h1v in
/-- Along any interior generator `r₀ ∈ (0, r₁)`, integrating the ψ/Jacobian product transport
formula on `[u_B(u₀), min (u_Γ(r₀)) (u_B(u₁))]` yields the generator-wise transport identity
using the continuous extensions of the bulk densities. -/
lemma generator_transport_integrated {r₀ : ℝ} (hr₀ : r₀ ∈ Ioo 0 r₁) :
    let U := bondiImage D r a
    let gb := bondiGamBar D r a
    let X := bondiX D r φ a
    let gam := bondiGam D Ω r a
    let ps := bondiPsi D r φ a
    let s0 := uB D r u₀
    let b := min (generatorEndTime D r u₀ a r₀) (uB D r u₁)
    let Pext : ℝ × ℝ → ℝ := fun q => gb q * (3 / 2 * X q + q.2 * partialV U X q) ^ 2
    let Text : ℝ × ℝ → ℝ := fun q =>
      9 / 8 * gb q * X q ^ 2 + 3 / 4 * gb q * q.2 * X q * partialV U X q
    let Rext : ℝ × ℝ → ℝ := fun q =>
      3 / 2 * partialV U gb q * partialV U ps q ^ 2 +
        |Λ| * gam q * q.2 ^ 4 * X q ^ 3 * (3 / 2 * X q + q.2 * partialV U X q)
    partialV U ps (b, generatorRadius hd hDp hv hu b r₀) ^ 2 * volumeForm hd hDp hv hu b r₀ +
      ∫ s in s0..b, volumeForm hd hDp hv hu s r₀ *
        (Pext (s, generatorRadius hd hDp hv hu s r₀) -
          Text (s, generatorRadius hd hDp hv hu s r₀)) =
      partialV U ps (s0, generatorRadius hd hDp hv hu s0 r₀) ^ 2 * volumeForm hd hDp hv hu s0 r₀ +
        ∫ s in s0..b, volumeForm hd hDp hv hu s r₀ *
          Rext (s, generatorRadius hd hDp hv hu s r₀) := by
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
      (v s * (-(Pext (χ s) - Text (χ s)) + Rext (χ s))) s := by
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
    have hprod := mgH1Transport_modelProduct hΛ hd hf hDp (deltaP_past (R := R)) hv
      (deltaT_uniqueDiffOn ha) hs hmap_off hχ_doo hv_doo
    have hprodAt := hprod.hasDerivAt (isOpen_Ioo.mem_nhds hs)
    have hbr := bondi_sdiff_fields hΛ hd ha hDp hv hχ_off
    have hcongr : (fun t => partialV Uoff (scalarPsi (BondiS210.bondiX D r φ S)) (χ t) ^ 2 * v t) =ᶠ[𝓝 (uB D r t)]
        (fun t => partialV U ps (χ t) ^ 2 * v t) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with s' hs'
      have hs'off := hmap_off hs'
      rw [(bondi_sdiff_fields hΛ hd ha hDp hv hs'off).2.2.2.2.2.2.1]
    have hprodAt' := hprodAt.congr_of_eventuallyEq hcongr.symm
    have hw2 := (w2IdentityForPsi hΛ hd hf hDp (deltaP_past (R := R)) hv (deltaT_uniqueDiffOn ha)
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
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs0b.le hf_cont hderiv
    (hD_cont.intervalIntegrable_of_Icc hs0b.le)
  have hvP_i : IntervalIntegrable (fun s => v s * (Pext (χ s) - Text (χ s))) volume s0 b :=
    (hv_cont.mul ((hPc.comp hχ_cont hχ_mem).sub (hTc.comp hχ_cont hχ_mem))).intervalIntegrable_of_Icc
      hs0b.le
  have hvR_i : IntervalIntegrable (fun s => v s * Rext (χ s)) volume s0 b :=
    (hv_cont.mul (hRc.comp hχ_cont hχ_mem)).intervalIntegrable_of_Icc hs0b.le
  have hadd : (∫ s in s0..b, v s * (-(Pext (χ s) - Text (χ s)) + Rext (χ s))) =
      -(∫ s in s0..b, v s * (Pext (χ s) - Text (χ s))) +
        ∫ s in s0..b, v s * Rext (χ s) := by
    rw [add_comm, ← sub_eq_add_neg, ← intervalIntegral.integral_sub hvR_i hvP_i]
    exact intervalIntegral.integral_congr (fun s _ => by ring)
  rw [hadd] at hFTC
  dsimp only [χ, v] at hFTC
  linarith only [hFTC]

end GeneratorTransport

section Assembly

variable {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
  {Ω r φ : ℝ × ℝ → ℝ} {a : ℝ}
variable (hΛ : Λ < 0)
  (hd : IsDevelopment k Λ R φd D Ω r φ) (hf : ContDiffOn ℝ 3 φd (Icc 0 R))
  (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q)
  {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a) {r₁ : ℝ} (hr₁ : r₁ ∈ Ioc 0 (r (u₀, a)))
  {u₁ : ℝ} (h01 : u₀ ≤ u₁) (h1a : u₁ < a)
  (h1v : u₁ ≤ generatorV hd hDp hv hu r₁ ⟨hr₁.1.le, hr₁.2⟩)
include hΛ hd hDp hv hu hr₁ h01 h1a h1v

/-- Generators that arrive at `Γ` on or before `u₁` (`r₀ ∈ [0, r(u₀, u₁)]`) satisfy
`min (u_Γ(r₀)) (u_B(u₁)) = u_Γ(r₀)` and contribute `0` at arrival because `∂_r ψ = 0` at `Γ`. -/
lemma arrival_contribution_zero {r₀ : ℝ} (hr₀ : r₀ ∈ Icc 0 (r (u₀, u₁))) :
    let b := min (generatorEndTime D r u₀ a r₀) (uB D r u₁)
    b = generatorEndTime D r u₀ a r₀ ∧
    partialV (bondiImage D r a) (bondiPsi D r φ a)
      (b, generatorRadius hd hDp hv hu b r₀) ^ 2 * volumeForm hd hDp hv hu b r₀ = 0 := by
  have ha : 0 < a := hu.1.trans_lt hu.2
  have hv₁ := generatorV_spec hd hDp hv hu ⟨hr₁.1.le, hr₁.2⟩
  have hr_le : r (u₀, u₁) ≤ r₁ := by
    rw [← hv₁.2]
    exact (radius_slice_strictMono hd hDp hv hu).monotoneOn ⟨h01, h1a.le⟩ hv₁.1 h1v
  have hr₀' : r₀ ∈ Icc 0 (r (u₀, a)) := ⟨hr₀.1, hr₀.2.trans (hr_le.trans hr₁.2)⟩
  have hm' := uB_strictMono hd hDp hΛ ha.le
  have hS := sliceInverse_spec hd hDp hv hu hr₀'
  have hVle : sliceInverse r u₀ a r₀ ≤ u₁ := by
    by_contra hlt
    have hgt : u₁ < sliceInverse r u₀ a r₀ := lt_of_not_ge hlt
    have hlt2 := radius_slice_strictMono hd hDp hv hu ⟨h01, h1a.le⟩ hS.1 hgt
    dsimp only at hlt2
    rw [hS.2] at hlt2
    exact (not_lt_of_ge hr₀.2) hlt2
  have hb_le : generatorEndTime D r u₀ a r₀ ≤ uB D r u₁ := by
    unfold generatorEndTime
    exact hm'.monotoneOn ⟨hu.1.trans hS.1.1, hS.1.2⟩ ⟨hu.1.trans h01, h1a.le⟩ hVle
  have hb_eq : min (generatorEndTime D r u₀ a r₀) (uB D r u₁) = generatorEndTime D r u₀ a r₀ :=
    min_eq_left hb_le
  refine ⟨hb_eq, ?_⟩
  rw [hb_eq]
  set b := generatorEndTime D r u₀ a r₀
  have hχ_mem : (b, generatorRadius hd hDp hv hu b r₀) ∈ bondiImage D r a ∧
      (b, generatorRadius hd hDp hv hu b r₀).2 = 0 := by
    rcases eq_or_lt_of_le hr₀.1 with rfl | hr₀pos
    · have hz0 : r (u₀, u₀) = 0 :=
        (hd.2.2.2.2.2.2.1 _ (slice_mem hDp hu ⟨le_rfl, hu.2.le⟩)).2.mpr rfl
      have hV0 : sliceInverse r u₀ a 0 = u₀ := by
        have h0 := sliceInverse_spec hd hDp hv hu ⟨le_rfl, hr₁.1.le.trans hr₁.2⟩
        exact (radius_slice_strictMono hd hDp hv hu).injOn h0.1 ⟨le_rfl, hu.2.le⟩ (h0.2.trans hz0.symm)
      have hb0 : b = uB D r u₀ := by
        dsimp only [b]; unfold generatorEndTime; rw [hV0]
      rw [hb0]
      have hs0 := generatorTimes_start hd hDp hv hu hr₀'
      rw [generatorRadius_chi hd hΛ hDp hv hu hr₀' hs0, chi_start hd hΛ hDp hv hu hr₀']
      exact ⟨⟨(u₀, u₀), mem_deltaP_iff.mpr ⟨hu.1, le_rfl, hu.2.le, hu.2⟩, by simp [chartMap, hz0]⟩, rfl⟩
    · have hr₀I : r₀ ∈ Ico 0 (r (u₀, a)) :=
        ⟨hr₀.1, hr₀.2.trans_lt (radius_slice_strictMono hd hDp hv hu
          ⟨h01, h1a.le⟩ ⟨hu.2.le, le_rfl⟩ h1a)⟩
      obtain ⟨v, hvI, hveq, htimes, ⟨hs, hchi⟩, -⟩ :=
        mgDomain_interiorGenerator hd hΛ hDp hv hu hr₀I
      have hb_eq' : b = uB D r v := by
        dsimp only [b]; unfold generatorEndTime
        rw [← generatorV_eq_sliceInverse hd hDp hv hu hr₀', hveq]
      rw [hb_eq']
      rw [generatorRadius_chi hd hΛ hDp hv hu hr₀' hs, congrArg Prod.snd hchi]
      exact ⟨⟨(v, v), mem_deltaP_iff.mpr ⟨hu.1.trans hvI.1, le_rfl, hvI.2.le, hvI.2⟩,
        by simp [chartMap, (hd.2.2.2.2.2.2.1 _ (hDp (diag_mem_deltaP ⟨hu.1.trans hvI.1, hvI.2⟩))).2.mpr rfl]⟩, rfl⟩
  have hzero := (mgH1Transport_centre hΛ hd ha hDp hv hχ_mem.1 hχ_mem.2).1
  rw [hzero]
  ring

/-- For `E` continuous on `Φ(Δ_p)`, the generator-wise integral `r₀ ↦ ∫ s in u_B(u₀)..min(u_Γ(r₀), u_B(u₁)), E(χ(s,r₀)) v(s,r₀)` is `IntervalIntegrable` on `[0, r₁]`, and its integral over `[0, r₁]` equals `∬ E dVol`. -/
lemma generator_dVol_integrable {E : ℝ × ℝ → ℝ} (hE : ContinuousOn E (bondiImage D r a)) :
    IntervalIntegrable
      (fun r₀ => ∫ s in (uB D r u₀)..(min (generatorEndTime D r u₀ a r₀) (uB D r u₁)),
        E (s, generatorRadius hd hDp hv hu s r₀) * volumeForm hd hDp hv hu s r₀)
      volume 0 r₁ ∧
    (∫ r₀ in (0 : ℝ)..r₁, ∫ s in (uB D r u₀)..(min (generatorEndTime D r u₀ a r₀) (uB D r u₁)),
        E (s, generatorRadius hd hDp hv hu s r₀) * volumeForm hd hDp hv hu s r₀) =
      ∫ s in (uB D r u₀)..(uB D r u₁),
        ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s r₁, E (s, y) := by
  have ha : 0 < a := hu.1.trans_lt hu.2
  have hm' := uB_strictMono hd hDp hΛ ha.le
  set s0 := uB D r u₀
  set s1 := uB D r u₁
  have hs01 : s0 ≤ s1 := hm'.monotoneOn ⟨hu.1, hu.2.le⟩ ⟨hu.1.trans h01, h1a.le⟩ h01
  set v₁ := generatorV hd hDp hv hu r₁ ⟨hr₁.1.le, hr₁.2⟩
  have h1v' : u₁ ≤ sliceInverse r u₀ a r₁ := by
    rwa [← generatorV_eq_sliceInverse hd hDp hv hu ⟨hr₁.1.le, hr₁.2⟩]
  have hEtrunc : ContinuousOn E (truncatedDomain D r u₀ u₁ (sliceInverse r u₀ a r₁)) := by
    refine hE.mono ?_
    rintro _ ⟨⟨t, v⟩, ⟨ht0, ht1, htv, hv1⟩, rfl⟩
    have hV1 := sliceInverse_spec hd hDp hv hu ⟨hr₁.1.le, hr₁.2⟩
    exact mem_image_of_mem _ (mem_deltaP_iff.mpr ⟨hu.1.trans ht0, htv, hv1.trans hV1.1.2, ht1.trans_lt h1a⟩)
  have hdVol := dVol_iterated hd hΛ hDp hv hu hr₁ h01 h1a h1v' hEtrunc
  -- Build the same Fubini rectangle `Om` to obtain `IntervalIntegrable` in `r₀`
  set F : ℝ → ℝ → ℝ := fun x s =>
    E (s, generatorRadius hd hDp hv hu s x) * volumeForm hd hDp hv hu s x
  set Om : Set (ℝ × ℝ) := (Icc 0 r₁ ×ˢ Icc s0 s1) ∩ {p | p.2 ≤ generatorEndTime D r u₀ a p.1}
  set Q : ℝ → ℝ → ℝ := fun x s => Om.indicator (fun p => F p.1 p.2) (x, s)
  have hI01 : Icc 0 r₁ ⊆ Icc 0 (r (u₀, a)) := Icc_subset_Icc_right hr₁.2
  have hOm_facts : ∀ x s, (x, s) ∈ Om → ∃ t ∈ Icc u₀ u₁, uB D r t = s ∧
      r (u₀, t) ≤ x ∧ x ∈ Icc 0 r₁ := by
    rintro x s ⟨⟨hx, hs⟩, hse⟩
    obtain ⟨t, ht, hts⟩ := uB_exists_time hd hΛ hDp hv hu h01 h1a hs
    refine ⟨t, ht, hts, ?_, hx⟩
    have htI : t ∈ Ico u₀ a := ⟨ht.1, ht.2.trans_lt h1a⟩
    rw [← endTime_le_iff hd hΛ hDp hv hu htI (hI01 hx), hts]
    exact hse
  have hOm_closed : IsClosed Om := by
    have hc : ContinuousOn (fun p : ℝ × ℝ => generatorEndTime D r u₀ a p.1 - p.2)
        (Icc 0 r₁ ×ˢ Icc s0 s1) :=
      ((endTime_continuousOn hd hΛ hDp hv hu).comp continuousOn_fst
        (fun p hp => hI01 hp.1)).sub continuousOn_snd
    have := hc.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_Icc)
      (isClosed_Ici (a := (0 : ℝ)))
    convert this using 2
    ext p
    simp [sub_nonneg]
  have hOm_compact : IsCompact Om :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hOm_closed inter_subset_left
  have hFc : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) Om := by
    set T : ℝ → ℝ := Function.invFunOn (uB D r) (Icc 0 a)
    have hTc : ContinuousOn T (uB D r '' Icc 0 a) :=
      Gt36P.Chart.gt36_continuousOn_invFunOn isCompact_Icc (uB_continuous hd hDp hΛ ha.le)
        hm'.injOn
    have hTt : ∀ t ∈ Icc 0 a, T (uB D r t) = t := fun t ht => hm'.injOn.leftInvOn_invFunOn ht
    have hs_img : ∀ p ∈ Om, p.2 ∈ uB D r '' Icc 0 a := by
      rintro ⟨x, s⟩ hp
      obtain ⟨t, ht, hts, -⟩ := hOm_facts x s hp
      exact ⟨t, ⟨hu.1.trans ht.1, (ht.2.trans_lt h1a).le⟩, hts⟩
    have hVc : ContinuousOn (sliceInverse r u₀ a) (Icc 0 (r (u₀, a))) :=
      sliceInverse_continuousOn hd hΛ hDp hv hu
    have hcT : ContinuousOn (fun p : ℝ × ℝ => T p.2) Om := hTc.comp continuousOn_snd hs_img
    have hcV : ContinuousOn (fun p : ℝ × ℝ => sliceInverse r u₀ a p.1) Om :=
      hVc.comp continuousOn_fst (fun p hp => hI01 hp.1.1)
    have hmapD : ∀ p ∈ Om, (T p.2, sliceInverse r u₀ a p.1) ∈ deltaP a ∧
        (u₀, sliceInverse r u₀ a p.1) ∈ deltaP a ∧
        (p.2, r (T p.2, sliceInverse r u₀ a p.1)) ∈ bondiImage D r a := by
      rintro ⟨x, s⟩ hp
      obtain ⟨t, ht, hts, hxt, hx⟩ := hOm_facts x s hp
      have htI : t ∈ Ico u₀ a := ⟨ht.1, ht.2.trans_lt h1a⟩
      have hTs : T s = t := by rw [← hts]; exact hTt t ⟨hu.1.trans ht.1, htI.2.le⟩
      have hx' : x ∈ Icc (r (u₀, t)) (r (u₀, a)) := ⟨hxt, hr₁.2.trans' hx.2⟩
      obtain ⟨hp1, hp2⟩ := label_mem_deltaP hd hΛ hDp hv hu htI hx'
      refine ⟨by simpa [hTs] using hp1, hp2, ?_⟩
      simp only [hTs]
      exact ⟨(t, sliceInverse r u₀ a x), by simpa [hTs] using hp1, by simp [chartMap, hts]⟩
    have hAc : ContinuousOn (partialV D r) D := fun p hp =>
      (Cont180.dn_dA hd.2.2.2.2.2.1 hp).continuousWithinAt
    have hrc : ContinuousOn r D := hd.2.2.2.2.2.1.2.2.2.1.continuousOn
    have c1 : ContinuousOn (fun p : ℝ × ℝ => (p.2, r (T p.2, sliceInverse r u₀ a p.1))) Om :=
      continuousOn_snd.prodMk (hrc.comp (hcT.prodMk hcV) (fun p hp => hDp (hmapD p hp).1))
    have cE := hE.comp c1 (fun p hp => (hmapD p hp).2.2)
    have cA1 : ContinuousOn (fun p : ℝ × ℝ => partialV D r (T p.2, sliceInverse r u₀ a p.1)) Om :=
      hAc.comp (hcT.prodMk hcV) (fun p hp => hDp (hmapD p hp).1)
    have cA2 : ContinuousOn (fun p : ℝ × ℝ => partialV D r (u₀, sliceInverse r u₀ a p.1)) Om :=
      hAc.comp (continuousOn_const.prodMk hcV) (fun p hp => hDp (hmapD p hp).2.1)
    have cG := cE.mul (cA1.div cA2 (fun p hp => (hv _ (hmapD p hp).2.1).ne'))
    refine cG.congr ?_
    rintro ⟨x, s⟩ hp
    obtain ⟨t, ht, hts, hxt, hx⟩ := hOm_facts x s hp
    have htI : t ∈ Ico u₀ a := ⟨ht.1, ht.2.trans_lt h1a⟩
    have hTs : T s = t := by rw [← hts]; exact hTt t ⟨hu.1.trans ht.1, htI.2.le⟩
    have hx' : x ∈ Icc (r (u₀, t)) (r (u₀, a)) := ⟨hxt, hr₁.2.trans' hx.2⟩
    show F x s = E (s, r (T s, _)) * (partialV D r (T s, _) / partialV D r (u₀, _))
    rw [hTs]
    simp only [F]
    rw [generatorRadius_eq' hd hΛ hDp hv hu hts.symm htI hx',
      volumeForm_eq' hd hΛ hDp hv hu hts.symm htI hx']
  have hQint : Integrable (Function.uncurry Q) volume := by
    have h1 : Function.uncurry Q = Om.indicator (fun p : ℝ × ℝ => F p.1 p.2) := by
      funext ⟨x, s⟩; rfl
    rw [h1, integrable_indicator_iff hOm_closed.measurableSet]
    exact hFc.integrableOn_compact hOm_compact
  have hint_x : Integrable (fun x => ∫ s, Q x s) volume := by
    have : Integrable (Function.uncurry Q) ((volume : Measure ℝ).prod volume) := by
      rw [← Measure.volume_eq_prod]; exact hQint
    exact this.integral_prod_left
  refine ⟨?_, hdVol⟩
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr₁.1.le]
  refine hint_x.integrableOn.congr_fun (fun x hx => ?_) measurableSet_Ioc
  have hx' : x ∈ Icc 0 r₁ := ⟨hx.1.le, hx.2⟩
  have hxI := hI01 hx'
  have hVx := sliceInverse_spec hd hDp hv hu hxI
  have hmin : s0 ≤ min (generatorEndTime D r u₀ a x) s1 := by
    refine le_min ?_ hs01
    exact hm'.monotoneOn ⟨hu.1, hu.2.le⟩ ⟨hu.1.trans hVx.1.1, hVx.1.2⟩ hVx.1.1
  have e1 : ∫ s, Q x s =
      ∫ s in Icc s0 s1, (Iic (generatorEndTime D r u₀ a x)).indicator (F x) s := by
    have hQsub : ∀ s, Q x s =
        ((Icc s0 s1).indicator (fun s => (Iic (generatorEndTime D r u₀ a x)).indicator (F x) s)) s := by
      intro s
      by_cases hs : s ∈ Icc s0 s1
      · rw [indicator_of_mem hs]
        by_cases hse : s ≤ generatorEndTime D r u₀ a x
        · have hmem : (x, s) ∈ Om := ⟨⟨hx', hs⟩, hse⟩
          show Om.indicator (fun p : ℝ × ℝ => F p.1 p.2) (x, s) = _
          rw [indicator_of_mem hmem, indicator_of_mem (show s ∈ Iic _ from hse)]
        · have hmem : (x, s) ∉ Om := fun h => hse h.2
          show Om.indicator (fun p : ℝ × ℝ => F p.1 p.2) (x, s) = _
          rw [indicator_of_notMem hmem, indicator_of_notMem (show s ∉ Iic _ from hse)]
      · rw [indicator_of_notMem hs]
        have hmem : (x, s) ∉ Om := fun h => hs h.1.2
        show Om.indicator (fun p : ℝ × ℝ => F p.1 p.2) (x, s) = 0
        rw [indicator_of_notMem hmem]
    simp_rw [hQsub]
    exact integral_indicator measurableSet_Icc
  have hset : Icc s0 s1 ∩ Iic (generatorEndTime D r u₀ a x) =
      Icc s0 (min (generatorEndTime D r u₀ a x) s1) := by
    ext s
    simp only [mem_inter_iff, mem_Icc, mem_Iic, le_min_iff]
    tauto
  dsimp only
  rw [e1, setIntegral_indicator measurableSet_Iic, hset, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hmin]

include hf in
/-- Graph node `MG-H1#transport` (Step 1; WCC2 l.1089-1092),
development form: in the `MG-DOMAIN` / `MG-VOL` / `MG-S7-REG` setting (`C³` data `φd`,
`Δ_p(a) ⊆ D`, `∂_v r > 0` on `Δ_p(a)`, `u₀ ∈ [0, u*)`, `r₁ ∈ (0, r_*]`, `u₀ ≤ u₁ < u*` with
`u₁ ≤ generatorV ... r₁`), the transport identity `(E-ψ)` holds:
`S(u₁) + ∬ [P - (3 γ̄/(8 r²)) ∂_r(ψ²)] = S(u₀) + ∬ [(3/2) ∂_r γ̄ (∂_r ψ)² + ψ ∂_r ψ (∂_r² γ̄ - ∂_r γ̄/r)]`,
and generators arriving at `Γ` contribute `0`. -/
theorem mgH1Transport_dev :
    let U := bondiImage D r a
    let gb := bondiGamBar D r a
    let ps := bondiPsi D r φ a
    let R₁ := fun s => generatorRadius hd hDp hv hu s r₁
    let S := fun u => ∫ y in (0 : ℝ)..R₁ (uB D r u), partialV U ps (uB D r u, y) ^ 2
    let P : ℝ × ℝ → ℝ := fun q => gb q * partialV U ps q ^ 2 / q.2
    let T : ℝ × ℝ → ℝ := fun q => 3 * gb q / (8 * q.2 ^ 2) * partialV U (fun q' => ps q' ^ 2) q
    let Rhs : ℝ × ℝ → ℝ := fun q =>
      3 / 2 * partialV U gb q * partialV U ps q ^ 2 +
        ps q * partialV U ps q * (partialV U (partialV U gb) q - partialV U gb q / q.2)
    (S u₁ + ∫ s in (uB D r u₀)..(uB D r u₁), ∫ y in (0 : ℝ)..R₁ s, (P (s, y) - T (s, y)) =
      S u₀ + ∫ s in (uB D r u₀)..(uB D r u₁), ∫ y in (0 : ℝ)..R₁ s, Rhs (s, y)) ∧
    (∀ r₀ ∈ Icc 0 (r (u₀, u₁)),
      let b := min (generatorEndTime D r u₀ a r₀) (uB D r u₁)
      b = generatorEndTime D r u₀ a r₀ ∧
      partialV U ps (b, generatorRadius hd hDp hv hu b r₀) ^ 2 * volumeForm hd hDp hv hu b r₀ = 0) := by
  refine ⟨?_, fun r₀ hr₀ => arrival_contribution_zero hΛ hd hDp hv hu hr₁ h01 h1a h1v hr₀⟩
  dsimp only
  set U := bondiImage D r a
  set gb := bondiGamBar D r a
  set X := bondiX D r φ a
  set gam := bondiGam D Ω r a
  set ps := bondiPsi D r φ a
  set R₁ := fun s => generatorRadius hd hDp hv hu s r₁
  set s0 := uB D r u₀
  set s1 := uB D r u₁
  set P : ℝ × ℝ → ℝ := fun q => gb q * partialV U ps q ^ 2 / q.2
  set T : ℝ × ℝ → ℝ := fun q => 3 * gb q / (8 * q.2 ^ 2) * partialV U (fun q' => ps q' ^ 2) q
  set Rhs : ℝ × ℝ → ℝ := fun q =>
    3 / 2 * partialV U gb q * partialV U ps q ^ 2 +
      ps q * partialV U ps q * (partialV U (partialV U gb) q - partialV U gb q / q.2)
  rcases eq_or_lt_of_le h01 with rfl | h01lt
  · simp only [s0, s1, intervalIntegral.integral_same, add_zero]
  have ha : 0 < a := hu.1.trans_lt hu.2
  have hm' := uB_strictMono hd hDp hΛ ha.le
  have hs01 : s0 ≤ s1 := hm'.monotoneOn ⟨hu.1, hu.2.le⟩ ⟨hu.1.trans h01, h1a.le⟩ h01
  -- Continuous extensions of P - T and Rhs on all of `U`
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
  have hPTc : ContinuousOn (fun q => Pext q - Text q) U :=
    (hgc.mul (((continuousOn_const.mul hXc).add (continuousOn_snd.mul hXrc)).pow 2)).sub
      (((continuousOn_const.mul hgc).mul (hXc.pow 2)).add
        ((((continuousOn_const.mul hgc).mul continuousOn_snd).mul hXc).mul hXrc))
  have hRc : ContinuousOn Rext U :=
    ((continuousOn_const.mul hgrc).mul (hpsrc.pow 2)).add
      (((((continuousOn_const.mul hgamc).mul (continuousOn_snd.pow 4)).mul (hXc.pow 3)).mul
        ((continuousOn_const.mul hXc).add (continuousOn_snd.mul hXrc))))
  obtain ⟨hi_PT, hdVol_PT⟩ := generator_dVol_integrable hΛ hd hDp hv hu hr₁ h01 h1a h1v hPTc
  obtain ⟨hi_R, hdVol_R⟩ := generator_dVol_integrable hΛ hd hDp hv hu hr₁ h01 h1a h1v hRc
  -- Boundary terms as functions of `r₀ ∈ [0, r₁]`
  set rcut := r (u₀, u₁)
  have hrcut0 : 0 ≤ rcut :=
    slice_radius_nonneg hd hΛ hDp hv hu ⟨le_rfl, hu.2.le⟩ hu.2 ⟨h01, h1a.le⟩
  have hrcut1 : rcut ≤ r₁ := by
    have hv₁ := generatorV_spec hd hDp hv hu ⟨hr₁.1.le, hr₁.2⟩
    rw [← hv₁.2]
    exact (radius_slice_strictMono hd hDp hv hu).monotoneOn ⟨h01, h1a.le⟩ hv₁.1 h1v
  set bfun : ℝ → ℝ := fun r₀ => min (generatorEndTime D r u₀ a r₀) s1
  set fBdry1 : ℝ → ℝ := fun r₀ =>
    partialV U ps (bfun r₀, generatorRadius hd hDp hv hu (bfun r₀) r₀) ^ 2 *
      volumeForm hd hDp hv hu (bfun r₀) r₀
  set fBdry0 : ℝ → ℝ := fun r₀ =>
    partialV U ps (s0, generatorRadius hd hDp hv hu s0 r₀) ^ 2 *
      volumeForm hd hDp hv hu s0 r₀
  -- Integrability and value of `fBdry1`
  have hfBdry1_zero : ∀ r₀ ∈ Icc 0 rcut, fBdry1 r₀ = 0 := fun r₀ hr₀ =>
    (arrival_contribution_zero hΛ hd hDp hv hu hr₁ h01 h1a h1v hr₀).2
  have hfBdry1_cont : ContinuousOn (fun r₀ => partialV U ps (s1, generatorRadius hd hDp hv hu s1 r₀) ^ 2 *
      volumeForm hd hDp hv hu s1 r₀) (Icc rcut r₁) := by
    have hsub : Icc rcut r₁ ⊆ Icc rcut (r (u₀, a)) := Icc_subset_Icc_right hr₁.2
    have hsec : MapsTo (fun r₀ => (s1, generatorRadius hd hDp hv hu s1 r₀)) (Icc rcut r₁) U := by
      intro r₀ hr₀
      have hV := sliceInverse_spec hd hDp hv hu ⟨hrcut0.trans hr₀.1, hr₀.2.trans hr₁.2⟩
      have hu1V : u₁ ≤ sliceInverse r u₀ a r₀ := le_sliceInverse hd hΛ hDp hv hu ⟨h01, h1a⟩ (hsub hr₀)
      dsimp only [s1]
      rw [generatorRadius_eq hd hΛ hDp hv hu ⟨h01, h1a⟩ (hsub hr₀)]
      exact ⟨(u₁, sliceInverse r u₀ a r₀),
        mem_deltaP_iff.mpr ⟨hu.1.trans h01, hu1V, hV.1.2, h1a⟩, rfl⟩
    exact ((hpsrc.comp (continuousOn_const.prodMk
        ((generatorRadius_continuousOn hd hΛ hDp hv hu ⟨h01, h1a⟩).mono hsub)) hsec).pow 2).mul
      ((volumeForm_continuousOn hd hΛ hDp hv hu ⟨h01, h1a⟩).mono hsub)
  have hfBdry1_eq : ∀ r₀ ∈ Icc rcut r₁,
      fBdry1 r₀ = partialV U ps (s1, generatorRadius hd hDp hv hu s1 r₀) ^ 2 *
        volumeForm hd hDp hv hu s1 r₀ := by
    intro r₀ hr₀
    have hle : s1 ≤ generatorEndTime D r u₀ a r₀ :=
      (endTime_le_iff hd hΛ hDp hv hu ⟨h01, h1a⟩ ⟨hrcut0.trans hr₀.1, hr₀.2.trans hr₁.2⟩).2 hr₀.1
    dsimp only [fBdry1, bfun]
    rw [min_eq_right hle]
  have hi_bdry1_a : IntervalIntegrable fBdry1 volume 0 rcut :=
    (intervalIntegrable_const (c := (0 : ℝ))).congr
      (fun r₀ hr₀ => by rw [uIoc_of_le hrcut0] at hr₀; exact (hfBdry1_zero r₀ ⟨hr₀.1.le, hr₀.2⟩).symm)
  have hi_bdry1_b : IntervalIntegrable fBdry1 volume rcut r₁ :=
    (hfBdry1_cont.intervalIntegrable_of_Icc hrcut1).congr
      (fun r₀ hr₀ => by rw [uIoc_of_le hrcut1] at hr₀; exact (hfBdry1_eq r₀ ⟨hr₀.1.le, hr₀.2⟩).symm)
  have hi_bdry1 : IntervalIntegrable fBdry1 volume 0 r₁ := hi_bdry1_a.trans hi_bdry1_b
  have hint_bdry1 : (∫ r₀ in (0 : ℝ)..r₁, fBdry1 r₀) =
      ∫ y in (0 : ℝ)..R₁ s1, partialV U ps (s1, y) ^ 2 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hi_bdry1_a hi_bdry1_b]
    have hzero_int : (∫ r₀ in (0 : ℝ)..rcut, fBdry1 r₀) = 0 := by
      trans (∫ _ in (0 : ℝ)..rcut, (0 : ℝ))
      · exact intervalIntegral.integral_congr (fun r₀ hr₀ => by
          rw [uIcc_of_le hrcut0] at hr₀; exact hfBdry1_zero r₀ hr₀)
      · exact intervalIntegral.integral_zero
    have htail_int : (∫ r₀ in rcut..r₁, fBdry1 r₀) =
        ∫ r₀ in rcut..r₁, partialV U ps (s1, generatorRadius hd hDp hv hu s1 r₀) ^ 2 *
          volumeForm hd hDp hv hu s1 r₀ :=
      intervalIntegral.integral_congr (fun r₀ hr₀ => by
        rw [uIcc_of_le hrcut1] at hr₀; exact hfBdry1_eq r₀ hr₀)
    have hcov : (∫ r₀ in rcut..r₁, partialV U ps (s1, generatorRadius hd hDp hv hu s1 r₀) ^ 2 *
        volumeForm hd hDp hv hu s1 r₀) =
        ∫ y in (0 : ℝ)..R₁ s1, partialV U ps (s1, y) ^ 2 := by
      dsimp only [s1, R₁]
      refine slice_change_of_variables hd hΛ hDp hv hu ⟨h01, h1a⟩ hrcut1 hr₁.2
        (g := fun y => partialV U ps (uB D r u₁, y) ^ 2) ?_
      refine (hpsrc.comp (continuousOn_const.prodMk continuousOn_id) (fun y hy => ?_)).pow 2
      have hv₁ := generatorV_spec hd hDp hv hu ⟨hr₁.1.le, hr₁.2⟩
      have hy' : y ∈ Icc 0 (r (u₁, a)) := by
        refine ⟨hy.1, hy.2.trans ?_⟩
        rw [generatorRadius_eq hd hΛ hDp hv hu ⟨h01, h1a⟩ ⟨hrcut1, hr₁.2⟩,
          ← generatorV_eq_sliceInverse hd hDp hv hu ⟨hr₁.1.le, hr₁.2⟩]
        exact (radius_slice_strictMono hd hDp hv ⟨hu.1.trans h01, h1a⟩).monotoneOn
          ⟨h1v, hv₁.1.2⟩ ⟨h1a.le, le_rfl⟩ hv₁.1.2
      obtain ⟨v, -, hp, he⟩ := section_mem hΛ hd hDp hv hu ⟨h01, h1a⟩ hy'
      exact ⟨(u₁, v), hp, he⟩
    rw [hzero_int, zero_add, htail_int, hcov]
  -- Integrability and value of `fBdry0`
  have hfBdry0_eq : ∀ r₀ ∈ Icc 0 r₁, fBdry0 r₀ = partialV U ps (s0, r₀) ^ 2 := by
    intro r₀ hr₀
    have hr₀' : r₀ ∈ Icc 0 (r (u₀, a)) := ⟨hr₀.1, hr₀.2.trans hr₁.2⟩
    have hz0 : r (u₀, u₀) = 0 :=
      (hd.2.2.2.2.2.2.1 _ (slice_mem hDp hu ⟨le_rfl, hu.2.le⟩)).2.mpr rfl
    have hV := sliceInverse_spec hd hDp hv hu hr₀'
    dsimp only [fBdry0]
    rw [generatorRadius_chi hd hΛ hDp hv hu hr₀' (generatorTimes_start hd hDp hv hu hr₀'),
      chi_start hd hΛ hDp hv hu hr₀',
      volumeForm_eq hd hΛ hDp hv hu ⟨le_rfl, hu.2⟩ (by rw [hz0]; exact hr₀'),
      div_self (hv _ (mem_deltaP_iff.mpr ⟨hu.1, hV.1.1, hV.1.2, hu.2⟩)).ne', mul_one]
  have hfBdry0_sec : MapsTo (fun r₀ => (s0, r₀)) (Icc 0 r₁) U := by
    intro r₀ hr₀
    obtain ⟨v, -, hp, he⟩ := section_mem hΛ hd hDp hv hu ⟨le_rfl, hu.2⟩ ⟨hr₀.1, hr₀.2.trans hr₁.2⟩
    exact ⟨(u₀, v), hp, he⟩
  have hi_bdry0 : IntervalIntegrable fBdry0 volume 0 r₁ :=
    ((hpsrc.comp (continuousOn_const.prodMk continuousOn_id) hfBdry0_sec).pow 2).intervalIntegrable_of_Icc
      hr₁.1.le |>.congr (fun r₀ hr₀ => by
        rw [uIoc_of_le hr₁.1.le] at hr₀; exact (hfBdry0_eq r₀ ⟨hr₀.1.le, hr₀.2⟩).symm)
  have hint_bdry0 : (∫ r₀ in (0 : ℝ)..r₁, fBdry0 r₀) =
      ∫ y in (0 : ℝ)..R₁ s0, partialV U ps (s0, y) ^ 2 := by
    have hR0 : R₁ s0 = r₁ := by
      dsimp only [R₁]
      rw [generatorRadius_chi hd hΛ hDp hv hu ⟨hr₁.1.le, hr₁.2⟩
        (generatorTimes_start hd hDp hv hu ⟨hr₁.1.le, hr₁.2⟩),
        chi_start hd hΛ hDp hv hu ⟨hr₁.1.le, hr₁.2⟩]
    rw [hR0]
    exact intervalIntegral.integral_congr (fun r₀ hr₀ => by
      rw [uIcc_of_le hr₁.1.le] at hr₀; exact hfBdry0_eq r₀ hr₀)
  -- Integrate the generator-wise identity over `r₀ ∈ [0, r₁]`
  have hgen_eq : (∫ r₀ in (0 : ℝ)..r₁,
      (fBdry1 r₀ + ∫ s in s0..bfun r₀,
        (Pext (s, generatorRadius hd hDp hv hu s r₀) - Text (s, generatorRadius hd hDp hv hu s r₀)) *
          volumeForm hd hDp hv hu s r₀)) =
      ∫ r₀ in (0 : ℝ)..r₁,
        (fBdry0 r₀ + ∫ s in s0..bfun r₀,
          Rext (s, generatorRadius hd hDp hv hu s r₀) * volumeForm hd hDp hv hu s r₀) := by
    apply intervalIntegral.integral_congr_uIoo
    intro r₀ hr₀
    rw [uIoo_of_le hr₁.1.le] at hr₀
    have hg := generator_transport_integrated hΛ hd hf hDp hv hu hr₁ h01lt h1a hr₀
    dsimp only at hg
    have e1 : (∫ s in s0..bfun r₀,
        (Pext (s, generatorRadius hd hDp hv hu s r₀) - Text (s, generatorRadius hd hDp hv hu s r₀)) *
          volumeForm hd hDp hv hu s r₀) =
        ∫ s in s0..bfun r₀, volumeForm hd hDp hv hu s r₀ *
          (Pext (s, generatorRadius hd hDp hv hu s r₀) - Text (s, generatorRadius hd hDp hv hu s r₀)) :=
      intervalIntegral.integral_congr (fun s _ => mul_comm _ _)
    have e2 : (∫ s in s0..bfun r₀,
        Rext (s, generatorRadius hd hDp hv hu s r₀) * volumeForm hd hDp hv hu s r₀) =
        ∫ s in s0..bfun r₀, volumeForm hd hDp hv hu s r₀ *
          Rext (s, generatorRadius hd hDp hv hu s r₀) :=
      intervalIntegral.integral_congr (fun s _ => mul_comm _ _)
    dsimp only
    rw [e1, e2]
    exact hg
  rw [intervalIntegral.integral_add hi_bdry1 hi_PT, intervalIntegral.integral_add hi_bdry0 hi_R,
    hint_bdry1, hint_bdry0, hdVol_PT, hdVol_R] at hgen_eq
  have hslice_congr : ∀ (F G : ℝ × ℝ → ℝ),
      (∀ q ∈ U, 0 < q.2 → F q = G q) →
      (∫ s in s0..s1, ∫ y in (0 : ℝ)..R₁ s, F (s, y)) =
        ∫ s in s0..s1, ∫ y in (0 : ℝ)..R₁ s, G (s, y) := by
    intro F G hFG
    refine intervalIntegral.integral_congr (fun s hs => ?_)
    rw [uIcc_of_le hs01] at hs
    obtain ⟨t, ht, rfl⟩ := uB_exists_time hd hΛ hDp hv hu h01 h1a hs
    have htI : t ∈ Ico u₀ a := ⟨ht.1, ht.2.trans_lt h1a⟩
    have hv₁ := generatorV_spec hd hDp hv hu ⟨hr₁.1.le, hr₁.2⟩
    have hle : r (u₀, t) ≤ r₁ := by
      rw [← hv₁.2]
      exact (radius_slice_strictMono hd hDp hv hu).monotoneOn ⟨htI.1, htI.2.le⟩ hv₁.1
        (ht.2.trans h1v)
    have hRnn : 0 ≤ R₁ (uB D r t) := by
      dsimp only [R₁]
      rw [generatorRadius_eq hd hΛ hDp hv hu htI ⟨hle, hr₁.2⟩,
        ← generatorV_eq_sliceInverse hd hDp hv hu ⟨hr₁.1.le, hr₁.2⟩]
      exact slice_radius_nonneg hd hΛ hDp hv hu ⟨ht.1, htI.2.le⟩ htI.2
        ⟨ht.2.trans h1v, hv₁.1.2⟩
    have hRa : R₁ (uB D r t) ≤ r (t, a) := by
      dsimp only [R₁]
      rw [generatorRadius_eq hd hΛ hDp hv hu htI ⟨hle, hr₁.2⟩,
        ← generatorV_eq_sliceInverse hd hDp hv hu ⟨hr₁.1.le, hr₁.2⟩]
      exact (radius_slice_strictMono hd hDp hv ⟨hu.1.trans ht.1, htI.2⟩).monotoneOn
        ⟨ht.2.trans h1v, hv₁.1.2⟩ ⟨htI.2.le, le_rfl⟩ hv₁.1.2
    refine intervalIntegral.integral_congr_uIoo (fun y hy => ?_)
    rw [uIoo_of_le hRnn] at hy
    obtain ⟨v, -, hp, he⟩ := section_mem hΛ hd hDp hv hu htI ⟨hy.1.le, hy.2.le.trans hRa⟩
    exact hFG (uB D r t, y) ⟨(t, v), hp, he⟩ hy.1
  have hLHS_congr : (∫ s in s0..s1, ∫ y in (0 : ℝ)..R₁ s, (Pext (s, y) - Text (s, y))) =
      ∫ s in s0..s1, ∫ y in (0 : ℝ)..R₁ s, (P (s, y) - T (s, y)) := by
    refine hslice_congr (fun q => Pext q - Text q) (fun q => P q - T q) (fun q hmemU hq0 => ?_)
    have hP : P q = Pext q := by
      dsimp only [P, Pext]
      rw [div_mul_eq_mul_div, mul_div_assoc, psi_deriv_sq_div hΛ hd hDp hv hmemU hq0]
      ring
    have hT : T q = Text q := by
      dsimp only [T, Text]
      have hd2 := (mgH1Transport_density_two hΛ hd ha hDp hv).1 q hmemU hq0
      calc
        3 * gb q / (8 * q.2 ^ 2) * partialV U (fun q' => ps q' ^ 2) q
          = 3 / 8 * gb q * (partialV U (fun q' => ps q' ^ 2) q / q.2 ^ 2) := by ring
        _ = 3 / 8 * gb q * (3 * X q ^ 2 + 2 * q.2 * X q * partialV U X q) := by
              rw [hd2]
        _ = _ := by ring
    rw [hP, hT]
  have hRHS_congr : (∫ s in s0..s1, ∫ y in (0 : ℝ)..R₁ s, Rext (s, y)) =
      ∫ s in s0..s1, ∫ y in (0 : ℝ)..R₁ s, Rhs (s, y) := by
    refine hslice_congr Rext Rhs (fun q hmemU hq0 => ?_)
    have hmemOff : q ∈ BondiS210.bondiImage D r (deltaP a \ centerLine) := by
      rw [bondiImage_sdiff_eq hd hDp]
      exact ⟨hmemU, hq0⟩
    have hbr := bondi_sdiff_fields hΛ hd ha hDp hv hmemOff
    have hw2 := (w2IdentityForPsi hΛ hd hf hDp (deltaP_past (R := R)) hv (deltaT_uniqueDiffOn ha)
      q hmemOff).2
    have hpot : partialV U (partialV U gb) q - partialV U gb q / q.2 =
        |Λ| * gam q * ps q ^ 2 / q.2 := by
      have h1 := hbr.2.2.2.2.2.1
      have h2 := hbr.2.2.2.2.1
      have h3 := hbr.2.2.1
      have h4 := hbr.2.2.2.1
      dsimp only [U, gb, gam, ps] at *
      rw [← h1, ← h2, ← h3, ← h4]
      linear_combination -hw2
    dsimp only [Rext, Rhs]
    rw [hpot]
    have hsq : ps q ^ 2 = q.2 ^ 3 * X q ^ 2 :=
      bondiPsi_sq (D := D) (r := r) (φ := φ) (a := a) hq0.le
    have hpeq := bondiPsi_partialV_eq (φ := φ) hΛ hd ha hDp hv hmemU
    have h32 : q.2 ^ (3 / 2 : ℝ) = q.2 * q.2 ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_one_add' hq0.le (by norm_num)]; norm_num
    have h12 : (q.2 ^ (1 / 2 : ℝ)) ^ 2 = q.2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]; norm_num
    have hps_eq : ps q = q.2 * q.2 ^ (1 / 2 : ℝ) * X q := by
      dsimp only [ps, bondiPsi]
      rw [h32]
    rw [hpeq, hsq, h32, hps_eq]
    have hq0' := hq0.ne'
    calc
      3 / 2 * partialV U gb q *
          (3 / 2 * q.2 ^ (1 / 2 : ℝ) * X q + q.2 * q.2 ^ (1 / 2 : ℝ) * partialV U X q) ^ 2 +
          |Λ| * gam q * q.2 ^ 4 * X q ^ 3 * (3 / 2 * X q + q.2 * partialV U X q)
        = 3 / 2 * partialV U gb q *
            (3 / 2 * q.2 ^ (1 / 2 : ℝ) * X q + q.2 * q.2 ^ (1 / 2 : ℝ) * partialV U X q) ^ 2 +
            q.2 * q.2 ^ (1 / 2 : ℝ) * X q *
              (3 / 2 * q.2 ^ (1 / 2 : ℝ) * X q + q.2 * q.2 ^ (1 / 2 : ℝ) * partialV U X q) *
              (|Λ| * gam q * (q.2 ^ 3 * X q ^ 2) / q.2) := by
          calc
            _ = 3 / 2 * partialV U gb q *
                  (3 / 2 * q.2 ^ (1 / 2 : ℝ) * X q + q.2 * q.2 ^ (1 / 2 : ℝ) * partialV U X q) ^ 2 +
                  |Λ| * gam q * q.2 ^ 3 * ((q.2 ^ (1 / 2 : ℝ)) ^ 2) * X q ^ 3 *
                    (3 / 2 * X q + q.2 * partialV U X q) := by
                  rw [h12]; ring
            _ = _ := by field_simp
      _ = _ := by rfl
  rw [← hLHS_congr, ← hRHS_congr]
  exact hgen_eq

end Assembly

/-- Graph node `MG-H1#transport` (Step 1; WCC2 l.1089-1092),
in the `MG-CENTRE-REDUCTION` / `MG-DOMAIN` / `MG-VOL` / `MG-S7-REG` setting of `MG-H1`:
for `D` maximal, `Λ < 0`, `C³` data `φd`, `ρ₀ ∈ (0, R]`, `𝔪(φ_d, ρ₀) < 1`, `u* = a`,
`u₀ ∈ [0, u*)`, `r₁ ∈ (0, r_*]`, `u₀ ≤ u₁ < u*` with `u₁ ≤ generatorV ... r₁`:
`(E-ψ) S(u₁) + ∬ [P - (3 γ̄/(8 r²)) ∂_r(ψ²)] = S(u₀) + ∬ [(3/2) ∂_r γ̄ (∂_r ψ)² + ψ ∂_r ψ (∂_r² γ̄ - ∂_r γ̄/r)]`,
and generators arriving at `Γ` (`r₀ ∈ [0, r(u₀, u₁)]`) contribute `0`. -/
theorem mgH1Transport {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hmax : IsMaximalDevelopment k Λ R φd D Ω r φ) (hΛ : Λ < 0)
    (hf : ContDiffOn ℝ 3 φd (Icc 0 R))
    {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    {a vp : ℝ}
    (haFirst : IsLeast {u | ∃ v, (u, v) ∈ (domainOfDependence R \ D) ∩
      {q : ℝ × ℝ | q.2 ≤ 2 * ρ₀}} a)
    (hvFirst : IsLeast {v | (a, v) ∈ (domainOfDependence R \ D) ∩
      {q : ℝ × ℝ | q.2 ≤ 2 * ρ₀}} vp)
    {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a) {r₁ : ℝ} (hr₁ : r₁ ∈ Ioc 0 (r (u₀, a)))
    {u₁ : ℝ} (h01 : u₀ ≤ u₁) (h1a : u₁ < a)
    (h1v : u₁ ≤ generatorV hmax.1
      (fun _ hq => ((Fs224.mgCentreReduction hmax hΛ hρ₀ hm haFirst hvFirst).2.2.2.1 hq).1)
      (fun q hq => ((Mg155.mgReg_regularRegion hΛ hmax.1 hρ₀ hm).2.2 q
        ((Fs224.mgCentreReduction hmax hΛ hρ₀ hm haFirst hvFirst).2.2.2.1 hq).1
        ((Fs224.mgCentreReduction hmax hΛ hρ₀ hm haFirst hvFirst).2.2.2.1 hq).2).1)
      hu r₁ ⟨hr₁.1.le, hr₁.2⟩) :
    let hd := hmax.1
    let hcentre := Fs224.mgCentreReduction hmax hΛ hρ₀ hm haFirst hvFirst
    let hDp : deltaP a ⊆ D := fun _ hq => (hcentre.2.2.2.1 hq).1
    let hv : ∀ q ∈ deltaP a, 0 < partialV D r q := fun q hq =>
      ((Mg155.mgReg_regularRegion hΛ hd hρ₀ hm).2.2 q
        (hcentre.2.2.2.1 hq).1 (hcentre.2.2.2.1 hq).2).1
    let U := bondiImage D r a
    let gb := bondiGamBar D r a
    let ps := bondiPsi D r φ a
    let R₁ := fun s => generatorRadius hd hDp hv hu s r₁
    let S := fun u => ∫ y in (0 : ℝ)..R₁ (uB D r u), partialV U ps (uB D r u, y) ^ 2
    let P : ℝ × ℝ → ℝ := fun q => gb q * partialV U ps q ^ 2 / q.2
    let T : ℝ × ℝ → ℝ := fun q => 3 * gb q / (8 * q.2 ^ 2) * partialV U (fun q' => ps q' ^ 2) q
    let Rhs : ℝ × ℝ → ℝ := fun q =>
      3 / 2 * partialV U gb q * partialV U ps q ^ 2 +
        ps q * partialV U ps q * (partialV U (partialV U gb) q - partialV U gb q / q.2)
    (S u₁ + ∫ s in (uB D r u₀)..(uB D r u₁), ∫ y in (0 : ℝ)..R₁ s, (P (s, y) - T (s, y)) =
      S u₀ + ∫ s in (uB D r u₀)..(uB D r u₁), ∫ y in (0 : ℝ)..R₁ s, Rhs (s, y)) ∧
    (∀ r₀ ∈ Icc 0 (r (u₀, u₁)),
      let b := min (generatorEndTime D r u₀ a r₀) (uB D r u₁)
      b = generatorEndTime D r u₀ a r₀ ∧
      partialV U ps (b, generatorRadius hd hDp hv hu b r₀) ^ 2 * volumeForm hd hDp hv hu b r₀ = 0) := by
  intro hd hcentre hDp hv
  exact mgH1Transport_dev hΛ hd hf hDp hv hu hr₁ h01 h1a h1v

end CriticalCollapse.Mgh1290

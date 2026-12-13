module

public import CriticalCollapse.Proofs.Mgh1290.Transport
public import CriticalCollapse.Proofs.Mgp282.S7N2

@[expose] public section
namespace CriticalCollapse.Mgh2292

open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290 Mixed204

/-!
# MG-H2#energy-identity: Commuted wave equation, (N1), (N2), and combined energy identity

Formalizes graph node `MG-H2#energy-identity` (WCC2 l.1215-1235):
1. Pointwise commuted equation `(B1w)`, `(N1)`, and `rF` formula on the off-centre Bondi domain
   `Uoff = BondiS210.bondiImage D r (deltaP a \ centerLine)`, plus `(N2)` and the combined
   differential identity `∂_r(2 r (nw)²) + n(r (∂_r w)²) = r F (2 nw + ∂_r w) + (γ̄ - 1) nw ∂_r w + r ∂_r γ̄ (∂_r w)²`
   on `interior Uoff`.
2. Vanishing of the centre terms `r (nw)² → 0` and `r (∂_r w)² → 0` on `U = Cont180.bondiImage D r a`.
3. Integrated energy identity over any truncated domain `𝒟(u₁, r₀)`:
   `E-slice(u₁) + ∫ 2 r (nw)²(χ(u₀, r₀)) ds = ∫₀^r₀ r (∂_r w)²(u₀) + ∬ (e₁ + e₂ + e₃ + e₄)`,
   and zero contribution from generators arriving at the centre `Γ`.
-/

section FullBondiRegularity

variable {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
  {Ω r φ : ℝ × ℝ → ℝ} {a : ℝ}
variable (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ) (ha : 0 < a)
  (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q)
include hΛ hd ha hDp hv

/-- The full Bondi image `Φ(Δ_p(a))` has unique within-domain derivatives. -/
lemma bondiImage_uniqueDiffOn_full :
    UniqueDiffOn ℝ (bondiImage D r a) := by
  rintro _ ⟨p, hp, rfl⟩
  exact bondiImage_uniqueDiffWithinAt hΛ hd ha hDp hv hp

/-- Pullback through the Bondi chart on `Δ_p(a)` preserves `ContDiffOn ℝ n` for `n ≤ k + 1`. -/
lemma bondiPullback_contDiffOn_full {n : ℕ} {G : ℝ × ℝ → ℝ} (hn : n ≤ k + 1)
    (hG : ContDiffOn ℝ n G (deltaP a)) :
    ContDiffOn ℝ n (bondiPullback D r a G) (bondiImage D r a) := by
  obtain ⟨_, _, _, hinv⟩ := mgBondiGauge hΛ hd ha hDp hv
  exact hG.comp (hinv.of_le (by exact_mod_cast hn))
    (surjOn_image (chartMap (uB D r) r) (deltaP a)).mapsTo_invFunOn

/-- In a `𝒞²` development (`k ≥ 2`), `φ ∘ Φ⁻¹` is `C²` on the full Bondi image `Φ(Δ_p(a))`
(including the centre `r = 0`). -/
lemma fullBondi_phi_C2 :
    ContDiffOn ℝ 2 (bondiPullback D r a φ) (bondiImage D r a) := by
  have hs := hd.2.2.2.2.2.1
  have hk2 : (2 : WithTop ℕ∞) ≤ k := by exact_mod_cast hs.1
  have hφ2 : ContDiffOn ℝ 2 φ (deltaP a) := (hs.2.2.2.2.1.of_le hk2).mono hDp
  exact bondiPullback_contDiffOn_full hΛ hd ha hDp hv
    (Nat.le_trans hs.1 (Nat.le_succ k)) hφ2

/-- `w = ∂_u φ` and `X = ∂_r φ` are `C¹` on the full Bondi image `Φ(Δ_p(a))`. -/
lemma fullBondi_w_X_C1 :
    ContDiffOn ℝ 1 (bondiW D r φ a) (bondiImage D r a) ∧
    ContDiffOn ℝ 1 (bondiX D r φ a) (bondiImage D r a) := by
  have hU := bondiImage_uniqueDiffOn_full hΛ hd ha hDp hv
  have hφ := fullBondi_phi_C2 hΛ hd ha hDp hv
  exact ⟨DoubleNull.contDiffOn_partialU (n := 1) hφ hU,
    DoubleNull.contDiffOn_partialV (n := 1) hφ hU⟩

/-- `γ̄` is `C²` on the full Bondi image `Φ(Δ_p(a))` (including `r = 0`). -/
lemma fullBondi_gb_C2 :
    ContDiffOn ℝ 2 (bondiGamBar D r a) (bondiImage D r a) := by
  have hs := hd.2.2.2.2.2.1
  have hk2 : (2 : WithTop ℕ∞) ≤ k := by exact_mod_cast hs.1
  have hr3 : ContDiffOn ℝ 3 r D := hs.2.2.2.1.of_le
    (by exact_mod_cast (show 3 ≤ k + 1 by have hk : 2 ≤ k := hs.1; omega))
  have hUD : ContDiffOn ℝ 2 (partialU D r) (deltaP a) :=
    (DoubleNull.contDiffOn_partialU (n := 2) hr3 hs.2.1).mono hDp
  have hcd := (uB_integrand_contDiffOn hd hDp).of_le hk2
  have hmaps : MapsTo Prod.fst (deltaP a) (Ico 0 a) := fun q hq => fst_mem_Ico hq
  have hc2 : ContDiffOn ℝ 2 (bondiC D r) (deltaP a) := hcd.comp contDiffOn_fst hmaps
  obtain ⟨_, _, _, _, hcd0, _, _⟩ := bondi_ctx hΛ hd ha hDp hv
  have hgb_src : ContDiffOn ℝ 2 (bondiGammabarB D r) (deltaP a) :=
    (contDiffOn_const.mul hUD).div hc2 (fun q hq => (hcd0 q hq).2.ne')
  exact bondiPullback_contDiffOn_full hΛ hd ha hDp hv
    (Nat.le_trans hs.1 (Nat.le_succ k)) hgb_src

/-- All first- and second-order Bondi partials appearing in `e₁..e₄`, `nw`, and `rF` are
continuous on the full Bondi image `Φ(Δ_p(a))` (including `r = 0`). -/
lemma fullBondi_partials_continuousOn :
    let U := bondiImage D r a
    let w := bondiW D r φ a
    let X := bondiX D r φ a
    let gb := bondiGamBar D r a
    ContinuousOn (partialU U w) U ∧
    ContinuousOn (partialV U w) U ∧
    ContinuousOn (nullDerivative U gb w) U ∧
    ContinuousOn (partialV U X) U ∧
    ContinuousOn (partialU U gb) U ∧
    ContinuousOn (partialV U gb) U ∧
    ContinuousOn (partialU U (partialV U gb)) U ∧
    ContinuousOn (partialV U (partialU U gb)) U := by
  dsimp only
  set U := bondiImage D r a
  set w := bondiW D r φ a
  set X := bondiX D r φ a
  set gb := bondiGamBar D r a
  have hU := bondiImage_uniqueDiffOn_full hΛ hd ha hDp hv
  obtain ⟨hw1, hX1⟩ := fullBondi_w_X_C1 hΛ hd ha hDp hv
  have hg2 := fullBondi_gb_C2 hΛ hd ha hDp hv
  have hwu : ContinuousOn (partialU U w) U :=
    (DoubleNull.contDiffOn_partialU (n := 0) (by simpa using hw1) hU).continuousOn
  have hwr : ContinuousOn (partialV U w) U :=
    (DoubleNull.contDiffOn_partialV (n := 0) (by simpa using hw1) hU).continuousOn
  have hnw : ContinuousOn (nullDerivative U gb w) U :=
    hwu.sub ((hg2.continuousOn.div_const 2).mul hwr)
  have hXr : ContinuousOn (partialV U X) U :=
    (DoubleNull.contDiffOn_partialV (n := 0) (by simpa using hX1) hU).continuousOn
  have hgu1 : ContDiffOn ℝ 1 (partialU U gb) U :=
    DoubleNull.contDiffOn_partialU (n := 1) hg2 hU
  have hgr1 : ContDiffOn ℝ 1 (partialV U gb) U :=
    DoubleNull.contDiffOn_partialV (n := 1) hg2 hU
  have hguv : ContinuousOn (partialU U (partialV U gb)) U :=
    (DoubleNull.contDiffOn_partialU (n := 0) (by simpa using hgr1) hU).continuousOn
  have hgvu : ContinuousOn (partialV U (partialU U gb)) U :=
    (DoubleNull.contDiffOn_partialV (n := 0) (by simpa using hgu1) hU).continuousOn
  exact ⟨hwu, hwr, hnw, hXr, hgu1.continuousOn, hgr1.continuousOn, hguv, hgvu⟩

/-- Centre terms vanish (MASS-GAP L495): `r (nw)²` and `r (∂_r w)²` vanish at `r = 0` and tend to
`0` along `𝓝[Φ(Δ_p)] q₀` for every centre point `q₀ ∈ Φ(Δ_p)` with `q₀.2 = 0`. -/
lemma centre_terms_tendsto_zero {q₀ : ℝ × ℝ} (hq₀ : q₀ ∈ bondiImage D r a) (hr₀ : q₀.2 = 0) :
    let U := bondiImage D r a
    let w := bondiW D r φ a
    let gb := bondiGamBar D r a
    q₀.2 * nullDerivative U gb w q₀ ^ 2 = 0 ∧
    q₀.2 * partialV U w q₀ ^ 2 = 0 ∧
    Tendsto (fun q => q.2 * nullDerivative U gb w q ^ 2) (𝓝[U] q₀) (𝓝 0) ∧
    Tendsto (fun q => q.2 * partialV U w q ^ 2) (𝓝[U] q₀) (𝓝 0) := by
  dsimp only
  set U := bondiImage D r a
  set w := bondiW D r φ a
  set gb := bondiGamBar D r a
  obtain ⟨_, hwr, hnw, _, _, _, _, _⟩ := fullBondi_partials_continuousOn hΛ hd ha hDp hv
  have hc1 : ContinuousOn (fun q => q.2 * nullDerivative U gb w q ^ 2) U :=
    continuousOn_snd.mul (hnw.pow 2)
  have hc2 : ContinuousOn (fun q => q.2 * partialV U w q ^ 2) U :=
    continuousOn_snd.mul (hwr.pow 2)
  have hz1 : q₀.2 * nullDerivative U gb w q₀ ^ 2 = 0 := by rw [hr₀, zero_mul]
  have hz2 : q₀.2 * partialV U w q₀ ^ 2 = 0 := by rw [hr₀, zero_mul]
  refine ⟨hz1, hz2, ?_, ?_⟩
  · have ht := (hc1 q₀ hq₀).tendsto
    rwa [hz1] at ht
  · have ht := (hc2 q₀ hq₀).tendsto
    rwa [hz2] at ht

/-- Bridge between the off-centre Bondi domain `Uoff = Φ(Δ_p \ Γ)` and the full Bondi domain
`U = Φ(Δ_p)` for `w`, `X`, `γ̄`, `nw`, and their partials at any `q ∈ Uoff`. -/
lemma bondi_sdiff_w_fields (hf : ContDiffOn ℝ 3 φd (Icc 0 R)) {q : ℝ × ℝ}
    (hq : q ∈ BondiS210.bondiImage D r (deltaP a \ centerLine)) :
    let S := deltaP a \ centerLine
    let Uoff := BondiS210.bondiImage D r S
    let U := bondiImage D r a
    let wOff := BondiS210.bondiW D r φ S
    let w := bondiW D r φ a
    let XOff := BondiS210.bondiX D r φ S
    let X := bondiX D r φ a
    let gbOff := BondiS210.bondiGamBar D r S
    let gb := bondiGamBar D r a
    wOff q = w q ∧
    partialU Uoff wOff q = partialU U w q ∧
    partialV Uoff wOff q = partialV U w q ∧
    partialU Uoff gbOff q = partialU U gb q ∧
    partialU Uoff (partialV Uoff gbOff) q = partialU U (partialV U gb) q ∧
    partialV Uoff (partialU Uoff gbOff) q = partialV U (partialU U gb) q ∧
    partialV Uoff XOff q = partialV U X q ∧
    partialU Uoff (partialV Uoff wOff) q = partialU U (partialV U w) q ∧
    partialV Uoff (partialV Uoff wOff) q = partialV U (partialV U w) q ∧
    nullDerivative Uoff gbOff wOff q = nullDerivative U gb w q ∧
    nullDerivative Uoff gbOff (partialV Uoff wOff) q = nullDerivative U gb (partialV U w) q ∧
    DifferentiableWithinAt ℝ (partialV U w) U q := by
  dsimp only
  set S := deltaP a \ centerLine
  set Uoff := BondiS210.bondiImage D r S
  set U := bondiImage D r a
  have hUeq : ∀ {q' : ℝ × ℝ}, q' ∈ Uoff → Uoff =ᶠ[𝓝 q'] U := fun hq' =>
    bondiImage_sdiff_eventuallyEq hd hDp hq'
  have hweq : EqOn (BondiS210.bondiW D r φ S) (bondiW D r φ a) Uoff := by
    intro q' hq'
    unfold BondiS210.bondiW bondiW partialU
    have hpe : BondiS210.bondiPullback D r S φ =ᶠ[𝓝[Uoff] q'] bondiPullback D r a φ := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact bondiPullback_sdiff_eqOn hΛ hd ha hDp hv φ hy
    rw [hpe.fderivWithin_eq (bondiPullback_sdiff_eqOn hΛ hd ha hDp hv φ hq'),
      fderivWithin_congr_set (hUeq hq')]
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
  have hpartialU_eq : ∀ {f g : ℝ × ℝ → ℝ}, EqOn f g Uoff → ∀ {q' : ℝ × ℝ}, q' ∈ Uoff →
      partialU Uoff f q' = partialU U g q' := by
    intro f g hfg q' hq'
    unfold partialU
    have hfg' : f =ᶠ[𝓝[Uoff] q'] g := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact hfg hy
    rw [hfg'.fderivWithin_eq (hfg hq'), fderivWithin_congr_set (hUeq hq')]
  have hpartialV_eq : ∀ {f g : ℝ × ℝ → ℝ}, EqOn f g Uoff → ∀ {q' : ℝ × ℝ}, q' ∈ Uoff →
      partialV Uoff f q' = partialV U g q' := by
    intro f g hfg q' hq'
    unfold partialV
    have hfg' : f =ᶠ[𝓝[Uoff] q'] g := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact hfg hy
    rw [hfg'.fderivWithin_eq (hfg hq'), fderivWithin_congr_set (hUeq hq')]
  have hwu_eq : EqOn (partialU Uoff (BondiS210.bondiW D r φ S)) (partialU U (bondiW D r φ a)) Uoff :=
    fun q' hq' => hpartialU_eq hweq hq'
  have hwr_eq : EqOn (partialV Uoff (BondiS210.bondiW D r φ S)) (partialV U (bondiW D r φ a)) Uoff :=
    fun q' hq' => hpartialV_eq hweq hq'
  have hgu_eq : EqOn (partialU Uoff (BondiS210.bondiGamBar D r S)) (partialU U (bondiGamBar D r a)) Uoff :=
    fun q' hq' => hpartialU_eq hgb_eq hq'
  have hgr_eq : EqOn (partialV Uoff (BondiS210.bondiGamBar D r S)) (partialV U (bondiGamBar D r a)) Uoff :=
    fun q' hq' => hpartialV_eq hgb_eq hq'
  have hXr_eq : EqOn (partialV Uoff (BondiS210.bondiX D r φ S)) (partialV U (bondiX D r φ a)) Uoff :=
    fun q' hq' => hpartialV_eq hXeq hq'
  have hbr := bondi_sdiff_fields hΛ hd ha hDp hv hq
  have ha_pos : 0 < a := ha
  have hwf := BondiS210.mgW3vBondiForms hΛ hd hf hDp (deltaP_past (R := R)) hv (deltaT_uniqueDiffOn ha_pos)
  have hwr_off := hwf.2.2.2.2.2.1
  have hdwa_off : DifferentiableWithinAt ℝ (partialV Uoff (BondiS210.bondiW D r φ S)) Uoff q :=
    hwr_off.1 q hq
  have hdwa_U : DifferentiableWithinAt ℝ (partialV U (bondiW D r φ a)) U q := by
    have hcongr : partialV Uoff (BondiS210.bondiW D r φ S) =ᶠ[𝓝[Uoff] q]
        partialV U (bondiW D r φ a) := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact hwr_eq hy
    have hmem_nhds : Uoff ∈ 𝓝[U] q := by
      obtain ⟨V, hVsub, hVo, hqV⟩ := eventually_nhds_iff.mp (hUeq hq)
      exact mem_nhdsWithin.mpr ⟨V, hVo, hqV, fun y hy => Eq.mpr (hVsub y hy.1) hy.2⟩
    exact (hdwa_off.congr_of_eventuallyEq hcongr.symm (hwr_eq hq).symm).mono_of_mem_nhdsWithin
      hmem_nhds
  refine ⟨hweq hq, hwu_eq hq, hwr_eq hq, hgu_eq hq, hpartialU_eq hgr_eq hq, hpartialV_eq hgu_eq hq,
    hXr_eq hq, hpartialU_eq hwr_eq hq, hpartialV_eq hwr_eq hq, ?_, ?_, hdwa_U⟩
  · dsimp only [nullDerivative]
    rw [hwu_eq hq, hbr.2.1, hwr_eq hq]
  · dsimp only [nullDerivative]
    rw [hpartialU_eq hwr_eq hq, hbr.2.1, hpartialV_eq hwr_eq hq]

omit hv in
/-- For every `t ∈ (0, a)` and `y ∈ (0, r(t, a))`, the Bondi point `(u_B(t), y)` lies in the
interior of `Uoff = Φ(Δ_p \ Γ)`. -/
lemma interior_bondiImage_sdiff {t y : ℝ} (ht : t ∈ Ioo 0 a) (hy : y ∈ Ioo 0 (r (t, a))) :
    (uB D r t, y) ∈ interior (BondiS210.bondiImage D r (deltaP a \ centerLine)) := by
  have hm := uB_strictMono hd hDp hΛ ha.le
  have hrc : ContinuousOn (fun u => r (u, a)) (Icc t ((t + a) / 2)) := by
    have hrD : ContinuousOn r D := hd.2.2.2.2.2.1.2.2.2.1.continuousOn
    refine hrD.comp (continuousOn_id.prodMk continuousOn_const) (fun u hu => ?_)
    have hule : u ≤ (t + a) / 2 := hu.2
    exact hDp (mem_deltaP_iff.mpr ⟨ht.1.le.trans hu.1, hule.trans (by linarith [ht.2]),
      le_rfl, hule.trans_lt (by linarith [ht.2])⟩)
  have hlt : t < (t + a) / 2 := by linarith [ht.2]
  have hy_nhds : (fun u => r (u, a)) ⁻¹' {z : ℝ | y < z} ∈ 𝓝[Icc t ((t + a) / 2)] t := by
    have hopen : IsOpen {z : ℝ | y < z} := isOpen_Ioi
    exact (hrc t ⟨le_rfl, hlt.le⟩).preimage_mem_nhdsWithin (hopen.mem_nhds hy.2)
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hy_nhds
  obtain ⟨V, hV, hVsub⟩ := hy_nhds
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
  set t₂ := min ((t + a) / 2) (t + ε / 2)
  have ht2_gt : t < t₂ := lt_min hlt (by linarith)
  have ht2_lt : t₂ < a := (min_le_left _ _).trans_lt (by linarith [ht.2])
  have ht2_mem : t₂ ∈ V ∩ Icc t ((t + a) / 2) := by
    refine ⟨hball ?_, ⟨ht2_gt.le, min_le_left _ _⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht2_gt)]
    linarith [min_le_right ((t + a) / 2) (t + ε / 2)]
  have hy_t2 : y < r (t₂, a) := hVsub ht2_mem
  let t₀ := t / 2
  have ht0_pos : 0 < t₀ := by dsimp [t₀]; linarith [ht.1]
  have ht0_lt : t₀ < t := by dsimp [t₀]; linarith [ht.1]
  set rect : Set (ℝ × ℝ) := Ioo (uB D r t₀) (uB D r t₂) ×ˢ Ioo 0 (r (t₂, a))
  have hrect_open : IsOpen rect := isOpen_Ioo.prod isOpen_Ioo
  have hmem_rect : (uB D r t, y) ∈ rect := by
    refine ⟨⟨hm ⟨ht0_pos.le, ht0_lt.le.trans ht.2.le⟩ ⟨ht.1.le, ht.2.le⟩ ht0_lt,
      hm ⟨ht.1.le, ht.2.le⟩ ⟨ht.1.le.trans ht2_gt.le, ht2_lt.le⟩ ht2_gt⟩, hy.1, hy_t2⟩
  have hrect_sub : rect ⊆ BondiS210.bondiImage D r (deltaP a \ centerLine) := by
    rintro ⟨s', y'⟩ ⟨hs', hy'⟩
    have hs'_Icc : s' ∈ uB D r '' Icc t₀ t₂ := by
      have hsub : Icc t₀ t₂ ⊆ Icc 0 a := Icc_subset_Icc ht0_pos.le ht2_lt.le
      rw [((uB_continuous hd hDp hΛ ha.le).mono hsub).image_Icc_of_monotoneOn
        (ht0_lt.trans ht2_gt).le (hm.mono hsub).monotoneOn]
      exact ⟨hs'.1.le, hs'.2.le⟩
    obtain ⟨u', hu', rfl⟩ := hs'_Icc
    have hu'a : u' < a := hu'.2.trans_lt ht2_lt
    have hu'0 : 0 ≤ u' := ht0_pos.le.trans hu'.1
    have hr_mono : r (t₂, a) ≤ r (u', a) := by
      have hr1 : ContDiffOn ℝ 1 r D :=
        hd.2.2.2.2.2.1.2.2.2.1.of_le (by exact_mod_cast (show 1 ≤ k + 1 by omega))
      have hrD : DifferentiableOn ℝ r D := hr1.differentiableOn (by norm_num)
      have hseg : MapsTo (fun u => (u, a)) (Icc u' t₂) D := fun u hu =>
        hDp (mem_deltaP_iff.mpr ⟨hu'0.trans hu.1, hu.2.trans ht2_lt.le, le_rfl,
          hu.2.trans_lt ht2_lt⟩)
      have hcont : ContinuousOn (fun u => r (u, a)) (Icc u' t₂) :=
        hrD.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hseg
      have hderiv : ∀ u ∈ Ioo u' t₂, HasDerivAt (fun x => r (x, a)) (partialU D r (u, a)) u := by
        intro u hu
        have hd1 := (hrD (u, a) (hseg ⟨hu.1.le, hu.2.le⟩)).hasFDerivWithinAt
        have h1 := hd1.comp_hasDerivWithinAt u
          ((hasDerivAt_id u).prodMk (hasDerivAt_const u a)).hasDerivWithinAt hseg
        convert! h1.hasDerivAt (Icc_mem_nhds hu.1 hu.2) using 1
      have hant := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc u' t₂) hcont
        (fun u hu => (hderiv u (by simpa using hu)).hasDerivWithinAt)
        (fun u hu => (BpMon4.gt08_duRadiusNegative hd hΛ (hseg (interior_subset hu))).le)
      exact hant ⟨le_rfl, hu'.2⟩ ⟨hu'.2, le_rfl⟩ hu'.2
    have hrc2 : ContinuousOn (fun v => r (u', v)) (Icc u' a) :=
      radius_slice_continuous hd hDp ⟨hu'0, hu'a⟩
    have hru' : r (u', u') = 0 :=
      (hd.2.2.2.2.2.2.1 (u', u') (hDp (diag_mem_deltaP ⟨hu'0, hu'a⟩))).2.mpr rfl
    have hy'I : y' ∈ Icc (r (u', u')) (r (u', a)) := by
      rw [hru']
      exact ⟨hy'.1.le, hy'.2.le.trans hr_mono⟩
    obtain ⟨v', hv', rfl⟩ := intermediate_value_Icc hu'a.le hrc2 hy'I
    have hv'ne : u' ≠ v' := by
      intro he
      dsimp only at hy'
      rw [← he, hru'] at hy'
      exact hy'.1.ne rfl
    exact ⟨(u', v'), ⟨mem_deltaP_iff.mpr ⟨hu'0, hv'.1, hv'.2, hu'a⟩, hv'ne⟩, rfl⟩
  exact interior_maximal hrect_sub hrect_open hmem_rect

end FullBondiRegularity

section PointwiseIdentities

variable {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
  {Ω r φ : ℝ × ℝ → ℝ} {a : ℝ}
variable (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
  (hf : ContDiffOn ℝ 3 φd (Icc 0 R)) (ha : 0 < a)
  (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q)
include hΛ hd hf ha hDp hv

/-- Graph node `MG-H2#energy-identity` (WCC2 l.1215-1226):
pointwise on `Uoff = Φ(Δ_p \ Γ)` we have `(B1w)`, `(N1)`, and the `rF` expansion
`rF = r ∂_u γ̄ ∂_r X + X (∂_u γ̄ + r ∂_u ∂_r γ̄)`; and on `interior Uoff` we have `(N2)` and
the combined differential energy identity
`∂_r(2 r (nw)²) + n(r (∂_r w)²) = r F (2 nw + ∂_r w) + (γ̄ - 1) nw ∂_r w + r ∂_r γ̄ (∂_r w)²`. -/
theorem mgH2_pointwise_identities_dev :
    let S := deltaP a \ centerLine
    let Uoff := BondiS210.bondiImage D r S
    let X := BondiS210.bondiX D r φ S
    let w := BondiS210.bondiW D r φ S
    let gb := BondiS210.bondiGamBar D r S
    let F : ℝ × ℝ → ℝ := fun q => q.2⁻¹ * partialV Uoff (fun p => sourceB Uoff gb p * X p) q
    (∀ q ∈ Uoff,
      (2 * partialU Uoff (partialV Uoff w) q + q.2⁻¹ * partialU Uoff w q -
        q.2⁻¹ * partialV Uoff (fun p => p.2 * gb p * partialV Uoff w p) q = F q) ∧
      (2 * nullDerivative Uoff gb (partialV Uoff w) q + q.2⁻¹ * nullDerivative Uoff gb w q -
        gb q / (2 * q.2) * partialV Uoff w q - partialV Uoff gb q * partialV Uoff w q = F q) ∧
      (q.2 * F q = q.2 * partialU Uoff gb q * partialV Uoff X q +
        X q * (partialU Uoff gb q + q.2 * partialU Uoff (partialV Uoff gb) q))) ∧
    (∀ q ∈ interior Uoff,
      HasDerivAt (fun t => nullDerivative Uoff gb w (q.1, t))
        (partialU Uoff (partialV Uoff w) q - partialV Uoff gb q / 2 * partialV Uoff w q -
          gb q / 2 * partialV Uoff (partialV Uoff w) q) q.2 ∧
      (2 * deriv (fun t => nullDerivative Uoff gb w (q.1, t)) q.2 +
        q.2⁻¹ * nullDerivative Uoff gb w q - gb q / (2 * q.2) * partialV Uoff w q = F q) ∧
      HasDerivAt (fun t => 2 * t * nullDerivative Uoff gb w (q.1, t) ^ 2)
        (2 * q.2 * F q * nullDerivative Uoff gb w q +
          gb q * nullDerivative Uoff gb w q * partialV Uoff w q) q.2 ∧
      (deriv (fun t => 2 * t * nullDerivative Uoff gb w (q.1, t) ^ 2) q.2 +
        nullDerivative Uoff gb (fun p => p.2 * partialV Uoff w p ^ 2) q =
        q.2 * F q * (2 * nullDerivative Uoff gb w q + partialV Uoff w q) +
          (gb q - 1) * nullDerivative Uoff gb w q * partialV Uoff w q +
          q.2 * partialV Uoff gb q * partialV Uoff w q ^ 2)) := by
  dsimp only
  set S := deltaP a \ centerLine
  set Uoff := BondiS210.bondiImage D r S
  set X := BondiS210.bondiX D r φ S
  set w := BondiS210.bondiW D r φ S
  set gb := BondiS210.bondiGamBar D r S
  let F : ℝ × ℝ → ℝ := fun q => q.2⁻¹ * partialV Uoff (fun p => sourceB Uoff gb p * X p) q
  have hSU := deltaT_uniqueDiffOn ha
  have hpast : ∀ p ∈ deltaP a, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ deltaP a :=
    deltaP_past (R := R)
  have hu := BondiS210.bondiImage_uniqueDiffOn hΛ hd hSU hDp hpast hv
  have hb1 := mgS7Reg_b1w_n1 hΛ hd hf hDp hpast hv hSU
  have hn2 := mgS7Reg_n2_interior hΛ hd hf hDp hpast hv hSU
  have hwf := BondiS210.mgW3vBondiForms hΛ hd hf hDp hpast hv hSU
  have hX := hwf.2.1
  have hwr := hwf.2.2.2.2.2.1
  have hg2 : ContDiffOn ℝ 2 gb Uoff := (mgPsiRegStepA_geometry hΛ hd hDp hpast hv hSU).1
  have hgu1 : DifferentiableOn ℝ (partialU Uoff gb) Uoff :=
    (DoubleNull.contDiffOn_partialU (n := 1) hg2 hu).differentiableOn (by norm_num)
  have hguv : ∀ q ∈ Uoff, partialU Uoff (partialV Uoff gb) q =
      partialV Uoff (partialU Uoff gb) q :=
    bondi_partials_commute hΛ hd hDp hpast hv hSU (gammaBarSourceC2 hΛ hd hDp hpast hv hSU)
  have hrpos : ∀ q ∈ Uoff, 0 < q.2 := by
    intro q hq
    dsimp only [Uoff] at hq
    rw [bondiImage_sdiff_eq hd hDp] at hq
    exact hq.2
  have hF_eq : ∀ q ∈ Uoff, q.2 * F q = q.2 * partialU Uoff gb q * partialV Uoff X q +
      X q * (partialU Uoff gb q + q.2 * partialU Uoff (partialV Uoff gb) q) := by
    intro q hq
    have hq0 := (hrpos q hq).ne'
    have hBdiff : DifferentiableWithinAt ℝ (sourceB Uoff gb) Uoff q :=
      differentiableWithinAt_snd.mul (hgu1 q hq)
    dsimp only [F] at *
    rw [mul_inv_cancel_left₀ hq0,
      DoubleNull.partialV_mul (hu q hq) hBdiff (hX.1 q hq),
      sourceB_partialV (hu q hq) (hgu1 q hq),
      ← hguv q hq]
    change (partialU Uoff gb q + q.2 * partialU Uoff (partialV Uoff gb) q) * X q +
      q.2 * partialU Uoff gb q * partialV Uoff X q = _
    ring
  refine ⟨fun q hq => ⟨(hb1 q hq).1, (hb1 q hq).2, hF_eq q hq⟩, fun q hq => ?_⟩
  have hqU : q ∈ Uoff := interior_subset hq
  have hq0 := (hrpos q hqU).ne'
  obtain ⟨hdnw, hn2eq⟩ := hn2 q hq
  have hdn_sq : HasDerivAt (fun t => 2 * t * nullDerivative Uoff gb w (q.1, t) ^ 2)
      (2 * q.2 * F q * nullDerivative Uoff gb w q +
        gb q * nullDerivative Uoff gb w q * partialV Uoff w q) q.2 := by
    have hd1 : HasDerivAt (fun t : ℝ => 2 * t) 2 q.2 := by
      simpa using (hasDerivAt_id q.2).const_mul 2
    have hd2 := hdnw.pow 2
    have hprod := hd1.mul hd2
    have hdval : deriv (fun t => nullDerivative Uoff gb w (q.1, t)) q.2 =
        partialU Uoff (partialV Uoff w) q - partialV Uoff gb q / 2 * partialV Uoff w q -
          gb q / 2 * partialV Uoff (partialV Uoff w) q := hdnw.deriv
    rw [← hdval] at hprod
    convert hprod using 1
    have hn2' : 2 * q.2 * deriv (fun t => nullDerivative Uoff gb w (q.1, t)) q.2 =
        q.2 * F q - nullDerivative Uoff gb w q + gb q / 2 * partialV Uoff w q := by
      have hFdef : partialV Uoff (fun p => sourceB Uoff gb p * X p) q = q.2 * F q := by
        dsimp only [F]
        exact (mul_inv_cancel_left₀ hq0 _).symm
      have hmul := congrArg (fun z => 2 * q.2 * z) hn2eq
      have hL : 2 * q.2 * (2 * deriv (fun t => nullDerivative Uoff gb w (q.1, t)) q.2 +
          q.2⁻¹ * nullDerivative Uoff gb w q - gb q / (2 * q.2) * partialV Uoff w q) =
          2 * (2 * q.2 * deriv (fun t => nullDerivative Uoff gb w (q.1, t)) q.2) +
            2 * nullDerivative Uoff gb w q - gb q * partialV Uoff w q := by
        have h1 : q.2 * q.2⁻¹ = 1 := mul_inv_cancel₀ hq0
        have h2 : (2 * q.2) * (gb q / (2 * q.2)) = gb q :=
          mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hq0)
        linear_combination (2 * nullDerivative Uoff gb w q) * h1 - (partialV Uoff w q) * h2
      have hR : 2 * q.2 * (q.2⁻¹ * partialV Uoff (fun p => sourceB Uoff gb p * X p) q) =
          2 * (q.2 * F q) := by
        rw [mul_assoc, mul_inv_cancel_left₀ hq0, hFdef]
      linarith only [hmul, hL, hR]
    calc
      2 * q.2 * F q * nullDerivative Uoff gb w q +
          gb q * nullDerivative Uoff gb w q * partialV Uoff w q
        = 2 * nullDerivative Uoff gb w q ^ 2 +
            2 * nullDerivative Uoff gb w q *
              (q.2 * F q - nullDerivative Uoff gb w q + gb q / 2 * partialV Uoff w q) := by ring
      _ = 2 * nullDerivative Uoff gb w q ^ 2 +
            2 * nullDerivative Uoff gb w q *
              (2 * q.2 * deriv (fun t => nullDerivative Uoff gb w (q.1, t)) q.2) := by rw [← hn2']
      _ = _ := by
        rw [Pi.pow_apply]
        dsimp only [Uoff, gb, w, S]
        rw [Prod.eta q]
        ring
  have hnw_comb : deriv (fun t => 2 * t * nullDerivative Uoff gb w (q.1, t) ^ 2) q.2 +
      nullDerivative Uoff gb (fun p => p.2 * partialV Uoff w p ^ 2) q =
      q.2 * F q * (2 * nullDerivative Uoff gb w q + partialV Uoff w q) +
        (gb q - 1) * nullDerivative Uoff gb w q * partialV Uoff w q +
        q.2 * partialV Uoff gb q * partialV Uoff w q ^ 2 := by
    rw [hdn_sq.deriv]
    have hdr_sq : partialU Uoff (fun p => p.2 * partialV Uoff w p ^ 2) q =
        2 * q.2 * partialV Uoff w q * partialU Uoff (partialV Uoff w) q := by
      have hm := DoubleNull.partialU_mul (hu q hqU) differentiableWithinAt_snd ((hwr.1 q hqU).fun_pow 2)
      have hs := DoubleNull.partialU_sq (hu q hqU) (hwr.1 q hqU)
      rw [hm, radial_partialU (hu q hqU), hs]
      ring
    have hdv_sq : partialV Uoff (fun p => p.2 * partialV Uoff w p ^ 2) q =
        partialV Uoff w q ^ 2 +
          2 * q.2 * partialV Uoff w q * partialV Uoff (partialV Uoff w) q := by
      have hm := DoubleNull.partialV_mul (hu q hqU) differentiableWithinAt_snd ((hwr.1 q hqU).fun_pow 2)
      have hs := DoubleNull.partialV_sq (hu q hqU) (hwr.1 q hqU)
      rw [hm, radial_partialV (hu q hqU), hs]
      ring
    have hn_sq : nullDerivative Uoff gb (fun p => p.2 * partialV Uoff w p ^ 2) q =
        -(gb q / 2) * partialV Uoff w q ^ 2 +
          2 * q.2 * partialV Uoff w q * nullDerivative Uoff gb (partialV Uoff w) q := by
      unfold nullDerivative
      rw [hdr_sq, hdv_sq]
      ring
    have hn1_mul : 2 * q.2 * nullDerivative Uoff gb (partialV Uoff w) q =
        q.2 * F q - nullDerivative Uoff gb w q + gb q / 2 * partialV Uoff w q +
          q.2 * partialV Uoff gb q * partialV Uoff w q := by
      have hFdef : partialV Uoff (fun p => sourceB Uoff gb p * X p) q = q.2 * F q := by
        dsimp only [F]
        exact (mul_inv_cancel_left₀ hq0 _).symm
      have hmul := congrArg (fun z => 2 * q.2 * z) (hb1 q hqU).2
      have hL : 2 * q.2 * (2 * nullDerivative Uoff gb (partialV Uoff w) q +
          q.2⁻¹ * nullDerivative Uoff gb w q - gb q / (2 * q.2) * partialV Uoff w q -
          partialV Uoff gb q * partialV Uoff w q) =
          2 * (2 * q.2 * nullDerivative Uoff gb (partialV Uoff w) q) +
            2 * nullDerivative Uoff gb w q - gb q * partialV Uoff w q -
            2 * (q.2 * partialV Uoff gb q * partialV Uoff w q) := by
        have h1 : q.2 * q.2⁻¹ = 1 := mul_inv_cancel₀ hq0
        have h2 : (2 * q.2) * (gb q / (2 * q.2)) = gb q :=
          mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hq0)
        linear_combination (2 * nullDerivative Uoff gb w q) * h1 - (partialV Uoff w q) * h2
      have hR : 2 * q.2 * (q.2⁻¹ * partialV Uoff (fun p => sourceB Uoff gb p * X p) q) =
          2 * (q.2 * F q) := by
        rw [mul_assoc, mul_inv_cancel_left₀ hq0, hFdef]
      linarith only [hmul, hL, hR]
    rw [hn_sq]
    calc
      2 * q.2 * F q * nullDerivative Uoff gb w q +
          gb q * nullDerivative Uoff gb w q * partialV Uoff w q +
          (-(gb q / 2) * partialV Uoff w q ^ 2 +
            2 * q.2 * partialV Uoff w q * nullDerivative Uoff gb (partialV Uoff w) q)
        = 2 * q.2 * F q * nullDerivative Uoff gb w q +
            gb q * nullDerivative Uoff gb w q * partialV Uoff w q +
            (-(gb q / 2) * partialV Uoff w q ^ 2 +
              partialV Uoff w q * (2 * q.2 * nullDerivative Uoff gb (partialV Uoff w) q)) := by ring
      _ = 2 * q.2 * F q * nullDerivative Uoff gb w q +
            gb q * nullDerivative Uoff gb w q * partialV Uoff w q +
            (-(gb q / 2) * partialV Uoff w q ^ 2 +
              partialV Uoff w q * (q.2 * F q - nullDerivative Uoff gb w q +
                gb q / 2 * partialV Uoff w q + q.2 * partialV Uoff gb q * partialV Uoff w q)) := by
            rw [hn1_mul]
      _ = _ := by ring
  exact ⟨hdnw, hn2eq, hdn_sq, hnw_comb⟩

end PointwiseIdentities

section GeneratorAndAssembly

variable {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
  {Ω r φ : ℝ × ℝ → ℝ} {a : ℝ}
variable (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
  (hf : ContDiffOn ℝ 3 φd (Icc 0 R))
  (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q)
include hΛ hd hf hDp hv

omit hΛ hd hf hDp hv in
/-- Generic transport product formula along an incoming generator with tangent `(1, -γ̄/2)` and
Jacobian ODE `dv/ds = -(1/2) (∂_r γ̄) v`. -/
lemma incoming_generator_scalar_product {U : Set (ℝ × ℝ)} {I : Set ℝ}
    {f gb : ℝ × ℝ → ℝ} {χ : ℝ → ℝ × ℝ} {v : ℝ → ℝ} {s : ℝ}
    (hfU : DifferentiableWithinAt ℝ f U (χ s))
    (hχ : HasDerivWithinAt χ (1, -(gb (χ s)) / 2) I s) (hmap : MapsTo χ I U)
    (hvd : HasDerivWithinAt v (-(1 / 2) * partialV U gb (χ s) * v s) I s) :
    HasDerivWithinAt (fun t => f (χ t) * v t)
      (v s * (nullDerivative U gb f (χ s) - 1 / 2 * partialV U gb (χ s) * f (χ s))) I s := by
  have hfc := incoming_generator_derivative hfU hχ hmap
  have hprod := hfc.mul hvd
  convert hprod using 1
  unfold nullDerivative
  ring

/-- Along each fixed interior Bondi time `s = u_B(t)` with `u₀ < t < u₁`, integrating the flux
divergence `2 rF nw + γ̄ nw ∂_r w` from `0` to `R₁(s)` yields `2 R₁(s) (nw)²(s, R₁(s))`. -/
lemma radial_flux_integrated {u₀ r₁ u₁ : ℝ} (hu : u₀ ∈ Ico 0 a)
    (hr₁ : r₁ ∈ Ioc 0 (r (u₀, a))) (h01 : u₀ < u₁) (h1a : u₁ < a)
    (h1v : u₁ ≤ generatorV hd hDp hv hu r₁ ⟨hr₁.1.le, hr₁.2⟩)
    {s : ℝ} (hs : s ∈ Ioo (uB D r u₀) (uB D r u₁)) :
    let U := bondiImage D r a
    let w := bondiW D r φ a
    let X := bondiX D r φ a
    let gb := bondiGamBar D r a
    let nw := nullDerivative U gb w
    let rF : ℝ × ℝ → ℝ := fun q =>
      q.2 * partialU U gb q * partialV U X q +
        X q * (partialU U gb q + q.2 * partialU U (partialV U gb) q)
    let R₁ := fun s' => generatorRadius hd hDp hv hu s' r₁
    (∫ y in (0 : ℝ)..R₁ s, (2 * rF (s, y) * nw (s, y) + gb (s, y) * nw (s, y) * partialV U w (s, y))) =
      2 * R₁ s * nw (s, R₁ s) ^ 2 := by
  dsimp only
  have ha : 0 < a := hu.1.trans_lt hu.2
  have hm := uB_strictMono hd hDp hΛ ha.le
  obtain ⟨t, ht, hts⟩ := uB_exists_time hd hΛ hDp hv hu h01.le h1a ⟨hs.1.le, hs.2.le⟩
  have ht_oo : t ∈ Ioo u₀ u₁ := by
    refine ⟨?_, ?_⟩
    · by_contra hle
      have hge := hm.monotoneOn ⟨hu.1.trans ht.1, (ht.2.trans_lt h1a).le⟩ ⟨hu.1, hu.2.le⟩
        (not_lt.mp hle)
      linarith [hts, hs.1]
    · by_contra hle
      have hge := hm.monotoneOn ⟨hu.1.trans h01.le, h1a.le⟩ ⟨hu.1.trans ht.1, (ht.2.trans_lt h1a).le⟩
        (not_lt.mp hle)
      linarith [hts, hs.2]
  have ht0a : t ∈ Ioo 0 a := ⟨hu.1.trans_lt ht_oo.1, lt_trans ht_oo.2 h1a⟩
  have htI : t ∈ Ico u₀ a := ⟨ht_oo.1.le, ht0a.2⟩
  have hv₁ := generatorV_spec hd hDp hv hu ⟨hr₁.1.le, hr₁.2⟩
  have hle : r (u₀, t) ≤ r₁ := by
    rw [← hv₁.2]
    exact (radius_slice_strictMono hd hDp hv hu).monotoneOn ⟨htI.1, htI.2.le⟩ hv₁.1
      (ht_oo.2.le.trans h1v)
  have hReq : generatorRadius hd hDp hv hu s r₁ = r (t, generatorV hd hDp hv hu r₁ ⟨hr₁.1.le, hr₁.2⟩) := by
    rw [← hts, generatorRadius_eq hd hΛ hDp hv hu htI ⟨hle, hr₁.2⟩,
      ← generatorV_eq_sliceInverse hd hDp hv hu ⟨hr₁.1.le, hr₁.2⟩]
  have hRpos : 0 < generatorRadius hd hDp hv hu s r₁ := by
    rw [hReq]
    have htv : t < generatorV hd hDp hv hu r₁ ⟨hr₁.1.le, hr₁.2⟩ := lt_of_lt_of_le ht_oo.2 h1v
    have hz : r (t, t) = 0 :=
      (hd.2.2.2.2.2.2.1 _ (hDp (diag_mem_deltaP ⟨ht0a.1.le, ht0a.2⟩))).2.mpr rfl
    calc
      (0 : ℝ) = r (t, t) := hz.symm
      _ < r (t, generatorV hd hDp hv hu r₁ ⟨hr₁.1.le, hr₁.2⟩) :=
        radius_slice_strictMono hd hDp hv ⟨ht0a.1.le, ht0a.2⟩ ⟨le_rfl, ht0a.2.le⟩
          ⟨htv.le, hv₁.1.2⟩ htv
  have hRa : generatorRadius hd hDp hv hu s r₁ ≤ r (t, a) := by
    rw [hReq]
    exact (radius_slice_strictMono hd hDp hv ⟨ht0a.1.le, ht0a.2⟩).monotoneOn
      ⟨ht_oo.2.le.trans h1v, hv₁.1.2⟩ ⟨ht0a.2.le, le_rfl⟩ hv₁.1.2
  set U := bondiImage D r a
  set w := bondiW D r φ a
  set X := bondiX D r φ a
  set gb := bondiGamBar D r a
  set nw := nullDerivative U gb w
  set Rval := generatorRadius hd hDp hv hu s r₁
  have hsec : MapsTo (fun y => (s, y)) (Icc 0 Rval) U := by
    intro y hy
    obtain ⟨v, _, hp, he⟩ := section_mem hΛ hd hDp hv hu htI ⟨hy.1, hy.2.trans hRa⟩
    rw [← hts]
    exact ⟨(t, v), hp, he⟩
  obtain ⟨_, hwr, hnw, hXr, hgu, _, hguv, _⟩ := fullBondi_partials_continuousOn hΛ hd ha hDp hv
  have hgc := (fullBondi_gb_C2 hΛ hd ha hDp hv).continuousOn
  have hXc : ContinuousOn X U := (fullBondi_w_X_C1 hΛ hd ha hDp hv).2.continuousOn
  have hg_cont : ContinuousOn (fun y => 2 * y * nw (s, y) ^ 2) (Icc 0 Rval) :=
    (continuousOn_const.mul continuousOn_id).mul ((hnw.comp (continuousOn_const.prodMk continuousOn_id) hsec).pow 2)
  let rF : ℝ × ℝ → ℝ := fun q =>
    q.2 * partialU U gb q * partialV U X q +
      X q * (partialU U gb q + q.2 * partialU U (partialV U gb) q)
  have hrF_cont : ContinuousOn rF U :=
    ((continuousOn_snd.mul hgu).mul hXr).add
      (hXc.mul (hgu.add (continuousOn_snd.mul hguv)))
  have hflux_cont : ContinuousOn
      (fun y => 2 * rF (s, y) * nw (s, y) + gb (s, y) * nw (s, y) * partialV U w (s, y))
      (Icc 0 Rval) := by
    have c1 := hrF_cont.comp (continuousOn_const.prodMk continuousOn_id) hsec
    have c2 := hnw.comp (continuousOn_const.prodMk continuousOn_id) hsec
    have c3 := hgc.comp (continuousOn_const.prodMk continuousOn_id) hsec
    have c4 := hwr.comp (continuousOn_const.prodMk continuousOn_id) hsec
    exact ((continuousOn_const.mul c1).mul c2).add ((c3.mul c2).mul c4)
  have hderiv : ∀ y ∈ Ioo 0 Rval, HasDerivAt (fun y' => 2 * y' * nw (s, y') ^ 2)
      (2 * rF (s, y) * nw (s, y) + gb (s, y) * nw (s, y) * partialV U w (s, y)) y := by
    intro y hy
    have hy_a : y ∈ Ioo 0 (r (t, a)) := ⟨hy.1, hy.2.trans_le hRa⟩
    have hint : (s, y) ∈ interior (BondiS210.bondiImage D r (deltaP a \ centerLine)) := by
      rw [← hts]
      exact interior_bondiImage_sdiff hΛ hd ha hDp ht0a hy_a
    have hpt := (mgH2_pointwise_identities_dev hΛ hd hf ha hDp hv).2 (s, y) hint
    have hmemOff : (s, y) ∈ BondiS210.bondiImage D r (deltaP a \ centerLine) := interior_subset hint
    have hUeq : BondiS210.bondiImage D r (deltaP a \ centerLine) =ᶠ[𝓝 (s, y)] U :=
      bondiImage_sdiff_eventuallyEq hd hDp hmemOff
    have hnw_congr : (fun y' => nullDerivative (BondiS210.bondiImage D r (deltaP a \ centerLine))
        (BondiS210.bondiGamBar D r (deltaP a \ centerLine))
        (BondiS210.bondiW D r φ (deltaP a \ centerLine)) (s, y')) =ᶠ[𝓝 y]
        (fun y' => nw (s, y')) := by
      have hopen : IsOpen (interior (BondiS210.bondiImage D r (deltaP a \ centerLine))) :=
        isOpen_interior
      have hmem_int : (fun y' : ℝ => (s, y')) ⁻¹'
          interior (BondiS210.bondiImage D r (deltaP a \ centerLine)) ∈ 𝓝 y :=
        (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
          (hopen.mem_nhds hint)
      filter_upwards [hmem_int] with y' hy'
      exact (bondi_sdiff_w_fields hΛ hd ha hDp hv hf (interior_subset hy')).2.2.2.2.2.2.2.2.2.1
    have hdnw_sq : HasDerivAt (fun y' => 2 * y' * nw (s, y') ^ 2)
        (2 * (s, y).2 * ((s, y).2⁻¹ * partialV (BondiS210.bondiImage D r (deltaP a \ centerLine))
            (fun p => sourceB (BondiS210.bondiImage D r (deltaP a \ centerLine))
              (BondiS210.bondiGamBar D r (deltaP a \ centerLine)) p *
              BondiS210.bondiX D r φ (deltaP a \ centerLine) p) (s, y)) *
          nullDerivative (BondiS210.bondiImage D r (deltaP a \ centerLine))
            (BondiS210.bondiGamBar D r (deltaP a \ centerLine))
            (BondiS210.bondiW D r φ (deltaP a \ centerLine)) (s, y) +
          BondiS210.bondiGamBar D r (deltaP a \ centerLine) (s, y) *
            nullDerivative (BondiS210.bondiImage D r (deltaP a \ centerLine))
              (BondiS210.bondiGamBar D r (deltaP a \ centerLine))
              (BondiS210.bondiW D r φ (deltaP a \ centerLine)) (s, y) *
            partialV (BondiS210.bondiImage D r (deltaP a \ centerLine))
              (BondiS210.bondiW D r φ (deltaP a \ centerLine)) (s, y)) y :=
      hpt.2.2.1.congr_of_eventuallyEq (by
        filter_upwards [hnw_congr] with y' hy'
        rw [hy'])
    have hbr := bondi_sdiff_w_fields hΛ hd ha hDp hv hf hmemOff
    have hbr0 := bondi_sdiff_fields hΛ hd ha hDp hv hmemOff
    have hrF_off := ((mgH2_pointwise_identities_dev hΛ hd hf ha hDp hv).1 (s, y) hmemOff).2.2
    have hrF_eq : (s, y).2 * ((s, y).2⁻¹ * partialV (BondiS210.bondiImage D r (deltaP a \ centerLine))
        (fun p => sourceB (BondiS210.bondiImage D r (deltaP a \ centerLine))
          (BondiS210.bondiGamBar D r (deltaP a \ centerLine)) p *
          BondiS210.bondiX D r φ (deltaP a \ centerLine) p) (s, y)) = rF (s, y) := by
      dsimp only at hrF_off
      rw [hrF_off]
      dsimp only [rF]
      rw [hbr.2.2.2.1, hbr.2.2.2.2.2.2.1, hbr0.1, hbr.2.2.2.2.1]
    rw [mul_assoc 2 (s, y).2, hrF_eq, hbr.2.2.2.2.2.2.2.2.2.1, hbr0.2.1, hbr.2.2.1] at hdnw_sq
    exact hdnw_sq
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hRpos.le hg_cont hderiv
    (hflux_cont.intervalIntegrable_of_Icc hRpos.le)
  simpa using hFTC

omit hΛ hf in
lemma generator_h2_transport_prep {u₀ r₁ u₁ : ℝ} (hu : u₀ ∈ Ico 0 a)
    (hr₁ : r₁ ∈ Ioc 0 (r (u₀, a))) (_h01 : u₀ < u₁) (_h1a : u₁ < a)
    {r₀ : ℝ} (hr₀ : r₀ ∈ Ioo 0 r₁) :
    let v₀ := generatorV hd hDp hv hu r₀ ⟨hr₀.1.le, hr₀.2.le.trans hr₁.2⟩
    u₀ < v₀ ∧ v₀ < a := by
  have hr₀' : r₀ ∈ Ico 0 (r (u₀, a)) := ⟨hr₀.1.le, hr₀.2.trans_le hr₁.2⟩
  have hspec := generatorV_spec hd hDp hv hu ⟨hr₀'.1, hr₀'.2.le⟩
  have hz : r (u₀, u₀) = 0 :=
    (hd.2.2.2.2.2.2.1 _ (slice_mem hDp hu ⟨le_rfl, hu.2.le⟩)).2.mpr rfl
  have hv₀pos : u₀ < generatorV hd hDp hv hu r₀ ⟨hr₀'.1, hr₀'.2.le⟩ := by
    apply lt_of_le_of_ne hspec.1.1
    intro he
    rw [← he, hz] at hspec
    exact hr₀.1.ne hspec.2
  have hv₀lt : generatorV hd hDp hv hu r₀ ⟨hr₀'.1, hr₀'.2.le⟩ < a := by
    apply lt_of_le_of_ne hspec.1.2
    intro he
    rw [he] at hspec
    exact hr₀'.2.ne hspec.2.symm
  exact ⟨hv₀pos, hv₀lt⟩

/-- Generator-wise integrated `H²` transport identity along any interior generator `r₀ ∈ (0, r₁)`
over `[u_B(u₀), min (u_Γ(r₀)) (u_B(u₁))]`. -/
lemma generator_h2_transport {u₀ r₁ u₁ : ℝ} (hu : u₀ ∈ Ico 0 a)
    (hr₁ : r₁ ∈ Ioc 0 (r (u₀, a))) (h01 : u₀ < u₁) (h1a : u₁ < a)
    {r₀ : ℝ} (hr₀ : r₀ ∈ Ioo 0 r₁) :
    let U := bondiImage D r a
    let w := bondiW D r φ a
    let X := bondiX D r φ a
    let gb := bondiGamBar D r a
    let nw := nullDerivative U gb w
    let rF : ℝ × ℝ → ℝ := fun q =>
      q.2 * partialU U gb q * partialV U X q +
        X q * (partialU U gb q + q.2 * partialU U (partialV U gb) q)
    let fluxDiv : ℝ × ℝ → ℝ := fun q => 2 * rF q * nw q + gb q * nw q * partialV U w q
    let errSum : ℝ × ℝ → ℝ := fun q =>
      q.2 * partialU U gb q * partialV U X q * (2 * nw q + partialV U w q) +
        1 / 2 * q.2 * partialV U gb q * partialV U w q ^ 2 +
        (gb q - 1) * nw q * partialV U w q +
        X q * (partialU U gb q + q.2 * partialU U (partialV U gb) q) * (2 * nw q + partialV U w q)
    let s0 := uB D r u₀
    let b := min (generatorEndTime D r u₀ a r₀) (uB D r u₁)
    let χ : ℝ → ℝ × ℝ := fun s => (s, generatorRadius hd hDp hv hu s r₀)
    (χ b).2 * partialV U w (χ b) ^ 2 * volumeForm hd hDp hv hu b r₀ +
      ∫ s in s0..b, volumeForm hd hDp hv hu s r₀ * fluxDiv (χ s) =
      (χ s0).2 * partialV U w (χ s0) ^ 2 * volumeForm hd hDp hv hu s0 r₀ +
        ∫ s in s0..b, volumeForm hd hDp hv hu s r₀ * errSum (χ s) := by
  dsimp only
  have ha : 0 < a := hu.1.trans_lt hu.2
  have hm := uB_strictMono hd hDp hΛ ha.le
  have hr₀' : r₀ ∈ Ico 0 (r (u₀, a)) := ⟨hr₀.1.le, hr₀.2.trans_le hr₁.2⟩
  have hr₀c : r₀ ∈ Icc 0 (r (u₀, a)) := ⟨hr₀'.1, hr₀'.2.le⟩
  obtain ⟨v₀, hv₀I, hv₀eq, htimes, -, -⟩ := mgDomain_interiorGenerator hd hΛ hDp hv hu hr₀'
  obtain ⟨hv₀pos, hv₀lt⟩ := generator_h2_transport_prep hd hDp hv hu hr₁ h01 h1a hr₀
  rw [hv₀eq] at hv₀pos hv₀lt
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
      exact hm ⟨hu.1, hu.2.le⟩ ⟨hu.1.trans hv₀I.1, hv₀I.2.le⟩ hv₀pos
    · exact hm ⟨hu.1, hu.2.le⟩ ⟨hu.1.trans h01.le, h1a.le⟩ h01
  have hsub : Icc s0 b ⊆ generatorTimes hd hDp hv hu r₀ hr₀c := by
    rw [htimes, ← hsend_eq]
    exact Icc_subset_Icc_right (min_le_left _ _)
  set U := bondiImage D r a
  set w := bondiW D r φ a
  set X := bondiX D r φ a
  set gb := bondiGamBar D r a
  set nw := nullDerivative U gb w
  set χ : ℝ → ℝ × ℝ := fun s => (s, generatorRadius hd hDp hv hu s r₀)
  set v : ℝ → ℝ := fun s => volumeForm hd hDp hv hu s r₀
  have hχ_eq : ∀ s (hs : s ∈ generatorTimes hd hDp hv hu r₀ hr₀c),
      χ s = chi hd hDp hv hu r₀ hr₀c s hs := by
    intro s hs
    exact Prod.ext rfl (generatorRadius_chi hd hΛ hDp hv hu hr₀c hs)
  have hχ_mem : ∀ s ∈ Icc s0 b, χ s ∈ U := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := hsub hs
    have hs'' : uB D r t ∈ generatorTimes hd hDp hv hu r₀ hr₀c := ⟨t, ht, rfl⟩
    rw [hχ_eq _ hs'', chi_eq_chartMap hd hΛ hDp hv hu hr₀c ht hs'']
    have hV := generatorV_spec hd hDp hv hu hr₀c
    exact mem_image_of_mem _ (mem_deltaP_iff.mpr ⟨hu.1.trans ht.1.1, ht.1.2, hV.1.2, ht.2⟩)
  have hχ_cont : ContinuousOn χ (Icc s0 b) := by
    refine continuousOn_id.prodMk ?_
    set T : ℝ → ℝ := Function.invFunOn (uB D r) (Icc 0 a)
    have hTc : ContinuousOn T (uB D r '' Icc 0 a) :=
      Gt36P.Chart.gt36_continuousOn_invFunOn isCompact_Icc (uB_continuous hd hDp hΛ ha.le)
        hm.injOn
    have hTt : ∀ t ∈ Icc 0 a, T (uB D r t) = t := fun t ht => hm.injOn.leftInvOn_invFunOn ht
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
      exact hDp (mem_deltaP_iff.mpr ⟨hu.1.trans ht.1.1, by rw [← hv₀eq]; exact ht.1.2,
        hv₀I.2.le, ht.2⟩)
    refine hRc.congr (fun s hs => ?_)
    obtain ⟨t, ht, hts⟩ := hsub hs
    have hTs : T s = t := by rw [← hts]; exact hTt t ⟨hu.1.trans ht.1.1, ht.2.le⟩
    have hs'' : uB D r t ∈ generatorTimes hd hDp hv hu r₀ hr₀c := ⟨t, ht, rfl⟩
    dsimp only
    rw [hTs, ← hts, generatorRadius_chi hd hΛ hDp hv hu hr₀c hs'',
      chi_on_line hd hΛ hDp hv hu hr₀c ⟨hu.1.trans ht.1.1, ht.2.le⟩ hs'', hv₀eq]
  have hv_cont : ContinuousOn v (Icc s0 b) := fun s hs =>
    (volumeForm_hasDeriv hd hΛ hDp hv hu hr₀c (hsub hs)).continuousWithinAt.mono hsub
  obtain ⟨_, hwr, hnw, hXr, hgu, hgr, hguv, _⟩ := fullBondi_partials_continuousOn hΛ hd ha hDp hv
  have hgc := (fullBondi_gb_C2 hΛ hd ha hDp hv).continuousOn
  have hXc := (fullBondi_w_X_C1 hΛ hd ha hDp hv).2.continuousOn
  have hf_cont : ContinuousOn (fun s => (χ s).2 * partialV U w (χ s) ^ 2 * v s) (Icc s0 b) :=
    ((continuousOn_snd.comp hχ_cont hχ_mem).mul
      ((hwr.comp hχ_cont hχ_mem).pow 2)).mul hv_cont
  let rF : ℝ × ℝ → ℝ := fun q =>
    q.2 * partialU U gb q * partialV U X q +
      X q * (partialU U gb q + q.2 * partialU U (partialV U gb) q)
  let fluxDiv : ℝ × ℝ → ℝ := fun q => 2 * rF q * nw q + gb q * nw q * partialV U w q
  let errSum : ℝ × ℝ → ℝ := fun q =>
    q.2 * partialU U gb q * partialV U X q * (2 * nw q + partialV U w q) +
      1 / 2 * q.2 * partialV U gb q * partialV U w q ^ 2 +
      (gb q - 1) * nw q * partialV U w q +
      X q * (partialU U gb q + q.2 * partialU U (partialV U gb) q) * (2 * nw q + partialV U w q)
  have hflux_U : ContinuousOn fluxDiv U :=
    ((continuousOn_const.mul
      (((continuousOn_snd.mul hgu).mul hXr).add (hXc.mul (hgu.add (continuousOn_snd.mul hguv))))).mul
      hnw).add ((hgc.mul hnw).mul hwr)
  have herr_U : ContinuousOn errSum U :=
    ((((((continuousOn_snd.mul hgu).mul hXr).mul ((continuousOn_const.mul hnw).add hwr)).add
      (((continuousOn_const.mul continuousOn_snd).mul hgr).mul (hwr.pow 2))).add
      (((hgc.sub continuousOn_const).mul hnw).mul hwr)).add
      ((hXc.mul (hgu.add (continuousOn_snd.mul hguv))).mul
        ((continuousOn_const.mul hnw).add hwr)))
  have hD_cont : ContinuousOn (fun s => v s * (-fluxDiv (χ s) + errSum (χ s))) (Icc s0 b) :=
    hv_cont.mul ((hflux_U.comp hχ_cont hχ_mem).neg.add (herr_U.comp hχ_cont hχ_mem))
  have hderiv : ∀ s ∈ Ioo s0 b,
      HasDerivAt (fun t => (χ t).2 * partialV U w (χ t) ^ 2 * v t)
        (v s * (-fluxDiv (χ s) + errSum (χ s))) s := by
    intro s hs
    have hsI : s ∈ Icc s0 b := ⟨hs.1.le, hs.2.le⟩
    have hsG : s ∈ generatorTimes hd hDp hv hu r₀ hr₀c := hsub hsI
    have hs_lt_end : s < send := hs.2.trans_le (min_le_left _ _)
    obtain ⟨t, ht, rfl⟩ := hsG
    have htv₀ : t < v₀ := by
      by_contra hge
      have := hm.monotoneOn ⟨hu.1.trans hv₀I.1, hv₀I.2.le⟩ ⟨hu.1.trans ht.1.1, ht.2.le⟩
        (not_lt.mp hge)
      rw [← hsend_eq] at this
      exact hs_lt_end.not_ge this
    have ht0a : t ∈ Ioo 0 a := by
      refine ⟨?_, ht.2⟩
      apply lt_of_le_of_ne (hu.1.trans ht.1.1)
      intro h0
      have hu0 : u₀ = 0 := le_antisymm (ht.1.1.trans_eq h0.symm) hu.1
      rw [← h0, ← hu0] at hs
      exact hs.1.ne rfl
    have hχ_pt : χ (uB D r t) = chartMap (uB D r) r (t, v₀) := by
      rw [hχ_eq _ ⟨t, ht, rfl⟩, chi_eq_chartMap hd hΛ hDp hv hu hr₀c ht ⟨t, ht, rfl⟩, hv₀eq]
    have hrv₀_pos : 0 < r (t, v₀) := by
      have hz : r (t, t) = 0 := (hd.2.2.2.2.2.2.1 _ (hDp (diag_mem_deltaP ⟨ht0a.1.le, ht0a.2⟩))).2.mpr rfl
      rw [← hz]
      exact radius_slice_strictMono hd hDp hv ⟨ht0a.1.le, ht0a.2⟩ ⟨le_rfl, ht0a.2.le⟩
        ⟨htv₀.le, hv₀I.2.le⟩ htv₀
    have hrv₀_lt : r (t, v₀) < r (t, a) :=
      radius_slice_strictMono hd hDp hv ⟨ht0a.1.le, ht0a.2⟩ ⟨htv₀.le, hv₀I.2.le⟩
        ⟨ht0a.2.le, le_rfl⟩ hv₀lt
    have hint : χ (uB D r t) ∈ interior (BondiS210.bondiImage D r (deltaP a \ centerLine)) := by
      rw [hχ_pt]
      change (uB D r t, r (t, v₀)) ∈ interior (BondiS210.bondiImage D r (deltaP a \ centerLine))
      exact interior_bondiImage_sdiff hΛ hd ha hDp ht0a ⟨hrv₀_pos, hrv₀_lt⟩
    have hmemOff : χ (uB D r t) ∈ BondiS210.bondiImage D r (deltaP a \ centerLine) :=
      interior_subset hint
    have hnhds : generatorTimes hd hDp hv hu r₀ hr₀c ∈ 𝓝 (uB D r t) := by
      rw [htimes, ← hsend_eq]
      exact Icc_mem_nhds hs.1 hs_lt_end
    have hmap_U : MapsTo χ (Ioo s0 b) U := fun s' hs' => hχ_mem s' ⟨hs'.1.le, hs'.2.le⟩
    have hχ_dwithin : HasDerivWithinAt χ (1, -gb (χ (uB D r t)) / 2)
        (generatorTimes hd hDp hv hu r₀ hr₀c) (uB D r t) := by
      have htan := chi_tangent hd hΛ hDp hv hu hr₀c ht χ hχ_eq
      rw [hv₀eq] at htan
      have hpS : (t, v₀) ∈ deltaP a :=
        mem_deltaP_iff.mpr ⟨hu.1.trans ht.1.1, htv₀.le, hv₀I.2.le, ht.2⟩
      have hgb_val : bondiGammabarB D r (t, v₀) = gb (χ (uB D r t)) := by
        rw [hχ_pt]
        unfold gb bondiGamBar bondiPullback
        rw [left_inv hΛ hd ha hDp hv hpS]
      rwa [hgb_val] at htan
    have hχ_doo : HasDerivWithinAt χ (1, -gb (χ (uB D r t)) / 2) (Ioo s0 b) (uB D r t) :=
      (hχ_dwithin.hasDerivAt hnhds).hasDerivWithinAt
    have hv_doo : HasDerivWithinAt v
        (-(1 / 2) * partialV U gb (χ (uB D r t)) * v (uB D r t)) (Ioo s0 b) (uB D r t) :=
      ((volumeForm_hasDeriv hd hΛ hDp hv hu hr₀c ⟨t, ht, rfl⟩).congr_of_eventuallyEq
        (by filter_upwards with s'; rfl) rfl |> fun h => by
          rw [← hχ_eq _ ⟨t, ht, rfl⟩] at h
          exact (h.hasDerivAt hnhds).hasDerivWithinAt)
    have hbr := bondi_sdiff_w_fields hΛ hd ha hDp hv hf hmemOff
    have hfU : DifferentiableWithinAt ℝ (fun q => q.2 * partialV U w q ^ 2) U (χ (uB D r t)) :=
      differentiableWithinAt_snd.mul (hbr.2.2.2.2.2.2.2.2.2.2.2.pow 2)
    have hprod := (incoming_generator_scalar_product hfU hχ_doo hmap_U hv_doo).hasDerivAt
      (isOpen_Ioo.mem_nhds hs)
    convert hprod using 1
    have hpt := (mgH2_pointwise_identities_dev hΛ hd hf ha hDp hv).2 (χ (uB D r t)) hint
    have hrF_off := ((mgH2_pointwise_identities_dev hΛ hd hf ha hDp hv).1 (χ (uB D r t)) hmemOff).2.2
    have hbr0 := bondi_sdiff_fields hΛ hd ha hDp hv hmemOff
    set S := deltaP a \ centerLine
    set Uoff := BondiS210.bondiImage D r S
    set wOff := BondiS210.bondiW D r φ S
    set XOff := BondiS210.bondiX D r φ S
    set gbOff := BondiS210.bondiGamBar D r S
    have hUeq : Uoff =ᶠ[𝓝 (χ (uB D r t))] U := bondiImage_sdiff_eventuallyEq hd hDp hmemOff
    have hUoff_m : Uoff ∈ 𝓝 (χ (uB D r t)) := by
      have ho : IsOpen (interior Uoff) := isOpen_interior
      exact mem_of_superset (ho.mem_nhds hint) interior_subset
    have hcongr_f : (fun q => q.2 * partialV Uoff wOff q ^ 2) =ᶠ[𝓝 (χ (uB D r t))]
        (fun q => q.2 * partialV U w q ^ 2) := by
      filter_upwards [hUoff_m] with q hq
      rw [(bondi_sdiff_w_fields hΛ hd ha hDp hv hf hq).2.2.1]
    have hU1 : partialU U (fun q => q.2 * partialV U w q ^ 2) (χ (uB D r t)) =
        partialU Uoff (fun q => q.2 * partialV Uoff wOff q ^ 2) (χ (uB D r t)) := by
      unfold partialU
      have he1 : (fun q => q.2 * partialV Uoff wOff q ^ 2) =ᶠ[𝓝[Uoff] χ (uB D r t)]
          (fun q => q.2 * partialV U w q ^ 2) := hcongr_f.filter_mono nhdsWithin_le_nhds
      rw [← fderivWithin_congr_set hUeq, he1.fderivWithin_eq (hcongr_f.eq_of_nhds)]
    have hV1 : partialV U (fun q => q.2 * partialV U w q ^ 2) (χ (uB D r t)) =
        partialV Uoff (fun q => q.2 * partialV Uoff wOff q ^ 2) (χ (uB D r t)) := by
      change (fderivWithin ℝ (fun q => q.2 * partialV U w q ^ 2) U (χ (uB D r t))) (0, 1) =
        (fderivWithin ℝ (fun q => q.2 * partialV Uoff wOff q ^ 2) Uoff (χ (uB D r t))) (0, 1)
      have he1 : (fun q => q.2 * partialV Uoff wOff q ^ 2) =ᶠ[𝓝[Uoff] χ (uB D r t)]
          (fun q => q.2 * partialV U w q ^ 2) := hcongr_f.filter_mono nhdsWithin_le_nhds
      rw [← fderivWithin_congr_set hUeq, he1.fderivWithin_eq (hcongr_f.eq_of_nhds)]
    have hn_eq : nullDerivative U gb (fun q => q.2 * partialV U w q ^ 2) (χ (uB D r t)) =
        nullDerivative Uoff gbOff (fun q => q.2 * partialV Uoff wOff q ^ 2) (χ (uB D r t)) := by
      unfold nullDerivative
      dsimp only [gb, gbOff]
      rw [hU1, hV1, hbr0.2.1]
    have hrF_val : (χ (uB D r t)).2 * ((χ (uB D r t)).2⁻¹ * partialV Uoff
        (fun p => sourceB Uoff gbOff p * XOff p) (χ (uB D r t))) = rF (χ (uB D r t)) := by
      dsimp only at hrF_off
      rw [hrF_off]
      dsimp only [rF, XOff, X]
      rw [hbr.2.2.2.1, hbr.2.2.2.2.2.2.1, hbr0.1, hbr.2.2.2.2.1]
    have hcomb := hpt.2.2.2
    rw [hpt.2.2.1.deriv] at hcomb
    rw [hn_eq]
    have halg : nullDerivative Uoff gbOff (fun p => p.2 * partialV Uoff wOff p ^ 2) (χ (uB D r t)) =
        -(2 * ((χ (uB D r t)).2 * ((χ (uB D r t)).2⁻¹ * partialV Uoff
            (fun p => sourceB Uoff gbOff p * XOff p) (χ (uB D r t)))) * nullDerivative Uoff gbOff wOff (χ (uB D r t)) +
          gbOff (χ (uB D r t)) * nullDerivative Uoff gbOff wOff (χ (uB D r t)) * partialV Uoff wOff (χ (uB D r t))) +
        ((χ (uB D r t)).2 * ((χ (uB D r t)).2⁻¹ * partialV Uoff
            (fun p => sourceB Uoff gbOff p * XOff p) (χ (uB D r t))) *
          (2 * nullDerivative Uoff gbOff wOff (χ (uB D r t)) + partialV Uoff wOff (χ (uB D r t))) +
          (gbOff (χ (uB D r t)) - 1) * nullDerivative Uoff gbOff wOff (χ (uB D r t)) * partialV Uoff wOff (χ (uB D r t)) +
          (χ (uB D r t)).2 * partialV Uoff gbOff (χ (uB D r t)) * partialV Uoff wOff (χ (uB D r t)) ^ 2) := by
      linarith only [hcomb]
    rw [halg, hrF_val]
    dsimp only [fluxDiv, errSum, rF, nw, gbOff, wOff, Uoff, S]
    rw [hbr.2.2.2.2.2.2.2.2.2.1, hbr0.2.1, hbr.2.2.1, hbr0.2.2.2.2.1]
    ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs0b.le hf_cont hderiv
    (hD_cont.intervalIntegrable_of_Icc hs0b.le)
  have hvFl_i : IntervalIntegrable (fun s => v s * fluxDiv (χ s)) volume s0 b :=
    (hv_cont.mul (hflux_U.comp hχ_cont hχ_mem)).intervalIntegrable_of_Icc hs0b.le
  have hvEr_i : IntervalIntegrable (fun s => v s * errSum (χ s)) volume s0 b :=
    (hv_cont.mul (herr_U.comp hχ_cont hχ_mem)).intervalIntegrable_of_Icc hs0b.le
  have hadd : (∫ s in s0..b, v s * (-fluxDiv (χ s) + errSum (χ s))) =
      -(∫ s in s0..b, v s * fluxDiv (χ s)) + ∫ s in s0..b, v s * errSum (χ s) := by
    rw [add_comm, ← sub_eq_add_neg, ← intervalIntegral.integral_sub hvEr_i hvFl_i]
    exact intervalIntegral.integral_congr (fun s _ => by ring)
  rw [hadd] at hFTC
  dsimp only [χ, v] at hFTC
  linarith only [hFTC]

/-- Graph node `MG-H2#energy-identity` (WCC2 l.1229-1234),
development form: in the `MG-DOMAIN` / `MG-VOL` / `MG-S7-REG` setting (`C³` data `φd`,
`Δ_p(a) ⊆ D`, `∂_v r > 0` on `Δ_p(a)`, `u₀ ∈ [0, u*)`, `r₀ ∈ (0, r_*]`, `u₀ ≤ u₁ < u*` with
`u₁ ≤ generatorV ... r₀`), the integrated energy identity holds on `𝒟(u₁, r₀)`:
`E-slice(u₁) + ∫ 2 r (nw)²(χ(u₀, r₀)) ds = E-slice(u₀) + ∬ (e₁ + e₂ + e₃ + e₄)`,
and generators arriving at `Γ` contribute `0`. -/
theorem mgH2_integrated_dev {u₀ r₀ u₁ : ℝ} (hu : u₀ ∈ Ico 0 a)
    (hr₀ : r₀ ∈ Ioc 0 (r (u₀, a))) (h01 : u₀ ≤ u₁) (h1a : u₁ < a)
    (h1v : u₁ ≤ generatorV hd hDp hv hu r₀ ⟨hr₀.1.le, hr₀.2⟩) :
    let U := bondiImage D r a
    let w := bondiW D r φ a
    let X := bondiX D r φ a
    let gb := bondiGamBar D r a
    let nw := nullDerivative U gb w
    let R₀ := fun s => generatorRadius hd hDp hv hu s r₀
    let Eslice := fun u => ∫ y in (0 : ℝ)..R₀ (uB D r u), y * partialV U w (uB D r u, y) ^ 2
    let e₁ : ℝ × ℝ → ℝ := fun q => q.2 * partialU U gb q * partialV U X q * (2 * nw q + partialV U w q)
    let e₂ : ℝ × ℝ → ℝ := fun q => 1 / 2 * q.2 * partialV U gb q * partialV U w q ^ 2
    let e₃ : ℝ × ℝ → ℝ := fun q => (gb q - 1) * nw q * partialV U w q
    let e₄ : ℝ × ℝ → ℝ := fun q =>
      X q * (partialU U gb q + q.2 * partialU U (partialV U gb) q) * (2 * nw q + partialV U w q)
    (Eslice u₁ + ∫ s in (uB D r u₀)..(uB D r u₁), 2 * R₀ s * nw (s, R₀ s) ^ 2 =
      Eslice u₀ + ∫ s in (uB D r u₀)..(uB D r u₁), ∫ y in (0 : ℝ)..R₀ s,
        (e₁ (s, y) + e₂ (s, y) + e₃ (s, y) + e₄ (s, y))) ∧
    (∀ r' ∈ Icc 0 (r (u₀, u₁)),
      let b := min (generatorEndTime D r u₀ a r') (uB D r u₁)
      b = generatorEndTime D r u₀ a r' ∧
      generatorRadius hd hDp hv hu b r' * partialV U w (b, generatorRadius hd hDp hv hu b r') ^ 2 *
        volumeForm hd hDp hv hu b r' = 0) := by
  dsimp only
  have ha : 0 < a := hu.1.trans_lt hu.2
  have harr : ∀ r' ∈ Icc 0 (r (u₀, u₁)),
      let b := min (generatorEndTime D r u₀ a r') (uB D r u₁)
      b = generatorEndTime D r u₀ a r' ∧
      generatorRadius hd hDp hv hu b r' * partialV (bondiImage D r a) (bondiW D r φ a)
        (b, generatorRadius hd hDp hv hu b r') ^ 2 * volumeForm hd hDp hv hu b r' = 0 := by
    intro r' hr'
    have htr := arrival_contribution_zero hΛ hd hDp hv hu hr₀ h01 h1a h1v hr'
    refine ⟨htr.1, ?_⟩
    have hv₁ := generatorV_spec hd hDp hv hu ⟨hr₀.1.le, hr₀.2⟩
    have hr_le : r (u₀, u₁) ≤ r₀ := by
      rw [← hv₁.2]
      exact (radius_slice_strictMono hd hDp hv hu).monotoneOn ⟨h01, h1a.le⟩ hv₁.1 h1v
    have hr'' : r' ∈ Icc 0 (r (u₀, a)) := ⟨hr'.1, hr'.2.trans (hr_le.trans hr₀.2)⟩
    have hR0 : generatorRadius hd hDp hv hu (min (generatorEndTime D r u₀ a r') (uB D r u₁)) r' = 0 := by
      rw [htr.1]
      rcases eq_or_lt_of_le hr'.1 with rfl | hr'pos
      · have hz0 : r (u₀, u₀) = 0 :=
          (hd.2.2.2.2.2.2.1 _ (slice_mem hDp hu ⟨le_rfl, hu.2.le⟩)).2.mpr rfl
        have hV0 : sliceInverse r u₀ a 0 = u₀ := by
          have h0 := sliceInverse_spec hd hDp hv hu ⟨le_rfl, hr₀.1.le.trans hr₀.2⟩
          exact (radius_slice_strictMono hd hDp hv hu).injOn h0.1 ⟨le_rfl, hu.2.le⟩ (h0.2.trans hz0.symm)
        have hb0 : generatorEndTime D r u₀ a 0 = uB D r u₀ := by
          unfold generatorEndTime; rw [hV0]
        rw [hb0, generatorRadius_chi hd hΛ hDp hv hu hr'' (generatorTimes_start hd hDp hv hu hr''),
          chi_start hd hΛ hDp hv hu hr'']
      · have hr'I : r' ∈ Ico 0 (r (u₀, a)) :=
          ⟨hr'.1, hr'.2.trans_lt (radius_slice_strictMono hd hDp hv hu
            ⟨h01, h1a.le⟩ ⟨hu.2.le, le_rfl⟩ h1a)⟩
        obtain ⟨v, _, hveq, _, ⟨hs, hchi⟩, -⟩ := mgDomain_interiorGenerator hd hΛ hDp hv hu hr'I
        have hb_eq' : generatorEndTime D r u₀ a r' = uB D r v := by
          unfold generatorEndTime
          rw [← generatorV_eq_sliceInverse hd hDp hv hu hr'', hveq]
        rw [hb_eq', generatorRadius_chi hd hΛ hDp hv hu hr'' hs, congrArg Prod.snd hchi]
    rw [hR0, zero_mul, zero_mul]
  refine ⟨?_, harr⟩
  rcases eq_or_lt_of_le h01 with rfl | h01lt
  · simp only [intervalIntegral.integral_same, add_zero]
  have hm := uB_strictMono hd hDp hΛ ha.le
  set U := bondiImage D r a
  set w := bondiW D r φ a
  set X := bondiX D r φ a
  set gb := bondiGamBar D r a
  set nw := nullDerivative U gb w
  set R₀ := fun s => generatorRadius hd hDp hv hu s r₀
  set s0 := uB D r u₀
  set s1 := uB D r u₁
  have hs01 : s0 ≤ s1 := hm.monotoneOn ⟨hu.1, hu.2.le⟩ ⟨hu.1.trans h01, h1a.le⟩ h01
  let rF : ℝ × ℝ → ℝ := fun q =>
    q.2 * partialU U gb q * partialV U X q +
      X q * (partialU U gb q + q.2 * partialU U (partialV U gb) q)
  let fluxDiv : ℝ × ℝ → ℝ := fun q => 2 * rF q * nw q + gb q * nw q * partialV U w q
  let errSum : ℝ × ℝ → ℝ := fun q =>
    q.2 * partialU U gb q * partialV U X q * (2 * nw q + partialV U w q) +
      1 / 2 * q.2 * partialV U gb q * partialV U w q ^ 2 +
      (gb q - 1) * nw q * partialV U w q +
      X q * (partialU U gb q + q.2 * partialU U (partialV U gb) q) * (2 * nw q + partialV U w q)
  obtain ⟨_, hwr, hnw, hXr, hgu, hgr, hguv, _⟩ := fullBondi_partials_continuousOn hΛ hd ha hDp hv
  have hgc := (fullBondi_gb_C2 hΛ hd ha hDp hv).continuousOn
  have hXc := (fullBondi_w_X_C1 hΛ hd ha hDp hv).2.continuousOn
  have hflux_U : ContinuousOn fluxDiv U :=
    ((continuousOn_const.mul
      (((continuousOn_snd.mul hgu).mul hXr).add (hXc.mul (hgu.add (continuousOn_snd.mul hguv))))).mul
      hnw).add ((hgc.mul hnw).mul hwr)
  have herr_U : ContinuousOn errSum U :=
    ((((((continuousOn_snd.mul hgu).mul hXr).mul ((continuousOn_const.mul hnw).add hwr)).add
      (((continuousOn_const.mul continuousOn_snd).mul hgr).mul (hwr.pow 2))).add
      (((hgc.sub continuousOn_const).mul hnw).mul hwr)).add
      ((hXc.mul (hgu.add (continuousOn_snd.mul hguv))).mul
        ((continuousOn_const.mul hnw).add hwr)))
  obtain ⟨hi_Fl, hdVol_Fl⟩ := generator_dVol_integrable hΛ hd hDp hv hu hr₀ h01 h1a h1v hflux_U
  obtain ⟨hi_Er, hdVol_Er⟩ := generator_dVol_integrable hΛ hd hDp hv hu hr₀ h01 h1a h1v herr_U
  set rcut := r (u₀, u₁)
  have hrcut0 : 0 ≤ rcut :=
    slice_radius_nonneg hd hΛ hDp hv hu ⟨le_rfl, hu.2.le⟩ hu.2 ⟨h01, h1a.le⟩
  have hrcut1 : rcut ≤ r₀ := by
    have hv₁ := generatorV_spec hd hDp hv hu ⟨hr₀.1.le, hr₀.2⟩
    rw [← hv₁.2]
    exact (radius_slice_strictMono hd hDp hv hu).monotoneOn ⟨h01, h1a.le⟩ hv₁.1 h1v
  set bfun : ℝ → ℝ := fun r' => min (generatorEndTime D r u₀ a r') s1
  set fBdry1 : ℝ → ℝ := fun r' =>
    generatorRadius hd hDp hv hu (bfun r') r' *
      partialV U w (bfun r', generatorRadius hd hDp hv hu (bfun r') r') ^ 2 *
      volumeForm hd hDp hv hu (bfun r') r'
  set fBdry0 : ℝ → ℝ := fun r' =>
    generatorRadius hd hDp hv hu s0 r' *
      partialV U w (s0, generatorRadius hd hDp hv hu s0 r') ^ 2 *
      volumeForm hd hDp hv hu s0 r'
  have hfBdry1_zero : ∀ r' ∈ Icc 0 rcut, fBdry1 r' = 0 := fun r' hr' => (harr r' hr').2
  have hfBdry1_cont : ContinuousOn (fun r' =>
      generatorRadius hd hDp hv hu s1 r' *
        partialV U w (s1, generatorRadius hd hDp hv hu s1 r') ^ 2 *
        volumeForm hd hDp hv hu s1 r') (Icc rcut r₀) := by
    have hsub : Icc rcut r₀ ⊆ Icc rcut (r (u₀, a)) := Icc_subset_Icc_right hr₀.2
    have hsec : MapsTo (fun r' => (s1, generatorRadius hd hDp hv hu s1 r')) (Icc rcut r₀) U := by
      intro r' hr'
      have hV := sliceInverse_spec hd hDp hv hu ⟨hrcut0.trans hr'.1, hr'.2.trans hr₀.2⟩
      have hu1V : u₁ ≤ sliceInverse r u₀ a r' := le_sliceInverse hd hΛ hDp hv hu ⟨h01, h1a⟩ (hsub hr')
      dsimp only [s1]
      rw [generatorRadius_eq hd hΛ hDp hv hu ⟨h01, h1a⟩ (hsub hr')]
      exact ⟨(u₁, sliceInverse r u₀ a r'),
        mem_deltaP_iff.mpr ⟨hu.1.trans h01, hu1V, hV.1.2, h1a⟩, rfl⟩
    have hRc := (generatorRadius_continuousOn hd hΛ hDp hv hu ⟨h01, h1a⟩).mono hsub
    exact ((hRc.mul ((hwr.comp (continuousOn_const.prodMk hRc) hsec).pow 2))).mul
      ((volumeForm_continuousOn hd hΛ hDp hv hu ⟨h01, h1a⟩).mono hsub)
  have hfBdry1_eq : ∀ r' ∈ Icc rcut r₀,
      fBdry1 r' = generatorRadius hd hDp hv hu s1 r' *
        partialV U w (s1, generatorRadius hd hDp hv hu s1 r') ^ 2 *
        volumeForm hd hDp hv hu s1 r' := by
    intro r' hr'
    have hle : s1 ≤ generatorEndTime D r u₀ a r' :=
      (endTime_le_iff hd hΛ hDp hv hu ⟨h01, h1a⟩ ⟨hrcut0.trans hr'.1, hr'.2.trans hr₀.2⟩).2 hr'.1
    dsimp only [fBdry1, bfun]
    rw [min_eq_right hle]
  have hi_bdry1_a : IntervalIntegrable fBdry1 volume 0 rcut :=
    (intervalIntegrable_const (c := (0 : ℝ))).congr
      (fun r' hr' => by rw [uIoc_of_le hrcut0] at hr'; exact (hfBdry1_zero r' ⟨hr'.1.le, hr'.2⟩).symm)
  have hi_bdry1_b : IntervalIntegrable fBdry1 volume rcut r₀ :=
    (hfBdry1_cont.intervalIntegrable_of_Icc hrcut1).congr
      (fun r' hr' => by rw [uIoc_of_le hrcut1] at hr'; exact (hfBdry1_eq r' ⟨hr'.1.le, hr'.2⟩).symm)
  have hi_bdry1 : IntervalIntegrable fBdry1 volume 0 r₀ := hi_bdry1_a.trans hi_bdry1_b
  have hint_bdry1 : (∫ r' in (0 : ℝ)..r₀, fBdry1 r') =
      ∫ y in (0 : ℝ)..R₀ s1, y * partialV U w (s1, y) ^ 2 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hi_bdry1_a hi_bdry1_b]
    have hzero_int : (∫ r' in (0 : ℝ)..rcut, fBdry1 r') = 0 := by
      trans (∫ _ in (0 : ℝ)..rcut, (0 : ℝ))
      · exact intervalIntegral.integral_congr (fun r' hr' => by
          rw [uIcc_of_le hrcut0] at hr'; exact hfBdry1_zero r' hr')
      · exact intervalIntegral.integral_zero
    have htail_int : (∫ r' in rcut..r₀, fBdry1 r') =
        ∫ r' in rcut..r₀, generatorRadius hd hDp hv hu s1 r' *
          partialV U w (s1, generatorRadius hd hDp hv hu s1 r') ^ 2 *
          volumeForm hd hDp hv hu s1 r' :=
      intervalIntegral.integral_congr (fun r' hr' => by
        rw [uIcc_of_le hrcut1] at hr'; exact hfBdry1_eq r' hr')
    have hcov : (∫ r' in rcut..r₀, generatorRadius hd hDp hv hu s1 r' *
        partialV U w (s1, generatorRadius hd hDp hv hu s1 r') ^ 2 *
        volumeForm hd hDp hv hu s1 r') =
        ∫ y in (0 : ℝ)..R₀ s1, y * partialV U w (s1, y) ^ 2 := by
      dsimp only [s1, R₀]
      refine slice_change_of_variables hd hΛ hDp hv hu ⟨h01, h1a⟩ hrcut1 hr₀.2
        (g := fun y => y * partialV U w (uB D r u₁, y) ^ 2) ?_
      refine continuousOn_id.mul
        ((hwr.comp (continuousOn_const.prodMk continuousOn_id) (fun y hy => ?_)).pow 2)
      have hv₁ := generatorV_spec hd hDp hv hu ⟨hr₀.1.le, hr₀.2⟩
      have hy' : y ∈ Icc 0 (r (u₁, a)) := by
        refine ⟨hy.1, hy.2.trans ?_⟩
        rw [generatorRadius_eq hd hΛ hDp hv hu ⟨h01, h1a⟩ ⟨hrcut1, hr₀.2⟩,
          ← generatorV_eq_sliceInverse hd hDp hv hu ⟨hr₀.1.le, hr₀.2⟩]
        exact (radius_slice_strictMono hd hDp hv ⟨hu.1.trans h01, h1a⟩).monotoneOn
          ⟨h1v, hv₁.1.2⟩ ⟨h1a.le, le_rfl⟩ hv₁.1.2
      obtain ⟨v, -, hp, he⟩ := section_mem hΛ hd hDp hv hu ⟨h01, h1a⟩ hy'
      exact ⟨(u₁, v), hp, he⟩
    rw [hzero_int, zero_add, htail_int, hcov]
  have hfBdry0_eq : ∀ r' ∈ Icc 0 r₀, fBdry0 r' = r' * partialV U w (s0, r') ^ 2 := by
    intro r' hr'
    have hr'' : r' ∈ Icc 0 (r (u₀, a)) := ⟨hr'.1, hr'.2.trans hr₀.2⟩
    have hz0 : r (u₀, u₀) = 0 :=
      (hd.2.2.2.2.2.2.1 _ (slice_mem hDp hu ⟨le_rfl, hu.2.le⟩)).2.mpr rfl
    have hV := sliceInverse_spec hd hDp hv hu hr''
    dsimp only [fBdry0]
    rw [generatorRadius_chi hd hΛ hDp hv hu hr'' (generatorTimes_start hd hDp hv hu hr''),
      chi_start hd hΛ hDp hv hu hr'',
      volumeForm_eq hd hΛ hDp hv hu ⟨le_rfl, hu.2⟩ (by rw [hz0]; exact hr''),
      div_self (hv _ (mem_deltaP_iff.mpr ⟨hu.1, hV.1.1, hV.1.2, hu.2⟩)).ne', mul_one]
  have hfBdry0_sec : MapsTo (fun r' => (s0, r')) (Icc 0 r₀) U := by
    intro r' hr'
    obtain ⟨v, -, hp, he⟩ := section_mem hΛ hd hDp hv hu ⟨le_rfl, hu.2⟩ ⟨hr'.1, hr'.2.trans hr₀.2⟩
    exact ⟨(u₀, v), hp, he⟩
  have hi_bdry0 : IntervalIntegrable fBdry0 volume 0 r₀ :=
    (continuousOn_id.mul ((hwr.comp (continuousOn_const.prodMk continuousOn_id) hfBdry0_sec).pow 2)).intervalIntegrable_of_Icc
      hr₀.1.le |>.congr (fun r' hr' => by
        rw [uIoc_of_le hr₀.1.le] at hr'; exact (hfBdry0_eq r' ⟨hr'.1.le, hr'.2⟩).symm)
  have hint_bdry0 : (∫ r' in (0 : ℝ)..r₀, fBdry0 r') =
      ∫ y in (0 : ℝ)..R₀ s0, y * partialV U w (s0, y) ^ 2 := by
    have hR0 : R₀ s0 = r₀ := by
      dsimp only [R₀]
      rw [generatorRadius_chi hd hΛ hDp hv hu ⟨hr₀.1.le, hr₀.2⟩
        (generatorTimes_start hd hDp hv hu ⟨hr₀.1.le, hr₀.2⟩),
        chi_start hd hΛ hDp hv hu ⟨hr₀.1.le, hr₀.2⟩]
    rw [hR0]
    exact intervalIntegral.integral_congr (fun r' hr' => by
      rw [uIcc_of_le hr₀.1.le] at hr'; exact hfBdry0_eq r' hr')
  have hgen_eq : (∫ r' in (0 : ℝ)..r₀,
      (fBdry1 r' + ∫ s in s0..bfun r',
        fluxDiv (s, generatorRadius hd hDp hv hu s r') * volumeForm hd hDp hv hu s r')) =
      ∫ r' in (0 : ℝ)..r₀,
        (fBdry0 r' + ∫ s in s0..bfun r',
          errSum (s, generatorRadius hd hDp hv hu s r') * volumeForm hd hDp hv hu s r') := by
    apply intervalIntegral.integral_congr_uIoo
    intro r' hr'
    rw [uIoo_of_le hr₀.1.le] at hr'
    have hg := generator_h2_transport hΛ hd hf hDp hv hu hr₀ h01lt h1a hr'
    dsimp only at hg
    have e1 : (∫ s in s0..bfun r',
        fluxDiv (s, generatorRadius hd hDp hv hu s r') * volumeForm hd hDp hv hu s r') =
        ∫ s in s0..bfun r', volumeForm hd hDp hv hu s r' *
          fluxDiv (s, generatorRadius hd hDp hv hu s r') :=
      intervalIntegral.integral_congr (fun s _ => mul_comm _ _)
    have e2 : (∫ s in s0..bfun r',
        errSum (s, generatorRadius hd hDp hv hu s r') * volumeForm hd hDp hv hu s r') =
        ∫ s in s0..bfun r', volumeForm hd hDp hv hu s r' *
          errSum (s, generatorRadius hd hDp hv hu s r') :=
      intervalIntegral.integral_congr (fun s _ => mul_comm _ _)
    dsimp only [fBdry1, fBdry0]
    rw [e1, e2]
    exact hg
  rw [intervalIntegral.integral_add hi_bdry1 hi_Fl, intervalIntegral.integral_add hi_bdry0 hi_Er,
    hint_bdry1, hint_bdry0, hdVol_Fl, hdVol_Er] at hgen_eq
  have hflux_s : (∫ s in s0..s1, ∫ y in (0 : ℝ)..R₀ s, fluxDiv (s, y)) =
      ∫ s in s0..s1, 2 * R₀ s * nw (s, R₀ s) ^ 2 := by
    apply intervalIntegral.integral_congr_uIoo
    intro s hs
    rw [uIoo_of_le hs01] at hs
    exact radial_flux_integrated hΛ hd hf hDp hv hu hr₀ h01lt h1a h1v hs
  rw [hflux_s] at hgen_eq
  exact hgen_eq

end GeneratorAndAssembly

/-- Graph node `MG-H2#energy-identity` (WCC2 l.1215-1234),
development form (`IsDevelopment`, `C³` data `φd`, `Δ_p(a) ⊆ D`, `∂_v r > 0` on `Δ_p(a)`):
1. Pointwise `(B1w)`, `(N1)`, and `rF` formula on `Uoff = Φ(Δ_p(a) \ Γ)`.
2. Pointwise `(N2)` and combined energy identity
   `∂_r(2 r (nw)²) + n(r (∂_r w)²) = r F (2 nw + ∂_r w) + (γ̄ - 1) nw ∂_r w + r ∂_r γ̄ (∂_r w)²`
   on `interior Uoff`.
3. Vanishing of the centre terms `r (nw)² → 0` and `r (∂_r w)² → 0` on `U = Φ(Δ_p(a))`.
4. Integrated energy identity over `𝒟(u₁, r₀)` for every `u₀ ∈ [0, a)`, `r₀ ∈ (0, r(u₀, a)]`,
   `u₀ ≤ u₁ < a` with `u₁ ≤ generatorV ... r₀`, plus zero contribution from generators arriving at `Γ`. -/
theorem mgH2EnergyIdentity_dev {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hf : ContDiffOn ℝ 3 φd (Icc 0 R)) (ha : 0 < a)
    (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) :
    let S := deltaP a \ centerLine
    let Uoff := BondiS210.bondiImage D r S
    let XOff := BondiS210.bondiX D r φ S
    let wOff := BondiS210.bondiW D r φ S
    let gbOff := BondiS210.bondiGamBar D r S
    let FOff : ℝ × ℝ → ℝ := fun q => q.2⁻¹ * partialV Uoff (fun p => sourceB Uoff gbOff p * XOff p) q
    let U := bondiImage D r a
    let w := bondiW D r φ a
    let X := bondiX D r φ a
    let gb := bondiGamBar D r a
    let nw := nullDerivative U gb w
    (∀ q ∈ Uoff,
      (2 * partialU Uoff (partialV Uoff wOff) q + q.2⁻¹ * partialU Uoff wOff q -
        q.2⁻¹ * partialV Uoff (fun p => p.2 * gbOff p * partialV Uoff wOff p) q = FOff q) ∧
      (2 * nullDerivative Uoff gbOff (partialV Uoff wOff) q + q.2⁻¹ * nullDerivative Uoff gbOff wOff q -
        gbOff q / (2 * q.2) * partialV Uoff wOff q - partialV Uoff gbOff q * partialV Uoff wOff q = FOff q) ∧
      (q.2 * FOff q = q.2 * partialU Uoff gbOff q * partialV Uoff XOff q +
        XOff q * (partialU Uoff gbOff q + q.2 * partialU Uoff (partialV Uoff gbOff) q))) ∧
    (∀ q ∈ interior Uoff,
      HasDerivAt (fun t => nullDerivative Uoff gbOff wOff (q.1, t))
        (partialU Uoff (partialV Uoff wOff) q - partialV Uoff gbOff q / 2 * partialV Uoff wOff q -
          gbOff q / 2 * partialV Uoff (partialV Uoff wOff) q) q.2 ∧
      (2 * deriv (fun t => nullDerivative Uoff gbOff wOff (q.1, t)) q.2 +
        q.2⁻¹ * nullDerivative Uoff gbOff wOff q - gbOff q / (2 * q.2) * partialV Uoff wOff q = FOff q) ∧
      HasDerivAt (fun t => 2 * t * nullDerivative Uoff gbOff wOff (q.1, t) ^ 2)
        (2 * q.2 * FOff q * nullDerivative Uoff gbOff wOff q +
          gbOff q * nullDerivative Uoff gbOff wOff q * partialV Uoff wOff q) q.2 ∧
      (deriv (fun t => 2 * t * nullDerivative Uoff gbOff wOff (q.1, t) ^ 2) q.2 +
        nullDerivative Uoff gbOff (fun p => p.2 * partialV Uoff wOff p ^ 2) q =
        q.2 * FOff q * (2 * nullDerivative Uoff gbOff wOff q + partialV Uoff wOff q) +
          (gbOff q - 1) * nullDerivative Uoff gbOff wOff q * partialV Uoff wOff q +
          q.2 * partialV Uoff gbOff q * partialV Uoff wOff q ^ 2)) ∧
    (∀ q₀ ∈ U, q₀.2 = 0 →
      q₀.2 * nw q₀ ^ 2 = 0 ∧ q₀.2 * partialV U w q₀ ^ 2 = 0 ∧
      Tendsto (fun q => q.2 * nw q ^ 2) (𝓝[U] q₀) (𝓝 0) ∧
      Tendsto (fun q => q.2 * partialV U w q ^ 2) (𝓝[U] q₀) (𝓝 0)) ∧
    (∀ {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a) {r₀ : ℝ} (hr₀ : r₀ ∈ Ioc 0 (r (u₀, a)))
      {u₁ : ℝ}, u₀ ≤ u₁ → u₁ < a →
      u₁ ≤ generatorV hd hDp hv hu r₀ ⟨hr₀.1.le, hr₀.2⟩ →
      let R₀ := fun s => generatorRadius hd hDp hv hu s r₀
      let Eslice := fun u => ∫ y in (0 : ℝ)..R₀ (uB D r u), y * partialV U w (uB D r u, y) ^ 2
      let e₁ : ℝ × ℝ → ℝ := fun q => q.2 * partialU U gb q * partialV U X q * (2 * nw q + partialV U w q)
      let e₂ : ℝ × ℝ → ℝ := fun q => 1 / 2 * q.2 * partialV U gb q * partialV U w q ^ 2
      let e₃ : ℝ × ℝ → ℝ := fun q => (gb q - 1) * nw q * partialV U w q
      let e₄ : ℝ × ℝ → ℝ := fun q =>
        X q * (partialU U gb q + q.2 * partialU U (partialV U gb) q) * (2 * nw q + partialV U w q)
      (Eslice u₁ + ∫ s in (uB D r u₀)..(uB D r u₁), 2 * R₀ s * nw (s, R₀ s) ^ 2 =
        Eslice u₀ + ∫ s in (uB D r u₀)..(uB D r u₁), ∫ y in (0 : ℝ)..R₀ s,
          (e₁ (s, y) + e₂ (s, y) + e₃ (s, y) + e₄ (s, y))) ∧
      (∀ r' ∈ Icc 0 (r (u₀, u₁)),
        let b := min (generatorEndTime D r u₀ a r') (uB D r u₁)
        b = generatorEndTime D r u₀ a r' ∧
        generatorRadius hd hDp hv hu b r' * partialV U w (b, generatorRadius hd hDp hv hu b r') ^ 2 *
          volumeForm hd hDp hv hu b r' = 0)) := by
  dsimp only
  have hpt := mgH2_pointwise_identities_dev hΛ hd hf ha hDp hv
  refine ⟨hpt.1, hpt.2, fun q₀ hq₀ hr₀ => centre_terms_tendsto_zero hΛ hd ha hDp hv hq₀ hr₀,
    fun {u₀} hu {r₀} hr₀ {u₁} h01 h1a h1v => mgH2_integrated_dev hΛ hd hf hDp hv hu hr₀ h01 h1a h1v⟩

/-- Graph node `MG-H2#energy-identity` (WCC2 l.1215-1234),
maximal-development form (`MG-CENTRE-REDUCTION` / `MG-DOMAIN` / `MG-VOL` / `MG-S7-REG` setting):
for `D` maximal, `Λ < 0`, `C³` data `φd`, `ρ₀ ∈ (0, R]`, `𝔪(φ_d, ρ₀) < 1`, `u* = a`:
1. Pointwise `(B1w)`, `(N1)`, and `rF` formula on `Uoff = Φ(Δ_p(a) \ Γ)`.
2. Pointwise `(N2)` and combined energy identity on `interior Uoff`.
3. Vanishing of the centre terms `r (nw)² → 0` and `r (∂_r w)² → 0` on `U = Φ(Δ_p(a))`.
4. Integrated energy identity over `𝒟(u₁, r₀)` for every `u₀ ∈ [0, u*)`, `r₀ ∈ (0, r_*]`,
   `u₀ ≤ u₁ < u*` with `u₁ ≤ generatorV ... r₀`, plus zero contribution from generators arriving at `Γ`. -/
theorem mgH2EnergyIdentity {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hmax : IsMaximalDevelopment k Λ R φd D Ω r φ) (hΛ : Λ < 0)
    (hf : ContDiffOn ℝ 3 φd (Icc 0 R))
    {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    {a vp : ℝ}
    (haFirst : IsLeast {u | ∃ v, (u, v) ∈ (domainOfDependence R \ D) ∩
      {q : ℝ × ℝ | q.2 ≤ 2 * ρ₀}} a)
    (hvFirst : IsLeast {v | (a, v) ∈ (domainOfDependence R \ D) ∩
      {q : ℝ × ℝ | q.2 ≤ 2 * ρ₀}} vp) :
    let hd := hmax.1
    let hcentre := Fs224.mgCentreReduction hmax hΛ hρ₀ hm haFirst hvFirst
    let hDp : deltaP a ⊆ D := fun _ hq => (hcentre.2.2.2.1 hq).1
    let hv : ∀ q ∈ deltaP a, 0 < partialV D r q := fun q hq =>
      ((Mg155.mgReg_regularRegion hΛ hd hρ₀ hm).2.2 q
        (hcentre.2.2.2.1 hq).1 (hcentre.2.2.2.1 hq).2).1
    let S := deltaP a \ centerLine
    let Uoff := BondiS210.bondiImage D r S
    let XOff := BondiS210.bondiX D r φ S
    let wOff := BondiS210.bondiW D r φ S
    let gbOff := BondiS210.bondiGamBar D r S
    let FOff : ℝ × ℝ → ℝ := fun q => q.2⁻¹ * partialV Uoff (fun p => sourceB Uoff gbOff p * XOff p) q
    let U := bondiImage D r a
    let w := bondiW D r φ a
    let X := bondiX D r φ a
    let gb := bondiGamBar D r a
    let nw := nullDerivative U gb w
    (∀ q ∈ Uoff,
      (2 * partialU Uoff (partialV Uoff wOff) q + q.2⁻¹ * partialU Uoff wOff q -
        q.2⁻¹ * partialV Uoff (fun p => p.2 * gbOff p * partialV Uoff wOff p) q = FOff q) ∧
      (2 * nullDerivative Uoff gbOff (partialV Uoff wOff) q + q.2⁻¹ * nullDerivative Uoff gbOff wOff q -
        gbOff q / (2 * q.2) * partialV Uoff wOff q - partialV Uoff gbOff q * partialV Uoff wOff q = FOff q) ∧
      (q.2 * FOff q = q.2 * partialU Uoff gbOff q * partialV Uoff XOff q +
        XOff q * (partialU Uoff gbOff q + q.2 * partialU Uoff (partialV Uoff gbOff) q))) ∧
    (∀ q ∈ interior Uoff,
      HasDerivAt (fun t => nullDerivative Uoff gbOff wOff (q.1, t))
        (partialU Uoff (partialV Uoff wOff) q - partialV Uoff gbOff q / 2 * partialV Uoff wOff q -
          gbOff q / 2 * partialV Uoff (partialV Uoff wOff) q) q.2 ∧
      (2 * deriv (fun t => nullDerivative Uoff gbOff wOff (q.1, t)) q.2 +
        q.2⁻¹ * nullDerivative Uoff gbOff wOff q - gbOff q / (2 * q.2) * partialV Uoff wOff q = FOff q) ∧
      HasDerivAt (fun t => 2 * t * nullDerivative Uoff gbOff wOff (q.1, t) ^ 2)
        (2 * q.2 * FOff q * nullDerivative Uoff gbOff wOff q +
          gbOff q * nullDerivative Uoff gbOff wOff q * partialV Uoff wOff q) q.2 ∧
      (deriv (fun t => 2 * t * nullDerivative Uoff gbOff wOff (q.1, t) ^ 2) q.2 +
        nullDerivative Uoff gbOff (fun p => p.2 * partialV Uoff wOff p ^ 2) q =
        q.2 * FOff q * (2 * nullDerivative Uoff gbOff wOff q + partialV Uoff wOff q) +
          (gbOff q - 1) * nullDerivative Uoff gbOff wOff q * partialV Uoff wOff q +
          q.2 * partialV Uoff gbOff q * partialV Uoff wOff q ^ 2)) ∧
    (∀ q₀ ∈ U, q₀.2 = 0 →
      q₀.2 * nw q₀ ^ 2 = 0 ∧ q₀.2 * partialV U w q₀ ^ 2 = 0 ∧
      Tendsto (fun q => q.2 * nw q ^ 2) (𝓝[U] q₀) (𝓝 0) ∧
      Tendsto (fun q => q.2 * partialV U w q ^ 2) (𝓝[U] q₀) (𝓝 0)) ∧
    (∀ {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a) {r₀ : ℝ} (hr₀ : r₀ ∈ Ioc 0 (r (u₀, a)))
      {u₁ : ℝ}, u₀ ≤ u₁ → u₁ < a →
      u₁ ≤ generatorV hd hDp hv hu r₀ ⟨hr₀.1.le, hr₀.2⟩ →
      let R₀ := fun s => generatorRadius hd hDp hv hu s r₀
      let Eslice := fun u => ∫ y in (0 : ℝ)..R₀ (uB D r u), y * partialV U w (uB D r u, y) ^ 2
      let e₁ : ℝ × ℝ → ℝ := fun q => q.2 * partialU U gb q * partialV U X q * (2 * nw q + partialV U w q)
      let e₂ : ℝ × ℝ → ℝ := fun q => 1 / 2 * q.2 * partialV U gb q * partialV U w q ^ 2
      let e₃ : ℝ × ℝ → ℝ := fun q => (gb q - 1) * nw q * partialV U w q
      let e₄ : ℝ × ℝ → ℝ := fun q =>
        X q * (partialU U gb q + q.2 * partialU U (partialV U gb) q) * (2 * nw q + partialV U w q)
      (Eslice u₁ + ∫ s in (uB D r u₀)..(uB D r u₁), 2 * R₀ s * nw (s, R₀ s) ^ 2 =
        Eslice u₀ + ∫ s in (uB D r u₀)..(uB D r u₁), ∫ y in (0 : ℝ)..R₀ s,
          (e₁ (s, y) + e₂ (s, y) + e₃ (s, y) + e₄ (s, y))) ∧
      (∀ r' ∈ Icc 0 (r (u₀, u₁)),
        let b := min (generatorEndTime D r u₀ a r') (uB D r u₁)
        b = generatorEndTime D r u₀ a r' ∧
        generatorRadius hd hDp hv hu b r' * partialV U w (b, generatorRadius hd hDp hv hu b r') ^ 2 *
          volumeForm hd hDp hv hu b r' = 0)) := by
  intro hd hcentre hDp hv
  have ha0 : 0 ≤ a := by
    obtain ⟨v, hv1⟩ := haFirst.1
    exact hv1.1.1.1
  have ha : 0 < a := lt_of_le_of_ne ha0 fun h0 => by
    apply hcentre.2.2.1
    rw [← h0]
    exact hmax.1.2.2.2.2.1 ⟨rfl, le_rfl, by linarith [hmax.1.1]⟩
  exact mgH2EnergyIdentity_dev hΛ hd hf ha hDp hv

end CriticalCollapse.Mgh2292

module

public import CriticalCollapse.Proofs.BnChainE.CommonBackground
public import CriticalCollapse.Proofs.BnChainE.CompactFamilyGeometry
public import CriticalCollapse.Proofs.BnChainE.TopDataRegularity
public import CriticalCollapse.Proofs.BnChainE.PrescribedFamilyStability

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainE

open Set Filter Topology DoubleNull B0 B0x287 Elem BnChainA Bnc181 BnChainD GtCt14

/-- Graph nodes BND-DATA and BND-THMp, data and geometry on a fixed
background. For every source
background with positive outgoing slope, the cutoff in the actual
integral-coordinate interval gives a continuous endpoint. The full
polygon is in the common chart and the translated top data converge
there on the stated interval. -/
theorem bndStability_fixed_background_chart
    {n : ℕ} (hn : 4 ≤ n) {Λ uIn V0 εa εb vStar Vsharp : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (huIn : uIn < 0) (hV0 : 0 < V0)
    (hs : IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω r φ)
    (hslope : ∀ p ∈ b0P n uIn V0, 0 < partialV (b0P n uIn V0) r p)
    (ha : 0 < εa) (hab : εa < εb)
    (hsmall : ∀ ε ∈ Icc εa εb, uIn < uEps ε)
    (hvStar : vStar ∈ Ioo (uEps εa) 0)
    (hVsharp : 0 ≤ Vsharp)
    (hVfit : ∀ ε ∈ Icc εa εb, Vsharp ≤ bnTildeV n uIn V0 Ω r ε V0) :
    let H := bnc01CommonCoordinate n vStar
    let J := Icc (b0VGamma n uIn) V0
    let G := Function.invFunOn H J
    let D := (fun p : ℝ × ℝ => (p.1,H p.2)) '' b0P n uIn V0
    let Ωξ := fun p : ℝ × ℝ => Ω (p.1,G p.2)/derivWithin H J (G p.2)
    let rξ := fun p : ℝ × ℝ => r (p.1,G p.2)
    let φξ := fun p : ℝ × ℝ => φ (p.1,G p.2)
    let X := fun ε => H (Function.invFunOn (bnTildeV n uIn V0 Ω r ε) (Icc 0 V0) Vsharp)
    IsDoubleNullSolution 3 Λ D Ωξ rξ φξ ∧
    (∀ p ∈ D, 0 < partialV D rξ p) ∧
    ContinuousOn X (Icc εa εb) ∧
    (∀ ξ ∈ Icc uIn vStar, G ξ=b0VGamma n ξ) ∧
    (∀ ε ∈ Icc εa εb, uIn < uEps ε ∧ uEps ε < X ε ∧
      bnc04Domain uIn (uEps ε) (X ε) ⊆ D) ∧
    (∀ M > 0, ∃ d > 0, ∃ η > 0, d < M ∧ η < M ∧
      ∀ ε ∈ Icc εa εb,
        uIn ≤ uEps ε-max d η ∧ uEps ε+η ≤ X ε ∧ uEps ε+η ≤ vStar) ∧
    ∀ (εn : ℕ → ℝ) (ε₀ δ θ : ℝ), ε₀ ∈ Icc εa εb →
      (∀ k, εn k ∈ Icc εa εb) → Tendsto εn atTop (𝓝 ε₀) →
      0 < δ → 0 < θ → uEps ε₀+δ/2 < X ε₀-θ →
      ∀ j ≤ 2, TendstoUniformlyOn
        (fun k => iteratedDerivWithin j
          (fun ξ => bndTopData D Ωξ rξ φξ (εn k) (ξ+(uEps (εn k)-uEps ε₀)))
          (Icc (uEps ε₀+δ/2) (X ε₀-θ)))
        (iteratedDerivWithin j (bndTopData D Ωξ rξ φξ ε₀)
          (Icc (uEps ε₀+δ/2) (X ε₀-θ)))
        atTop (Icc (uEps ε₀+δ/2) (X ε₀-θ)) := by
  intro H J G D Ωξ rξ φξ X
  have hεpos (ε : ℝ) (hε : ε ∈ Icc εa εb) : 0 < ε := ha.trans_le hε.1
  have hExt : regionExt uIn V0 ⊆ b0P n uIn V0 := fun p hp =>
    ⟨hp.1,hp.2.1,(b0Vchart_neg (n := n) hp.2.1).le.trans hp.2.2.1,hp.2.2.2⟩
  have hΩ := hs.2.2.1.mono hExt
  have hr := hs.2.2.2.1.mono hExt
  have hΩpos : ∀ p ∈ regionExt uIn V0, 0 < Ω p :=
    fun p hp => hs.2.2.2.2.2.1 p (hExt hp)
  have hrpos : ∀ p ∈ regionExt uIn V0, 0 < partialV (regionExt uIn V0) r p := by
    intro p hp
    rw [Model2.partialV_subset hExt (CovRootA.uniqueDiffOn_regionExt hV0) hp
      (hs.2.2.2.1.differentiableOn (by norm_num) p (hExt hp))]
    exact hslope p (hExt hp)
  have hue (ε : ℝ) (hε : ε ∈ Icc εa εb) : uEps ε ∈ Ico uIn 0 :=
    ⟨(hsmall ε hε).le,uEps_neg (hεpos ε hε)⟩
  have hm : MapsTo (fun p : ℝ × ℝ => (uEps p.1,p.2))
      (Icc εa εb ×ˢ Icc 0 V0) (regionExt uIn V0) :=
    fun p hp => ⟨(hue _ hp.1).1,(hue _ hp.1).2,hp.2⟩
  have hline : ContinuousOn (fun p : ℝ × ℝ => (uEps p.1,p.2))
      (Icc εa εb ×ˢ Icc 0 V0) :=
    (bn01_continuousOn.comp continuousOn_fst (fun p hp => hεpos p.1 hp.1)).prodMk continuousOn_snd
  have hγ := (hΩ.continuousOn.comp hline hm).div
    ((Calc.contDiffOn_partialV (CovRootA.uniqueDiffOn_regionExt hV0) hr).continuousOn.comp hline hm)
    (fun p hp => (hrpos _ (hm hp)).ne')
  have hγpos (p : ℝ × ℝ) (hp : p ∈ Icc εa εb ×ˢ Icc 0 V0) :
      0 < Ω (uEps p.1,p.2)/partialV (regionExt uIn V0) r (uEps p.1,p.2) :=
    div_pos (hΩpos _ (hm hp)) (hrpos _ (hm hp))
  have hF := bnc02_tildeV_joint_continuous (n := n) hab.le ha hV0.le hγ hγpos
  have hDiffeo (ε : ℝ) (hε : ε ∈ Icc εa εb) :=
    (bnc02_tildeV_C4_diffeomorphism (n := n) hV0 (hεpos ε hε) (hue ε hε) hΩ hr
      (fun V hV => hΩpos _ (@hm (ε,V) ⟨hε,hV⟩))
      (fun V hV => hrpos _ (@hm (ε,V) ⟨hε,hV⟩))).2
  have hRange (ε : ℝ) (hε : ε ∈ Icc εa εb) :
      Vsharp ∈ Icc 0 (bnTildeV n uIn V0 Ω r ε V0) :=
    ⟨hVsharp,hVfit ε hε⟩
  have hInv : ContinuousOn (fun ε => Function.invFunOn
      (bnTildeV n uIn V0 Ω r ε) (Icc 0 V0) Vsharp) (Icc εa εb) :=
    bnc02_inverse_parameter_continuous isCompact_Icc isCompact_Icc hF
      (fun ε hε => (hDiffeo ε hε).strictMonoOn.injOn) continuousOn_const
      (fun ε hε => (hDiffeo ε hε).rightInvOn.surjOn (hDiffeo ε hε).mapsTo_inv (hRange ε hε))
  have hcut (ε : ℝ) (hε : ε ∈ Icc εa εb) :
      Function.invFunOn (bnTildeV n uIn V0 Ω r ε) (Icc 0 V0) Vsharp ∈ Icc 0 V0 :=
    (hDiffeo ε hε).mapsTo_inv (hRange ε hε)
  have hn1 : 1 ≤ n := by omega
  have hueStar (ε : ℝ) (hε : ε ∈ Icc εa εb) : uEps ε ≤ vStar := by
    exact (bn01_strictAntiOn.antitoneOn ha (hεpos ε hε) hε.1).trans hvStar.1.le
  have huStar : uIn < vStar := (hsmall εa ⟨le_rfl,hab.le⟩).trans hvStar.1
  have hAB : b0VGamma n uIn < V0 := (b0Vchart_neg (n := n) huIn).trans hV0
  have hH := (bnc01_common_compact_charts hn1 hvStar.2 hAB).1
  change IsIncrDiffeoOn 4 H G J (Icc (H (b0VGamma n uIn)) (H V0)) at hH
  have hglobal := bnc01_common_smooth hn1 hvStar.2
  have hcentre (ε : ℝ) (hε : ε ∈ Icc εa εb) : H (b0VGamma n (uEps ε))=uEps ε :=
    bnc01_common_centre hn1 hvStar.2 (hueStar ε hε)
  have hleft : H (b0VGamma n uIn)=uIn := bnc01_common_centre hn1 hvStar.2 huStar.le
  have hX : ContinuousOn X (Icc εa εb) :=
    hglobal.1.continuous.continuousOn.comp hInv (fun _ _ => mem_univ _)
  obtain ⟨hsξ,hslopeξ⟩ := bndData_common_background hn huIn hV0 hvStar.2 hs hslope
  have hwidth (ε : ℝ) (hε : ε ∈ Icc εa εb) : uEps ε < X ε := by
    rw [← hcentre ε hε]
    exact hglobal.2.1 ((b0Vchart_neg (n := n) (uEps_neg (hεpos ε hε))).trans_le (hcut ε hε).1)
  have hpoly (ε : ℝ) (hε : ε ∈ Icc εa εb) :
      bnc04Domain uIn (uEps ε) (X ε) ⊆ D := by
    intro p hp
    change uIn ≤ p.1 ∧ p.1 ≤ uEps ε ∧ p.1 ≤ p.2 ∧ p.2 ≤ X ε at hp
    have hp0 : p.1 < 0 := hp.2.1.trans_lt (uEps_neg (hεpos ε hε))
    have hpStar : p.1 ≤ vStar := hp.2.1.trans (hueStar ε hε)
    have hξJ : p.2 ∈ Icc (H (b0VGamma n uIn)) (H V0) := by
      refine ⟨?_,hp.2.2.2.trans (hglobal.2.1.monotone (hcut ε hε).2)⟩
      rw [hleft]
      exact hp.1.trans hp.2.2.1
    have hG := hH.rightInvOn hξJ
    have hGJ := hH.mapsTo_inv hξJ
    have hlow : b0VGamma n p.1 ≤ G p.2 := by
      apply hglobal.2.1.le_iff_le.mp
      change H (b0VGamma n p.1) ≤ H (G p.2)
      have hcentreP : H (b0VGamma n p.1)=p.1 := bnc01_common_centre hn1 hvStar.2 hpStar
      rw [hcentreP,hG]
      exact hp.2.2.1
    exact ⟨(p.1,G p.2),⟨hp.1,hp0,hlow,hGJ.2⟩,Prod.ext rfl hG⟩
  have hinv : ∀ ξ ∈ Icc uIn vStar, G ξ=b0VGamma n ξ := by
    intro ξ hξ
    have hξ0 : ξ < 0 := hξ.2.trans_lt hvStar.2
    have hγJ : b0VGamma n ξ ∈ J :=
      ⟨(b0Vchart_le_iff hn1 huIn hξ0).mpr hξ.1,
        (b0Vchart_neg (n := n) hξ0).le.trans hV0.le⟩
    have hident : H (b0VGamma n ξ)=ξ := bnc01_common_centre hn1 hvStar.2 hξ.2
    exact (congrArg G hident).symm.trans (hH.leftInvOn hγJ)
  refine ⟨hsξ,hslopeξ,hX,hinv,fun ε hε => ⟨hsmall ε hε,hwidth ε hε,hpoly ε hε⟩,?_,?_⟩
  · intro M hM
    obtain ⟨d,hd,η,hη,hdM,hηM,hgeometry⟩ := bndThmp_compact_widths
      ha hab.le (lt_min hM (sub_pos.mpr hvStar.1))
      hX (fun ε hε => ⟨hsmall ε hε,hwidth ε hε⟩)
    refine ⟨d,hd,η,hη,hdM.trans_le (min_le_left _ _),hηM.trans_le (min_le_left _ _),?_⟩
    intro ε hε
    have hηStar : η < vStar-uEps εa := hηM.trans_le (min_le_right _ _)
    have hu : uEps ε ≤ uEps εa :=
      bn01_strictAntiOn.antitoneOn ha (hεpos ε hε) hε.1
    exact ⟨(hgeometry ε hε).1,(hgeometry ε hε).2,by linarith⟩
  · intro εn ε₀ δ θ hε₀ hεn hlim hδ hθ hI
    exact bndData_from_background ha hab hε₀ hεn hlim hδ hθ hI hX
      hsξ.2.1 (hsξ.2.2.1.of_le (by norm_num))
      (hsξ.2.2.2.1.of_le (by norm_num)) (hsξ.2.2.2.2.1.of_le (by norm_num))
      (fun p hp => ⟨hsξ.2.2.2.2.2.1 p hp,hslopeξ p hp⟩) hwidth
      (fun ε hε ξ hξ => hpoly ε hε ⟨(hsmall ε hε).le,le_rfl,hξ.1,hξ.2⟩)

/-- Graph nodes BND-EXT, BND-NC, BND-BULK and BND-THMp, common-chart geometry
.
The complete landed BNC-02 construction gives the continuous actual
endpoint and the transformed background on the prescribed common chart.
The entire backward polygon lies in the background chart. One may fix
positive compact-parameter widths below any prescribed positive bound.
The inverse chart is the original centre chart below the fixed splice.
Translated top data converge through order two for the same background
and endpoint. The widths precede all approximating sequences. -/
theorem bndStability_landed_chart (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U Vstar : ℝ, 0 < U ∧ 0 < Vstar ∧
    ∀ uIn V0 : ℝ, |uIn| ≤ U → uIn < 0 → 0 < V0 → V0 ≤ Vstar →
    ∃ Ω r φ : ℝ × ℝ → ℝ,
    IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω r φ ∧
    ∃ εStar > 0, ∃ κ₁ > 0,
    ∀ εFam ∈ Ioc 0 (min 1 (min εStar (eps1 uIn))),
    ∀ εa εb : ℝ, 0 < εa → εa < εb → εb < εFam →
    ∀ vStar ∈ Ioo (uEps εa) 0,
    ∀ Vsharp ∈ Icc 0 (κ₁*V0/2),
    let H := bnc01CommonCoordinate n vStar
    let J := Icc (b0VGamma n uIn) V0
    let G := Function.invFunOn H J
    let D := (fun p : ℝ × ℝ => (p.1,H p.2)) '' b0P n uIn V0
    let Ωξ := fun p : ℝ × ℝ => Ω (p.1,G p.2)/derivWithin H J (G p.2)
    let rξ := fun p : ℝ × ℝ => r (p.1,G p.2)
    let φξ := fun p : ℝ × ℝ => φ (p.1,G p.2)
    let X := fun ε => H (Function.invFunOn (bnTildeV n uIn V0 Ω r ε) (Icc 0 V0) Vsharp)
    IsDoubleNullSolution 3 Λ D Ωξ rξ φξ ∧
    (∀ p ∈ D, 0 < partialV D rξ p) ∧
    ContinuousOn X (Icc εa εb) ∧
    (∀ ξ ∈ Icc uIn vStar, G ξ=b0VGamma n ξ) ∧
    (∀ ε ∈ Icc εa εb, uIn < uEps ε ∧ uEps ε < X ε ∧
      bnc04Domain uIn (uEps ε) (X ε) ⊆ D) ∧
    (∀ M > 0, ∃ d > 0, ∃ η > 0, d < M ∧ η < M ∧
      ∀ ε ∈ Icc εa εb,
        uIn ≤ uEps ε-max d η ∧ uEps ε+η ≤ X ε ∧ uEps ε+η ≤ vStar) ∧
    ∀ (εn : ℕ → ℝ) (ε₀ δ θ : ℝ), ε₀ ∈ Icc εa εb →
      (∀ k, εn k ∈ Icc εa εb) → Tendsto εn atTop (𝓝 ε₀) →
      0 < δ → 0 < θ → uEps ε₀+δ/2 < X ε₀-θ →
      ∀ j ≤ 2, TendstoUniformlyOn
        (fun k => iteratedDerivWithin j
          (fun ξ => bndTopData D Ωξ rξ φξ (εn k) (ξ+(uEps (εn k)-uEps ε₀)))
          (Icc (uEps ε₀+δ/2) (X ε₀-θ)))
        (iteratedDerivWithin j (bndTopData D Ωξ rξ φξ ε₀)
          (Icc (uEps ε₀+δ/2) (X ε₀-θ)))
        atTop (Icc (uEps ε₀+δ/2) (X ε₀-θ)) := by
  obtain ⟨U,Vstar,κ,C,C_I,hU,hVstar,_hκ,_hC,_hCI,provide⟩ :=
    BnChainA.bnc02_from_landed_background n hn Λ hΛ
  refine ⟨min U (1/2),Vstar,lt_min hU (by norm_num),hVstar,?_⟩
  intro uIn V0 hu huIn hV0 hVstar
  obtain ⟨Ω,r,φ,hBG,εStar,hStar,κ₁,hκ₁,κ₂,_hκ₂,objects⟩ :=
    provide uIn V0 (hu.trans (min_le_left _ _)) huIn hV0 hVstar
  have hs := hBG.1.1
  have hslope := bndData_background_slope hn huIn hV0 hs
    (fun p hp => (hBG.2.1 p hp).2.1)
    (fun p hp => ((hBG.2.2.1 p hp).2).trans_le (hBG.2.2.1 p hp).1)
  refine ⟨Ω,r,φ,hs,εStar,hStar,κ₁,hκ₁,?_⟩
  intro εFam hFam εa εb ha hab hb vStar hvStar Vsharp hsharp H J G D Ωξ rξ φξ X
  have hn1 : 1 ≤ n := by omega
  have huIn1 : -1 < uIn := by
    have hh : |uIn| ≤ (1/2:ℝ) := hu.trans (min_le_right _ _)
    linarith [neg_abs_le uIn]
  have hεpos (ε : ℝ) (hε : ε ∈ Icc εa εb) : 0 < ε := ha.trans_le hε.1
  have hsmall (ε : ℝ) (hε : ε ∈ Icc εa εb) : uIn < uEps ε :=
    ((bn01_between_iff huIn huIn1 (hεpos ε hε)).mpr
      ((hε.2.trans_lt hb).trans_le
        (hFam.2.trans ((min_le_right _ _).trans (min_le_right _ _))))).1
  obtain ⟨_,_,_,hcharts,_,_⟩ := objects εFam hFam εa εb ha hab.le hb
  have hFreg (ε : ℝ) (hε : ε ∈ Icc εa εb) :
      ContDiffOn ℝ 4 (bnTildeV n uIn V0 Ω r ε) (Icc 0 V0) := by
    obtain ⟨_M,_hM,hh⟩ := hcharts.2.2.1
    exact (hh ε hε).2.1
  apply bndStability_fixed_background_chart hn huIn hV0 hs hslope ha hab hsmall hvStar hsharp.1
  intro ε hε
  have hlower := YClass.mul_sub_le_sub_of_le_deriv
    ((hFreg ε hε).differentiableOn (by norm_num))
    (fun V hV => (hcharts.2.1 ε hε V hV).2.1)
    (a := 0) le_rfl hV0.le le_rfl
  have hzero : bnTildeV n uIn V0 Ω r ε 0=0 := by simp [bnTildeV]
  simp only [hzero,sub_zero] at hlower
  exact hsharp.2.trans (by linarith only [hlower,mul_pos hκ₁ hV0])

/-- Graph node BND-THMp, continuity at a fixed source parameter in the
actual common chart ( C-5). The background regularity, positive slope,
continuity of the cutoff, and containment of the prescribed top edge
are derived on the one actual chart. BN-05 and BNC09-06 retain the
full source-family and two-window conclusions respectively. -/
theorem bndThmp_fixed_common_chart_of_inputs
    {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn V0 εa εb vStar Vsharp εStar κ₁ ε₀ R d δL η : ℝ}
    {Ωbg rbg φbg : ℝ × ℝ → ℝ}
    {Dv initialXi initialV : ℝ → Set (ℝ × ℝ)}
    {Ω r φ Ωv rv φv : ℝ → ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (huIn : uIn < 0) (hV0 : 0 < V0)
    (hs : IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ωbg rbg φbg)
    (hslope : ∀ p ∈ b0P n uIn V0, 0 < partialV (b0P n uIn V0) rbg p)
    (hvStar : vStar ∈ Ioo (uEps εa) 0)
    (hVsharp : 0 ≤ Vsharp)
    (hVfit : ∀ ε ∈ Icc εa εb, Vsharp ≤ bnTildeV n uIn V0 Ωbg rbg ε V0) :
    let H := bnc01CommonCoordinate n vStar
    let J := Icc (b0VGamma n uIn) V0
    let G := Function.invFunOn H J
    let D := (fun p : ℝ × ℝ => (p.1,H p.2)) '' b0P n uIn V0
    let Ωξ := fun p : ℝ × ℝ => Ωbg (p.1,G p.2)/derivWithin H J (G p.2)
    let rξ := fun p : ℝ × ℝ => rbg (p.1,G p.2)
    let φξ := fun p : ℝ × ℝ => φbg (p.1,G p.2)
    let X := fun ε => H (Function.invFunOn (bnTildeV n uIn V0 Ωbg rbg ε) (Icc 0 V0) Vsharp)
    let cone := fun ε : ℝ => {p : ℝ × ℝ | p.1=uEps ε ∧ p.2 ∈ Icc (uEps ε) (X ε)}
    ∀ (_hBn05 : ∃ c₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) εStar,
      IsDoubleNullSolution 3 Λ (bnc04Domain uIn (Elem.uEps ε) (X ε)) (Ω ε) (r ε) (φ ε) ∧
      IsDoubleNullSolution 3 Λ (Dv ε) (Ωv ε) (rv ε) (φv ε) ∧
      (∀ p ∈ cone ε, Ω ε p=(2 : ℝ)^(ε*(2-ε))*
          (Ωξ p/partialV D rξ p)^((1-ε)^2)*partialV D rξ p ∧
        r ε p=rξ p ∧ φ ε p=(1-ε)*φξ p) ∧
      (∀ p ∈ bnc04Domain uIn (Elem.uEps ε) (X ε) ∩ centerLine,
        r ε p=0 ∧ Ω ε p=1 ∧
        partialV (bnc04Domain uIn (Elem.uEps ε) (X ε)) (r ε) p=1/2 ∧
        hawkingMass Λ (bnc04Domain uIn (Elem.uEps ε) (X ε)) (Ω ε) (r ε) p=0 ∧
        φ ε p=(1-ε)*(-(b0c n)*Real.log (-p.1))) ∧
      (∀ p ∈ bnc04Domain uIn (Elem.uEps ε) (X ε),
        0 < partialV (bnc04Domain uIn (Elem.uEps ε) (X ε)) (r ε) p) ∧
      (∀ p ∈ bnc04Domain uIn (Elem.uEps ε) (X ε), p ∉ centerLine → 0 < r ε p) ∧
      (∀ p ∈ initialXi ε, c₀ ≤ partialV (bnc04Domain uIn (Elem.uEps ε) (X ε)) (r ε) p) ∧
      (∀ p ∈ initialV ε, c₀*κ₁ ≤ partialV (Dv ε) (rv ε) p))
    (_hJ : Icc εa εb ⊆ Ioo 0 εStar)
    (_hε₀ : εa < ε₀ ∧ ε₀ < εb)
    (_hR : 0 < R) (_hd : 0 < d) (_hδL : 0 < δL) (_hη : 0 < η)
    (_hgeometry : ∀ ε ∈ Icc εa εb,
      uIn ≤ Elem.uEps ε-max d η ∧ Elem.uEps ε+η ≤ X ε)
    (_hmargin : R < r ε₀ (uIn,X ε₀))
    (_hBnc0906 : ∀ εn : ℕ → ℝ, (∀ n, εn n ∈ Icc εa εb) →
      Tendsto εn atTop (𝓝 ε₀) →
      (UniformJetLimit 2 (bndNcWindow d (min δL η) η)
        (fun n => Ω (εn n) ∘ bnc0906Translate (Elem.uEps (εn n)))
        (Ω ε₀ ∘ bnc0906Translate (Elem.uEps ε₀)) ∧
       UniformJetLimit 3 (bndNcWindow d (min δL η) η)
        (fun n => r (εn n) ∘ bnc0906Translate (Elem.uEps (εn n)))
        (r ε₀ ∘ bnc0906Translate (Elem.uEps ε₀)) ∧
       UniformJetLimit 2 (bndNcWindow d (min δL η) η)
        (fun n => φ (εn n) ∘ bnc0906Translate (Elem.uEps (εn n)))
        (φ ε₀ ∘ bnc0906Translate (Elem.uEps ε₀))) ∧
      (let L := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ Elem.uEps ε₀ ∧
        p.2-p.1 ≤ δL ∧ p.1 ≤ Elem.uEps ε₀-d/2}
       UniformJetLimit 2 L (fun n => Ω (εn n)) (Ω ε₀) ∧
       UniformJetLimit 2 L (fun n => r (εn n)) (r ε₀) ∧
       UniformJetLimit 2 L (fun n => φ (εn n)) (φ ε₀))),
    Tendsto (fun ε => YClass.ckNorm 2 R
      ((fun ξ => φ ε (uIn,ξ)) ∘
          Function.invFunOn (fun ξ => r ε (uIn,ξ)) (Icc uIn (X ε)) -
        (fun ξ => φ ε₀ (uIn,ξ)) ∘
          Function.invFunOn (fun ξ => r ε₀ (uIn,ξ)) (Icc uIn (X ε₀))))
      (𝓝[Ioo 0 εStar] ε₀) (𝓝 0) := by
  intro H J G D Ωξ rξ φξ X cone hBn05 hJ hε₀ hR hd hδL hη hgeometry hmargin hBnc0906
  have hab : εa < εb := hε₀.1.trans hε₀.2
  have ha : 0 < εa := (hJ ⟨le_rfl,hab.le⟩).1
  have hsmall (ε : ℝ) (hε : ε ∈ Icc εa εb) : uIn < uEps ε := by
    have hleft := (hgeometry ε hε).1
    linarith only [hleft,hd,le_max_left d η]
  obtain ⟨hsξ,hslopeξ,hX,_,hpoly,_,_⟩ :=
    bndStability_fixed_background_chart hn huIn hV0 hs hslope ha hab hsmall hvStar hVsharp hVfit
  have hmap (ε : ℝ) (hε : ε ∈ Icc εa εb) (ξ : ℝ) (hξ : ξ ∈ Icc (uEps ε) (X ε)) :
      (uEps ε,ξ) ∈ D :=
    (hpoly ε hε).2.2 ⟨(hsmall ε hε).le,le_rfl,hξ.1,hξ.2⟩
  exact bndThmp_prescribed_family_of_inputs hΛ hBn05 hJ hε₀ hR hd hδL hη hgeometry hX
    hsξ.2.1 (hsξ.2.2.1.of_le (by norm_num)) (hsξ.2.2.2.1.of_le (by norm_num))
    (hsξ.2.2.2.2.1.of_le (by norm_num))
    (fun p hp => ⟨hsξ.2.2.2.2.2.1 p hp,hslopeξ p hp⟩)
    hmap (fun _ _ _ hξ => ⟨rfl,hξ⟩) hmargin hBnc0906

end CriticalCollapse.BnChainE

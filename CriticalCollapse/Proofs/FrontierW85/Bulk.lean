module

public import CriticalCollapse.Proofs.FrontierW85.BulkInputs

@[expose] public section
namespace CriticalCollapse.FrontierW85

open Set Filter Topology DoubleNull Geom Elem B0 B0x287 B0ChainB
  BnChainA BnChainB BnChainC BnChainD BnChainE Bnc181 Gcc258 P51x289
  B03265 GtCt14 GGGou2 CentreExt

open FrontierBP FrontierW83

set_option autoImplicit false

/-- Graph node BND-BULK: the actual
translated negative-branch members satisfy the factor-six stability bound
on the moving bulk polygon, with the source near and top jet errors.
The reference extension and strip width precede the approximating sequence. -/
theorem bndBulk
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (C C_I C_H : ℝ) (hC : 0 < C) (hCI : 0 < C_I) (hCH : 1 ≤ C_H) :
    let CE := max C (C * (kappaLN n (b0c n) Λ / 2))
    ∃ U > 0, ∃ Vstar > 0,
    ∀ uIn ∈ Ioo (-U) 0, ∀ V0 ∈ Ioc (0 : ℝ) Vstar,
    ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    IsB0Background n Λ (kappaLN n (b0c n) Λ) C C_I uIn V0 Ω2 r φ →
    ∀ (B : ExteriorBackground 3 n Λ (kappaLN n (b0c n) Λ) C_H uIn)
      (F₀ : ExteriorAuxiliaryFamily B V0),
    localCkLimit 3 uIn V0 F₀.lapse Ω2 →
    localCkLimit 4 uIn V0 F₀.radius r →
    localCkLimit 3 uIn V0 F₀.scalar φ →
    ∃ δ > 0,
    let Wret := min (min 1 ((kappaLN n (b0c n) Λ)/(2*CE))*(4 : ℝ)^(-(b0c n^2+2) : ℝ)*V0/2) V0
    ∀ (ε₂ : ℝ) (P : ℝ → Prop),
    let εFam := bncFamilyCutoff (eps1 uIn) ε₂ δ P
    ∀ ε₀ ∈ Ioo 0 εFam,
    let εa := ε₀/2
    let εb := (ε₀+εFam)/2
    let J := Icc εa εb
    ∃ vStar ∈ Ioo (uEps εa) 0,
    let H := bnc01CommonCoordinate n vStar
    let Vcut := fun ε => Function.invFunOn (bnTildeV n uIn V0 Ω2 r ε) (Icc 0 V0) Wret
    let X := H ∘ Vcut
    let G := Function.invFunOn H (Icc (b0VGamma n uIn) V0)
    let Pbg := kM uIn (uEps εa) (H V0)
    let Ωbg := paperChartLapse (Icc uIn (H V0)) G Ω2
    let rbg := paperChartField G r
    let φbg := paperChartField G φ
    let D := fun ε => bnc04Domain uIn (uEps ε) (X ε)
    let datum := fun ε u => (1-ε)*phiCenterLog (b0c n) u
    let top := fun ε ξ =>
      let T := bndTopData Pbg Ωbg rbg φbg ε ξ
      ![Real.exp T.2.1, T.1, T.2.2]
    ∃ f : ℝ → Fin 3 → ℝ × ℝ → ℝ,
    (∀ ε ∈ J, IsDoubleNullSolution 3 Λ (D ε) (f ε 0) (f ε 1) (f ε 2) ∧
      (∀ p ∈ D ε, 0 < partialV (D ε) (f ε 1) p) ∧
      (∀ p ∈ D ε ∩ centerLine,
        f ε 1 p=0 ∧ partialV (D ε) (f ε 1) p=1/2 ∧ f ε 0 p=1 ∧ f ε 2 p=datum ε p.1) ∧
      ∀ j, ∀ ξ ∈ Icc (uEps ε) (X ε), f ε j (uEps ε,ξ)=top ε ξ j) ∧
    let c := uEps ε₀
    let d := (uEps εb-uIn)/2
    let δL := bncLeftWidth (b0c n) Λ uIn εa εb
    ∃ σ ∈ Ioo (0 : ℝ) 1, ∃ Ωe re φe : ℝ × ℝ → ℝ,
      let De := bnc04Domain (uIn-σ) c (X ε₀)
      IsDoubleNullSolution 3 Λ De Ωe re φe ∧
      (EqOn Ωe (f ε₀ 0) (D ε₀) ∧ EqOn re (f ε₀ 1) (D ε₀) ∧ EqOn φe (f ε₀ 2) (D ε₀)) ∧
      ∃ η₃ > 0,
      let Ileft := uIn-2*σ
      let Itop := c-d/4
      let A := fC2Norm Ileft (Itop-Ileft) (datum ε₀)+1
      let δT := min (delta14 (4*(1+|Λ|+A^2))) (min δL (d/2))
      let δN := min (min δL η₃) δT
      0 < δN ∧ (∀ ε ∈ J, uEps ε + δN ≤ X ε) ∧
      ∀ θ ∈ Ioo 0 (min 1 (X ε₀-c-δN/2)),
        ∃ L ≥ 0, ∀ εn : ℕ → ℝ, (∀ k, εn k ∈ J) → Tendsto εn atTop (𝓝 ε₀) →
          let s := fun k => uEps (εn k)-c
          let Dk := fun k => bnc04Domain (uIn-s k) c (X (εn k)-s k)
          let F := fun k => bndField (fun p => f (εn k) 0 (p.1+s k,p.2+s k))
            (fun p => f (εn k) 1 (p.1+s k,p.2+s k))
            (fun p => f (εn k) 2 (p.1+s k,p.2+s k))
          let Fe := bndField Ωe re φe
          let X₁ := X ε₀-θ
          let I := Icc (c+δN/2) X₁
          let N := fun k => {p : ℝ × ℝ | uIn-s k ≤ p.1 ∧ p.1 ≤ c ∧ p.1 ≤ p.2 ∧ p.2 ≤ p.1+δN}
          let β := fun k =>
            sSup ((fun p => bndJetError (bndJet (Dk k) (F k) p) (bndJet De Fe p)) '' N k) +
            sSup (bndTopError I (fun ξ => F k (c,ξ)) (fun ξ => Fe (c,ξ)) '' I)
          Tendsto β atTop (𝓝 0) ∧
            ∀ᶠ k in atTop,
              sSup ((fun p => bndJetError (bndJet (Dk k) (F k) p) (bndJet De Fe p)) ''
                bndBulkDomain (uIn-s k) c X₁ δN) ≤
                6*β k*Real.exp ((2*(2*L+1))*((c-uIn+σ)+(X ε₀-uIn+σ))) := by
  intro CE
  have hCC : C ≤ CE := le_max_left _ _
  have hCE : 0 < CE := hC.trans_le hCC
  obtain ⟨U,hU,Vstar,hVstar,corner⟩ := FrontierW80.bnc0906 n hn Λ hΛ CE C_I C_H hCE hCI hCH
  let κ := kappaLN n (b0c n) Λ
  have hκ : 0 < κ := by
    dsimp [κ,kappaLN]
    have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hΛR : 0 < |Λ| := abs_pos.mpr hΛ.ne
    positivity
  obtain ⟨UC,hUC,cover⟩ := bndThmp_canonical_cutoff_fits hn κ CE hκ hCE
  let U' := min U (min UC (1/2))
  refine ⟨U',lt_min hU (lt_min hUC (by norm_num)),Vstar,hVstar,?_⟩
  intro uIn hu V₀ hV₀ Ω r φ hBg B F₀ hΩ hr hφ
  have hBG := bulkBackgroundCoefficient hCC hBg
  have huU : uIn ∈ Ioo (-U) 0 :=
    ⟨(neg_le_neg (min_le_left U (min UC (1/2)))).trans_lt hu.1,hu.2⟩
  have huAbs : |uIn| < U' := by
    rw [abs_of_neg hu.2]
    exact neg_lt.mp hu.1
  have huUC : |uIn| ≤ UC :=
    huAbs.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hu1 : |uIn| < 1 :=
    huAbs.trans ((min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by norm_num)))
  obtain ⟨δ,hδ,members⟩ := corner uIn huU V₀ hV₀ Ω r φ hBG B F₀ hΩ hr hφ
  refine ⟨δ,hδ,?_⟩
  intro Wret ε₂ P εFam ε₀ hε₀ εa εb J
  have ha : 0 < εa := half_pos hε₀.1
  have hεFam : 0 < εFam := hε₀.1.trans hε₀.2
  have hab' : εa < εb := by dsimp [εa,εb]; linarith only [hεFam]
  have hab : εa ≤ εb := hab'.le
  have hJ : Icc εa εb ⊆ Ioo 0 εFam := by
    intro e he
    refine ⟨ha.trans_le he.1,he.2.trans_lt ?_⟩
    dsimp [εb]
    linarith only [hε₀.2]
  have hmem₀ : ε₀ ∈ Icc εa εb := by
    dsimp [εa,εb]
    exact ⟨by linarith only [hε₀.1],by linarith only [hε₀.2]⟩
  have hmemB : εb ∈ Icc εa εb := ⟨hab,le_rfl⟩
  have hcut : εFam ≤ eps1 uIn := by
    dsimp [εFam,bncFamilyCutoff]
    exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hFam1 : εFam ≤ 1 := bnc0901S_familyCutoff_le_one _ _ _ _
  have hUE (e : ℝ) (he : e ∈ Icc εa εb) : uIn < uEps e :=
    ((bn01_between_iff hu.2 (by linarith only [neg_abs_le uIn,hu1]) (hJ he).1).mpr
      ((hJ he).2.trans_le hcut)).1
  obtain ⟨vStar,hvStar,Hfamily⟩ := members ε₂ P εa εb hab hJ
  refine ⟨vStar,hvStar,?_⟩
  intro H Vcut X G Pbg Ωbg rbg φbg D datum top
  obtain ⟨f,hf,η,hη,hcorn⟩ := Hfamily
  refine ⟨f,hf,?_⟩
  intro c d δL
  have hd : 0 < d := half_pos (sub_pos.mpr (hUE εb hmemB))
  have hdlt : d < uEps εb-uIn := by dsimp [d]; linarith only [hUE εb hmemB]
  have hδL : 0 < δL := by
    have h := bnc0903_reference_interval (q := b0c n) hΛ hab hJ hu.2 hu1 hmem₀
    exact h.1.trans_le (by linarith only [h.1,h.2.2.2])
  let η₃ := min η (min d ((vStar-uEps εa)/2))
  have hη₃ : 0 < η₃ := lt_min hη (lt_min hd (half_pos (sub_pos.mpr hvStar.1)))
  have hηle : η₃ ≤ η := min_le_left _ _
  have hηd : η₃ ≤ d := (min_le_right _ _).trans (min_le_left _ _)
  have hηsplice : uEps εa+η₃ ≤ vStar := by
    have hηs : η₃ ≤ (vStar-uEps εa)/2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith only [hηs,hvStar.1]
  have hleft : uIn+max d η₃ ≤ uEps εb := by
    rw [max_eq_left hηd]
    linarith only [hdlt]
  have hext : regionExt uIn V₀ ⊆ b0P n uIn V₀ := fun p hp =>
    ⟨hp.1,hp.2.1,(b0Vchart_neg (n := n) hp.2.1).le.trans hp.2.2.1,hp.2.2.2⟩
  have hcover (e : ℝ) (he : e ∈ J) :
      0 ≤ Wret ∧ Wret ≤ bnTildeV n uIn V₀ Ω r e V₀ :=
    cover huUC hu.2 hV₀.1 Ω r φ hBG e
      ⟨(hJ he).1,le_min ((hJ he).2.le.trans hFam1) ((hJ he).2.le.trans hcut)⟩
  have hgeom : ∀ e ∈ J, uIn ≤ uEps e-max d η₃ ∧ uEps e+η₃ ≤ X e :=
    bndStability_source_window_geometry hn hV₀.1
    (hBG.1.1.2.2.1.mono hext) (hBG.1.1.2.2.2.1.mono hext)
    (fun p hp => hBG.1.1.2.2.2.2.2.1 p (hext hp))
    (fun p hp => ((hBG.2.2.1 p hp).2).trans_le (hBG.2.2.1 p hp).1)
    ha hUE hvStar.2 (hcover ε₀ hmem₀).1 (fun e he => (hcover e he).2) hleft hηsplice
  have hBgSl := bndData_background_slope hn hu.2 hV₀.1 hBG.1.1
    (fun p hp => (hBG.2.1 p hp).2.1)
    (fun p hp => ((hBG.2.2.1 p hp).2).trans_le (hBG.2.2.1 p hp).1)
  obtain ⟨_, _, hXcont, _, hPoly, _, _⟩ :=
    bndStability_fixed_background_chart hn hu.2 hV₀.1 hBG.1.1 hBgSl ha
      hab' hUE hvStar
      (hcover ε₀ hmem₀).1 (fun e he => (hcover e he).2)
  change ContinuousOn X J at hXcont
  obtain ⟨hBgSol, hBgSlope⟩ := bulkCommonTopBackground (by omega : 1 ≤ n)
    (hUE εa ⟨le_rfl, hab⟩) hvStar.1.le hvStar.2 hV₀.1 hBG.1.1 hBgSl
  clear corner cover members hBG hΩ hr hφ
  have hcX : c < X ε₀ := (lt_add_of_pos_right c hη₃).trans_le (hgeom ε₀ hmem₀).2
  have hcneg : c < 0 := uEps_neg hε₀.1
  have hlog : ContDiffOn ℝ 4 (fun w : ℝ => Real.log (-w)) (Icc (uIn-1) c) :=
    contDiffOn_id.neg.log (fun w hw => (neg_pos.mpr (hw.2.trans_lt hcneg)).ne')
  have hdatum : ContDiffOn ℝ 4 (datum ε₀) (Icc (uIn-1) c) :=
    contDiffOn_const.mul (contDiffOn_const.mul hlog)
  obtain ⟨σ,hσ,hσ1,Ωe,re,φe,hsolE,hagree,hcentreE,hre,_⟩ :=
    bndExt_from_solution hΛ (hUE ε₀ hmem₀) hcX hdatum
      (hf ε₀ hmem₀).1 (hf ε₀ hmem₀).2.2.1 (hf ε₀ hmem₀).2.1
  let S := bndNcWindow d (min δL η₃) η₃
  let T := bndNcWindow d (min δL η) η
  have hST : S ⊆ T := by
    intro p hp
    rcases hp with hp | hp
    · exact Or.inl ⟨hp.1,hp.2.1,hp.2.2.1.trans (min_le_min le_rfl hηle),hp.2.2.2⟩
    · exact Or.inr ⟨⟨hp.1.1,hp.1.2.trans hηle⟩,⟨hp.2.1,hp.2.2.trans hηle⟩⟩
  have hS : UniqueDiffOn ℝ S := (bndNc_window_calculus hd (lt_min hδL hη₃) hη₃).2
  have hSdense : S ⊆ closure (interior S) := nearCorner_denseInterior hd (lt_min hδL hη₃) hη₃
  have hMap (e : ℝ) (he : e ∈ J) : MapsTo (bnc0906Translate (uEps e)) S (D e) :=
    bndNc_window_maps (hgeom e he).1 (hgeom e he).2 hη₃.le
  have hSmooth (e : ℝ) (he : e ∈ J) (j : Fin 3) :
      ContDiffOn ℝ 3 (f e j ∘ bnc0906Translate (uEps e)) S := by
    have hτ : ContDiffOn ℝ 3 (bnc0906Translate (uEps e)) S := by
      unfold bnc0906Translate
      fun_prop
    apply ContDiffOn.comp _ hτ (hMap e he)
    fin_cases j
    · exact (hf e he).1.2.2.1
    · exact (hf e he).1.2.2.2.1.of_le (by norm_num)
    · exact (hf e he).1.2.2.2.2.1
  have hrpos (e : ℝ) (he : e ∈ J) (p : ℝ × ℝ) (hp : p ∈ D e)
      (ho : p ∉ centerLine) : 0 < f e 1 p := by
    have hseg : ∀ v ∈ Icc p.1 p.2, (p.1,v) ∈ D e :=
      fun _ hv => ⟨hp.1,hp.2.1,hv.1,hv.2.trans hp.2.2.2⟩
    exact bnc04_pos_of_partialV_pos ((hf e he).1.2.2.2.1.of_le (by norm_num))
      (lt_of_le_of_ne hp.2.2.1 ho) hseg
      ((hf e he).2.2.1 _ ⟨hseg _ ⟨le_rfl,hp.2.2.1⟩,rfl⟩).1
      (fun v hv => (hf e he).2.1 _ (hseg v hv))
  -- Retain the strip containment and the positive radius of the same
  -- reference extension when assembling the landed near-centre estimate.
  have hall (εn : ℕ → ℝ) (hm : ∀ k, εn k ∈ J) (hl : Tendsto εn atTop (𝓝 ε₀)) := by
    obtain ⟨hR,hO,hP,_,hL,_⟩ := hcorn d ⟨hd,hdlt⟩ ε₀ hmem₀ εn hm hl
    have hrestrict (j : Fin 3) (k : ℕ) (hk : (k : WithTop ℕ∞) ≤ 3)
        (h : UniformJetLimit k T
          (fun m => f (εn m) j ∘ bnc0906Translate (uEps (εn m)))
          (f ε₀ j ∘ bnc0906Translate c)) :=
      nearCorner_restrictJets hST hS hSdense
        (fun m => (hSmooth _ (hm m) j).of_le hk) ((hSmooth _ hmem₀ j).of_le hk) h
    have hconst := nearCentre_fullJetSupremum (q := b0c n) hΛ hσ hd hδL hη₃ hε₀.1
      rfl (fun _ => rfl) hl (hgeom _ hmem₀).1 (hgeom _ hmem₀).2
      (fun m => (hgeom _ (hm m)).1) (fun m => (hgeom _ (hm m)).2)
      (fun m => (hf _ (hm m)).1) (fun m => hrpos _ (hm m))
      (fun m t ht => (hf _ (hm m)).2.2.1 (t,t) ⟨ht,rfl⟩)
      (hf _ hmem₀).1 hsolE hre
      (fun t ht => hcentreE (t,t) ⟨ht,rfl⟩)
      ⟨hagree.1.symm,hagree.2.1.symm,hagree.2.2.symm⟩
      ⟨⟨hrestrict 0 2 (by norm_num) hO,hrestrict 1 3 le_rfl hR,
          hrestrict 2 2 (by norm_num) hP⟩,by
          have hEq : (leftStrip uIn c δL ∩ {p | p.1 ≤ c-d/2}) =
              {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ c ∧
                p.2-p.1 ≤ δL ∧ p.1 ≤ c-d/2} := by
            ext p
            exact ⟨fun h => ⟨h.1.1.1,h.1.1.2.1,h.1.1.2.2,h.1.2,h.2⟩,
              fun h => ⟨⟨⟨h.1,h.2.1,h.2.2.1⟩,h.2.2.2.1⟩,h.2.2.2.2⟩⟩
          rw [← hEq]
          exact ⟨hL 0,hL 1,hL 2⟩⟩
    exact hconst
  have hNearFixed := hall (fun _ => ε₀) (fun _ => hmem₀) tendsto_const_nhds
  let δN := min (min δL η₃)
    (min (delta14 (4*(1+|Λ|+(fC2Norm (uIn-2*σ) ((c-d/4)-(uIn-2*σ))
      (datum ε₀)+1)^2))) (min δL (d/2)))
  have hδ : 0 < δN := hNearFixed.1
  have hδN : δN ≤ η₃ := hNearFixed.2.2.2.1
  have hWidth (e : ℝ) (he : e ∈ J) : uEps e + δN ≤ X e :=
    (add_le_add_right hδN (uEps e)).trans (hgeom e he).2
  refine ⟨σ, ⟨hσ, hσ1⟩, Ωe, re, φe, hsolE, hagree, η₃, hη₃, hδ, hWidth, ?_⟩
  intro θ hθ
  have hI : c+δN/2 < X ε₀-θ := by
    have hh : θ < X ε₀-c-δN/2 := hθ.2.trans_le (min_le_right _ _)
    linarith only [hh]
  obtain ⟨L, hL, hBulk⟩ := bndBulk_uniform_source_assembly
    (hUE ε₀ hmem₀) hσ hδ hθ.1.le hI hsolE hre
  refine ⟨L, hL, ?_⟩
  intro εn hm hl s Dk F Fe X₁ I N β
  let Ωn := fun k (p : ℝ × ℝ) => f (εn k) 0 (p.1+s k,p.2+s k)
  let rn := fun k (p : ℝ × ℝ) => f (εn k) 1 (p.1+s k,p.2+s k)
  let φn := fun k (p : ℝ × ℝ) => f (εn k) 2 (p.1+s k,p.2+s k)
  let Hn := fun k => X (εn k)-s k
  have hWithin : Tendsto εn atTop (𝓝[J] ε₀) :=
    tendsto_nhdsWithin_iff.mpr ⟨hl, Eventually.of_forall hm⟩
  have huCont : ContinuousOn uEps J := bn01_continuousOn.mono (fun e he => ha.trans_le he.1)
  have hs : Tendsto s atTop (𝓝 0) := by
    simpa only [s, c, Function.comp_def, sub_self] using
      ((huCont ε₀ hmem₀).tendsto.comp hWithin).sub_const (uEps ε₀)
  have hHlim : Tendsto Hn atTop (𝓝 (X ε₀)) := by
    have hXlim : Tendsto (fun k => X (εn k)) atTop (𝓝 (X ε₀)) :=
      (hXcont ε₀ hmem₀).tendsto.comp hWithin
    simpa only [Hn, sub_zero] using hXlim.sub hs
  have hCut : ∀ᶠ k in atTop, X₁ ≤ Hn k :=
    (hHlim.eventually (eventually_gt_nhds (show X₁ < X ε₀ by
      dsimp [X₁]; linarith only [hθ.1]))).mono (fun _ hk => hk.le)
  have hCancel (k : ℕ) : uEps (εn k)-s k = c := by dsimp [s]; ring
  have hShiftImg (k : ℕ) :
      (fun p : ℝ × ℝ => (p.1+s k,p.2+s k)) '' Dk k = D (εn k) := by
    have hh := bndShift_polygon uIn (uEps (εn k)) (X (εn k)) (s k)
    rw [hCancel] at hh
    exact hh
  have hSoln (k : ℕ) : IsDoubleNullSolution 3 Λ (Dk k) (Ωn k) (rn k) (φn k) :=
    bndShift_solution (hShiftImg k) (hf _ (hm k)).1
  have hPosn (k : ℕ) (p : ℝ × ℝ) (hp : p ∈ Dk k) (hoff : p ∉ centerLine) :
      0 < rn k p := by
    apply hrpos _ (hm k)
    · rw [← hShiftImg k]
      exact mem_image_of_mem _ hp
    · intro he
      apply hoff
      change p.1+s k = p.2+s k at he
      exact add_right_cancel he
  have hWidek (k : ℕ) : c + δN ≤ Hn k := by
    have hk := hWidth _ (hm k)
    dsimp [Hn, s]
    linarith only [hk]
  have hNear := bulkNearError (s := s) (Hn := Hn) (Ω := Ωn) (r := rn) (φ := φn)
    ((hs.eventually (eventually_lt_nhds hσ)).mono (fun _ hk => hk.le))
    (hWidth _ hmem₀) hWidek hSoln hsolE (hall εn hm hl).2.2.2.2
  have hTrace (e : ℝ) (he : e ∈ J) :
      EqOn (fun ξ => bndField (f e 0) (f e 1) (f e 2) (uEps e,ξ))
        (bndTopData Pbg Ωbg rbg φbg e) (Icc (uEps e) (X e)) := by
    intro ξ hξ
    have h0 := (hf e he).2.2.2 0 ξ hξ
    have h1 := (hf e he).2.2.2 1 ξ hξ
    have h2 := (hf e he).2.2.2 2 ξ hξ
    change f e 0 (uEps e,ξ) = Real.exp ((bndTopData Pbg Ωbg rbg φbg e ξ).2.1) at h0
    change f e 1 (uEps e,ξ) = (bndTopData Pbg Ωbg rbg φbg e ξ).1 at h1
    change f e 2 (uEps e,ξ) = (bndTopData Pbg Ωbg rbg φbg e ξ).2.2 at h2
    refine Prod.ext h1 (Prod.ext ?_ h2)
    change Real.log (f e 0 (uEps e,ξ)) = (bndTopData Pbg Ωbg rbg φbg e ξ).2.1
    rw [h0, Real.log_exp]
  have hTraceE :
      EqOn (fun ξ => bndField Ωe re φe (c,ξ))
        (bndTopData Pbg Ωbg rbg φbg ε₀) (Icc c (X ε₀)) := by
    intro ξ hξ
    have hp : (c,ξ) ∈ D ε₀ := ⟨(hUE ε₀ hmem₀).le, le_rfl, hξ.1, hξ.2⟩
    exact (Prod.ext (hagree.2.1 hp)
      (Prod.ext (congrArg Real.log (hagree.1 hp)) (hagree.2.2 hp))).trans (hTrace _ hmem₀ hξ)
  have hMapTop (e : ℝ) (he : e ∈ J) (ξ : ℝ) (hξ : ξ ∈ Icc (uEps e) (X e)) :
      (uEps e,ξ) ∈ Pbg := by
    have hem := bn01_strictAntiOn.antitoneOn ha (ha.trans_le he.1) he.1
    have hp : (uEps e,ξ) ∈ D e := ⟨(hUE e he).le, le_rfl, hξ.1, hξ.2⟩
    have hSub : D e ⊆ (fun p : ℝ × ℝ => (p.1,H p.2)) '' b0P n uIn V₀ :=
      (hPoly e he).2.2
    obtain ⟨q, hq, hqeq⟩ := hSub hp
    have heq := congrArg Prod.snd hqeq
    have hUpper : ξ ≤ H V₀ := by
      change H q.2 = ξ at heq
      rw [← heq]
      exact (bnc01_common_smooth (by omega : 1 ≤ n) hvStar.2).2.1.monotone hq.2.2.2
    exact ⟨(hUE e he).le, hem, hξ.1, hUpper⟩
  have hTop := bndData_actual_top_jets ha hab'
    hmem₀ hm hl hδ hθ.1 hI hXcont
    hBgSol.2.1 (hBgSol.2.2.1.of_le (by norm_num)) (hBgSol.2.2.2.1.of_le (by norm_num))
    (hBgSol.2.2.2.2.1.of_le (by norm_num))
    (fun p hp => ⟨hBgSol.2.2.2.2.2.1 p hp, hBgSlope p hp⟩)
    (fun e he => (hPoly e he).2.1) hMapTop (fun k => hTrace _ (hm k)) hTraceE
  have hTop' (j : ℕ) (hj : j ≤ 2) :
      TendstoUniformlyOn (fun k => iteratedDerivWithin j (fun ξ => F k (c,ξ)) I)
        (iteratedDerivWithin j (fun ξ => Fe (c,ξ)) I) atTop I := by
    have hField (k : ℕ) : (fun ξ => F k (c,ξ)) =
        fun ξ => bndField (f (εn k) 0) (f (εn k) 1) (f (εn k) 2) (uEps (εn k),ξ+s k) := by
      funext ξ
      have he : c+s k = uEps (εn k) := by dsimp [s]; ring
      change bndField (f (εn k) 0) (f (εn k) 1) (f (εn k) 2) (c+s k,ξ+s k) = _
      rw [he]
    simp_rw [hField]
    exact hTop j hj
  obtain ⟨hβ, hZero, hEstimate, _⟩ := hBulk s Hn Ωn rn φn hs hCut
    (Eventually.of_forall fun k => ⟨hSoln k, hPosn k⟩)
    (fun η hη => (hNear η hη).mono fun _ hk p h1 h2 h3 h4 => hk p ⟨h1,h2,h3,h4⟩) hTop'
  refine ⟨hZero, ?_⟩
  filter_upwards [hEstimate] with k hk
  apply Real.sSup_le
  · rintro z ⟨p,hp,rfl⟩
    exact hk p hp
  · exact mul_nonneg (mul_nonneg (by norm_num) (hβ k)) (Real.exp_pos _).le

end CriticalCollapse.FrontierW85

module

public import CriticalCollapse.Proofs.NonColl.InnerIncomingCone
public import CriticalCollapse.Proofs.B0ChainB.Chain

@[expose] public section

namespace CriticalCollapse.NonColl

open Set B0 B0x287 B0ChainB BnChainB DoubleNull Elem GammaCe Gcc258 Geom LocRi191 NCData P51x289

/-- Graph node P:region-i-epsilon-proposition#c-in-convergence
(TeX L.2552–2556). On the entire Region I part of the incoming cone,
the radius-parametrized datum from the prescribed lower development is
C²-close to the datum from the background's full old-V cone. The right
endpoint is the perturbed radius at the matching curve on the initial
slice. All derivatives are within the stated closed radial interval. -/
theorem mainNoncollapsingProposition_regionIIncomingConeComparison
    {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ e > 0, ∀ a ∈ Ico (-U) 0, ∃ C > 0,
    ∀ V₀ > 0, ∀ Ω₀ r₀ φ₀ : ℝ × ℝ → ℝ,
      (IsDoubleNullSolution 3 Λ (b0P n a V₀) Ω₀ r₀ φ₀ ∧
        (∀ k : ℕ,
          ContDiffOn ℝ k (paperLapse n Ω₀) (b0D a) ∧
          ContDiffOn ℝ k (fun p => r₀ (toUV n p)) (b0D a) ∧
          ContDiffOn ℝ k (fun p => φ₀ (toUV n p)) (b0D a)) ∧
        ∀ u ∈ Ico a 0, r₀ (u,b0VGamma n u) = 0 ∧
          hawkingMass Λ (b0P n a V₀) Ω₀ r₀ (u,b0VGamma n u) = 0 ∧
          φ₀ (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
          partialV (b0P n a V₀) r₀ (u,b0VGamma n u) /
            (2*(n : ℝ)*|b0VGamma n u|^(2*(n : ℝ)-1)) = 1/2) →
      (∀ p ∈ regionExt a V₀,
        kappaLN n (b0c n) Λ / 4 * |p.1| ^ (b0c n ^ 2 + 2) ≤
          partialV (regionExt a V₀) r₀ p ∧
        0 < kappaLN n (b0c n) Λ / 4 * |p.1| ^ (b0c n ^ 2 + 2)) →
    ∀ ε ∈ Ioo 0 (min e (eps1 a)),
      let c := b0c n
      let t := uEps ε
      let s := vCurveEps c Λ ε t
      let x := vCurveEps c Λ ε a
      let L := kM a t s
      ∀ Ω r φ : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 3 Λ L Ω r φ →
        HasCenterData L (phiCenterLog (cEps c ε)) Ω r φ →
        (∀ p ∈ L, 0 < partialV L r p) →
        (∀ v ∈ Icc t s, r (t,v) = r₀ (t,b0Vchart n v) ∧
          φ (t,v) = (1-ε)*φ₀ (t,b0Vchart n v)) →
      let J := Icc 0 (r (a,x))
      let J₀ := Icc 0 (r₀ (a,V₀))
      let f := coneDatum a a s r φ
      let f₀ := coneDatum a (b0VGamma n a) V₀ r₀ φ₀
      0 < r (a,x) ∧ r (a,x) < r₀ (a,0) ∧
        (fun v => r (a,v)) '' Icc a x = J ∧
        ContDiffOn ℝ 2 f J ∧ ContDiffOn ℝ 2 f₀ J₀ ∧
        ∀ j ≤ 2, ∀ ρ ∈ J, |iteratedDerivWithin j f J ρ -
          iteratedDerivWithin j f₀ J₀ ρ| ≤ C*ε := by
  obtain ⟨UR,hUR,eR,heR,H⟩ := mainNoncollapsingProposition_nativeRegionIComparison hn hΛ
  obtain ⟨UO,hUO,HO⟩ := RiEps.epsilonRegion_uniform_order hn hΛ
  refine ⟨min UR UO,lt_min hUR hUO.1,min eR (1/16),lt_min heR (by norm_num),?_⟩
  intro a ha
  have haR : a ∈ Ico (-UR) 0 := ⟨(neg_le_neg (min_le_left _ _)).trans ha.1,ha.2⟩
  have haO : a ∈ Ico (-UO) 0 := ⟨(neg_le_neg (min_le_right _ _)).trans ha.1,ha.2⟩
  obtain ⟨C,hC,HC⟩ := H a haR
  refine ⟨C,hC,?_⟩
  intro V₀ hV₀ Ω₀ r₀ φ₀ hBG hExt ε hε c t s x L Ω r φ hSol hCentre hSlope hTrace J J₀ f f₀
  let R₀ := fun p : ℝ × ℝ => r₀ (toUV n p)
  let Φ₀ := fun p : ℝ × ℝ => φ₀ (toUV n p)
  obtain ⟨hPaper,hCentre₀⟩ :=
    nonCollapsingDataDefinition_smoothPaperBackground hn hΛ ha.2 hV₀ hBG
  have hP := hPaper 3 (by decide)
  have hεR : ε ∈ Ioo 0 (min eR (eps1 a)) :=
    ⟨hε.1,hε.2.trans_le (min_le_min_right _ (min_le_left _ _))⟩
  have hεO : ε ∈ Ioo 0 (min (1/16) (eps1 a)) :=
    ⟨hε.1,hε.2.trans_le (min_le_min_right _ (min_le_right _ _))⟩
  obtain ⟨hat,hWidth,_⟩ := HO c (b0c_sq_eq n hn) a haO ε hεO
  have ht : t < 0 := uEps_neg hε.1
  have hts : t < s := hWidth t ⟨hat.le,le_rfl⟩
  have hax : a < x := hWidth a ⟨le_rfl,hat.le⟩
  have hce : cEps c ε ≠ 0 :=
    mul_ne_zero (by linarith only [hεO.2.trans_le (min_le_left _ _)]) (b0Par_c_pos n hn).ne'
  have hxs : x ≤ s :=
    (RrChainC.rr64bW_curveStrictMono hΛ hce).monotoneOn (hat.le.trans ht.le) ht.le hat.le
  have hSI : MapsTo (fun v => (a,v)) (Icc a s) L :=
    fun _ hv => ⟨le_rfl,hat.le,hv.1,hv.2⟩
  have hSx := hSI.mono_left (Icc_subset_Icc_right hxs)
  have hRegion (v : ℝ) (hv : v ∈ Icc a x) : (a,v) ∈ regionIEps a t c Λ ε :=
    ⟨le_rfl,hat.le,hv.1,hv.2⟩
  have hZero := (hCentre.1 (a,a) (hSI ⟨le_rfl,(hat.trans hts).le⟩)).2.mpr rfl
  have hMono := (incomingConeBondiJetIdentities (hat.trans hts) hSol.2.1 hSI
    (hSol.2.2.2.1.of_le (by norm_num)) (hSol.2.2.2.2.1.of_le (by norm_num))
    (fun v hv => hSlope _ (hSI hv))).1
  have hR : 0 < r (a,x) := by
    have h := hMono ⟨le_rfl,(hat.trans hts).le⟩ ⟨hax.le,hxs⟩ hax
    change r (a,a) < r (a,x) at h
    rwa [hZero] at h
  have hImage := (hSol.2.2.2.1.continuousOn.comp
    (continuous_const.prodMk continuous_id).continuousOn hSx).image_Icc_of_monotoneOn
      hax.le (hMono.monotoneOn.mono (Icc_subset_Icc_right hxs))
  change (fun v => r (a,v)) '' Icc a x = Icc (r (a,a)) (r (a,x)) at hImage
  rw [hZero] at hImage
  have hComparison := HC (paperLapse n Ω₀) R₀ Φ₀ hP hCentre₀ ε hεR Ω r φ hSol hCentre
    hSlope hTrace
  obtain ⟨x₀,hx₀,hRX⟩ := hComparison.1 x (hRegion x ⟨hax.le,le_rfl⟩)
  have hAxis : R₀ (a,a) = 0 := (hBG.2.2 a ⟨le_rfl,ha.2⟩).1
  have hx₀' : a < x₀ := by
    refine lt_of_le_of_ne hx₀.2.1 ?_
    intro heq
    rw [← heq,hAxis] at hRX
    exact hR.ne' hRX
  have hSlice₀ : MapsTo (fun v => (a,v)) (Icc a x₀) (b0D a) :=
    fun _ hv => ⟨le_rfl,hv.1,hv.2.trans_lt hx₀.2.2⟩
  have hSlope₀ (v : ℝ) (hv : v ∈ Icc a x₀) : 0 < partialV (b0D a) R₀ (a,v) :=
    (by norm_num : (0:ℝ) < 1/2).trans_le
      ((b0Mono_fromSolution_of_inputs hn hΛ ha.2 hV₀ hBG) _ (hSlice₀ hv)).2.1
  obtain ⟨hf,_,hDiff⟩ := innerIncomingCone_comparison
    (r := r) (φ := φ) (r₀ := R₀) (φ₀ := Φ₀) hax hx₀' hxs le_rfl hR
    hSol.2.1 hP.2.1 hSI hSlice₀
    (hSol.2.2.2.1.of_le (by norm_num)) (hSol.2.2.2.2.1.of_le (by norm_num))
    (hP.2.2.2.1.of_le (by norm_num)) (hP.2.2.2.2.1.of_le (by norm_num))
    (fun v hv => hSlope _ (hSI hv)) hSlope₀ hZero hAxis le_rfl hRX.le
    (fun v hv V hV => hComparison.2 v V (hRegion v hv) (hSlice₀ hV))
  let S₀ := Icc a x₀
  let T₀ := Icc (b0VGamma n a) V₀
  have hMap : MapsTo (b0Vchart n) S₀ T₀ := fun v hv =>
    ⟨(b0Vchart_le_iff (by omega : 1 ≤ n) ha.2 (hv.2.trans_lt hx₀.2.2)).2 hv.1,
      (b0Vchart_neg (hv.2.trans_lt hx₀.2.2)).le.trans hV₀.le⟩
  have hBgRadius := b0GaugeFf_fromSolution_of_inputs hn hΛ ha.2 hBG hExt hV₀
  have hBgSlice : MapsTo (fun V => (a,V)) T₀ (b0P n a V₀) :=
    fun _ hV => ⟨le_rfl,ha.2,hV.1,hV.2⟩
  have hV₀' : b0VGamma n a < V₀ := (b0Vchart_neg ha.2).trans hV₀
  obtain ⟨hMono₀,_,hf₀,_⟩ := incomingConeBondiJetIdentities hV₀' hBG.1.2.1 hBgSlice
    (hBG.1.2.2.2.1.of_le (by norm_num)) (hBG.1.2.2.2.2.1.of_le (by norm_num)) (by
      intro V hV
      obtain ⟨heq,hpos⟩ := hBgRadius.2.1 V hV
      linarith only [heq,hpos])
  change ContDiffOn ℝ 2 f₀ (Icc (r₀ (a,b0VGamma n a)) (r₀ (a,V₀))) at hf₀
  rw [(hBG.2.2 a ⟨le_rfl,ha.2⟩).1] at hf₀
  have hPaperMono : StrictMonoOn (fun v => R₀ (a,v)) S₀ := fun v hv w hw hvw =>
    hMono₀ (hMap hv) (hMap hw)
      ((b0Vchart_lt_iff (by omega : 1 ≤ n) (hv.2.trans_lt hx₀.2.2)
        (hw.2.trans_lt hx₀.2.2)).2 hvw)
  have hPaperImage := (hP.2.2.2.1.continuousOn.comp
    (continuous_const.prodMk continuous_id).continuousOn hSlice₀).image_Icc_of_monotoneOn
      hx₀'.le hPaperMono.monotoneOn
  change (fun v => R₀ (a,v)) '' S₀ = Icc (R₀ (a,a)) (R₀ (a,x₀)) at hPaperImage
  rw [hAxis,← hRX] at hPaperImage
  have hData : EqOn (coneDatum a a x₀ R₀ Φ₀) f₀ J := by
    intro ρ hρ
    obtain ⟨v,hv,hvρ⟩ := show ρ ∈ (fun v => R₀ (a,v)) '' S₀ from hPaperImage.symm ▸ hρ
    change R₀ (a,v) = ρ at hvρ
    have hVρ : r₀ (a,b0Vchart n v) = ρ := hvρ
    have hInv := hPaperMono.injOn.leftInvOn_invFunOn hv
    have hInv₀ := hMono₀.injOn.leftInvOn_invFunOn (hMap hv)
    rw [hvρ] at hInv
    rw [hVρ] at hInv₀
    change φ₀ (a,b0Vchart n (Function.invFunOn (fun v => R₀ (a,v)) S₀ ρ)) =
      φ₀ (a,Function.invFunOn (fun v => r₀ (a,v)) T₀ ρ)
    rw [hInv,hInv₀]
  have hTzero : 0 ∈ T₀ := ⟨(b0Vchart_neg ha.2).le,hV₀.le⟩
  have hTend : V₀ ∈ T₀ := ⟨hTzero.1.trans hV₀.le,le_rfl⟩
  have hEnd : r (a,x) < r₀ (a,0) := by
    rw [hRX]
    exact hMono₀ (hMap ⟨hx₀'.le,le_rfl⟩) hTzero (b0Vchart_neg hx₀.2.2)
  refine ⟨hR,hEnd,hImage,hf,hf₀,?_⟩
  intro j hj ρ hρ
  have hBound := hEnd.le.trans (hMono₀.monotoneOn hTzero hTend hV₀.le)
  rw [← mainNoncollapsing_convergenceOnCIn_derivativeRestrict hR hBound hf₀ hj hρ]
  rw [← iteratedDerivWithin_congr hData hρ]
  exact hDiff j hj ρ hρ

/-- Graph node P:main-noncollapsing-proposition#convergence-on-c-in
(BNASM-CLOSE §5.2, Region I). The actual full-width backward development
induces a scalar datum on its whole native cone. Its radial jets of
orders zero, one and two satisfy the Region I comparison through the
matching-curve endpoint on the initial slice. -/
theorem mainNoncollapsingProposition_fullDevelopment_regionIIncomingCone
    {n : ℕ} {Λ η : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0)
    (hη : 0 < η) (hη₁ : η ≤ 1/(4*(n : ℝ)))
    (A : ℝ) (hA : 0 < A) (C_H : ℝ) (hCH : 1 ≤ C_H) :
    ∃ U > 0, ∃ Vstar > 0,
    ∀ uIn ∈ Ico (-U) (0:ℝ), ∃ C > 0, ∀ V₀ ∈ Ioc (0:ℝ) Vstar,
    ∀ Ω₀ r₀ φ₀ : ℝ × ℝ → ℝ,
      (IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ω₀ r₀ φ₀ ∧
        (∀ k : ℕ, ContDiffOn ℝ k (paperLapse n Ω₀) (b0D uIn) ∧
          ContDiffOn ℝ k (fun p => r₀ (toUV n p)) (b0D uIn) ∧
          ContDiffOn ℝ k (fun p => φ₀ (toUV n p)) (b0D uIn)) ∧
        ∀ u ∈ Ico uIn 0, r₀ (u,b0VGamma n u)=0 ∧
          hawkingMass Λ (b0P n uIn V₀) Ω₀ r₀ (u,b0VGamma n u)=0 ∧
          φ₀ (u,b0VGamma n u)=-b0c n*Real.log (-u) ∧
          partialV (b0P n uIn V₀) r₀ (u,b0VGamma n u)/
            (2*(n:ℝ)*|b0VGamma n u|^(2*(n:ℝ)-1))=1/2) →
    (∀ p ∈ regionExt uIn V₀,
      kappaLN n (b0c n) Λ/4*|p.1|^(b0c n^2+2) ≤ partialV (regionExt uIn V₀) r₀ p ∧
      0 < kappaLN n (b0c n) Λ/4*|p.1|^(b0c n^2+2)) →
    let c := b0c n
    HasCurveCData c Λ uIn (regionI c Λ uIn) A (paperLapse n Ω₀) (r₀ ∘ toUV n) (φ₀ ∘ toUV n) →
    ∀ (B : ExteriorBackground 3 n Λ (kappaLN n (b0c n) Λ) C_H uIn)
      (F₀ : ExteriorAuxiliaryFamily B V₀),
    localCkLimit 3 uIn V₀ F₀.lapse Ω₀ →
    localCkLimit 4 uIn V₀ F₀.radius r₀ →
    localCkLimit 3 uIn V₀ F₀.scalar φ₀ →

    ∃ δ > 0, ∀ ε ∈ Ioo 0 δ,
    let t := uEps ε
    let x := vCurveEps c Λ ε uIn
    let a := phiCenterLog (cEps c ε)
    ∃ (K : ℝ → ℝ) (XL : ℝ → ℝ × ℝ × ℝ),
      IsIncrDiffeoOn 4 K (Function.invFunOn K (Icc (b0VGamma n t) V₀))
        (Icc (b0VGamma n t) V₀) (Icc t (K V₀)) ∧
      ∃ d : BackwardDevelopment 3 Λ (kM uIn t (K V₀)) (dataM uIn t (K V₀)) centerLine a
        (fun p => Real.exp (mixedDatum t a XL p).2.1)
        (fun p => (mixedDatum t a XL p).1)
        (fun p => (mixedDatum t a XL p).2.2),
      IsMaximalBackwardDevelopment d ∧ d.domain = kM uIn t (K V₀) ∧
      (∀ V ∈ Icc (b0VGamma n t) V₀,
        d.radius (t,K V) = r₀ (t,V) ∧ d.scalar (t,K V) = (1-ε)*φ₀ (t,V)) ∧
      let J := Icc 0 (d.radius (uIn,x))
      let Jf := Icc 0 (d.radius (uIn,K V₀))
      let J₀ := Icc 0 (r₀ (uIn,V₀))
      let f := coneDatum uIn uIn (K V₀) d.radius d.scalar
      let f₀ := coneDatum uIn (b0VGamma n uIn) V₀ r₀ φ₀
      0 < d.radius (uIn,x) ∧ d.radius (uIn,x) < r₀ (uIn,0) ∧
      (fun v => d.radius (uIn,v)) '' Icc uIn x = J ∧
      ContDiffOn ℝ 2 f Jf ∧ ContDiffOn ℝ 2 f₀ J₀ ∧
      EqOn f (fun ρ => d.scalar (uIn,Function.invFunOn
        (fun v => 2*d.radius (uIn,v)) (Icc uIn (K V₀)) (2*ρ))) Jf ∧
      ∀ j ≤ 2, ∀ ρ ∈ J, |iteratedDerivWithin j f Jf ρ -
        iteratedDerivWithin j f₀ J₀ ρ| ≤ C*ε := by
  obtain ⟨U,hU,Vstar,hVstar,H⟩ :=
    mainNoncollapsingProposition_integralFullWidth hn hΛ hη hη₁ A hA C_H hCH
  obtain ⟨UR,hUR,eR,heR,HR⟩ :=
    mainNoncollapsingProposition_regionIIncomingConeComparison hn hΛ
  obtain ⟨US,hUS,eS,heS,heS₁,HS⟩ := RrChainD.strip2G_sourceSeamBetween n hn hΛ
  let U' := min U (min UR (min US (1/2)))
  refine ⟨U',lt_min hU (lt_min hUR (lt_min hUS (by norm_num))),Vstar,hVstar,?_⟩
  intro uIn hu
  have huAbs : |uIn| ≤ U' := by
    rw [abs_of_neg hu.2]
    exact neg_le.mp hu.1
  have huU : uIn ∈ Ico (-U) 0 := ⟨(neg_le_neg (min_le_left _ _)).trans hu.1,hu.2⟩
  have huR : uIn ∈ Ico (-UR) 0 :=
    ⟨(neg_le_neg ((min_le_right _ _).trans (min_le_left _ _))).trans hu.1,hu.2⟩
  have huS : |uIn| ≤ US := huAbs.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have huHalf : |uIn| ≤ 1/2 := huAbs.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  have heIn : 0 < eps1 uIn := by
    unfold eps1
    apply one_div_pos.mpr
    apply Real.logb_pos (by norm_num)
    rw [lt_div_iff₀ (abs_pos.mpr hu.2.ne),one_mul]
    exact huHalf.trans_lt (by norm_num)
  obtain ⟨C,hC,hCompare⟩ := HR uIn huR
  refine ⟨C,hC,?_⟩
  intro V₀ hV Ω₀ r₀ φ₀ hBG hExt c hCurve Bg Fam hΩ hr hφ
  obtain ⟨e,he,hMember⟩ := H uIn huU V₀ hV Ω₀ r₀ φ₀ hBG hExt hCurve Bg Fam hΩ hr hφ
  refine ⟨min e (min eS (min eR (eps1 uIn))),lt_min he (lt_min heS (lt_min heR heIn)),?_⟩
  intro ε hε t x a
  let s := vCurveEps c Λ ε t
  have hεw : ε ∈ Ioo 0 e := ⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩
  have hεR : ε ∈ Ioo 0 (min eR (eps1 uIn)) :=
    ⟨hε.1,hε.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hεS : ε ≤ eS := hε.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨hat,ht,_,hlo,hhi,hw,K,_,_,XL,_,hK,d,hMax,hDom,hTop,_,hSol,hLow,hUp,_⟩ :=
    hMember ε hεw
  obtain ⟨hF,hL,hSolL,hCentre,hSlope,hTrace,_,_,_⟩ := hLow
  obtain ⟨hχ,_,hP,_,_⟩ := hUp
  obtain ⟨hts,_,_,_,hNeg⟩ := HS uIn hu.2 huS ε hε.1 hεS hat
  let Vneg := b0Vchart n s
  have hVneg : Vneg < V₀ :=
    (hNeg.trans (b0Vchart_neg (b0vC_neg n hΛ ht))).trans hV.1
  have hKneg : K Vneg = s := by
    have h := hF (show s ∈ Icc uIn s from ⟨(hat.trans hts).le,le_rfl⟩)
    change (if s ≤ t then s else K Vneg) = s at h
    have hsnt : ¬ s ≤ t := hts.not_ge
    exact (ite_eq_right hsnt).symm.trans h
  change IsIncrDiffeoOn 4 _ _ _ (Icc (K Vneg) (K V₀)) at hχ
  rw [hKneg] at hχ
  have hχlo := (congrArg K (hw.leftInvOn ⟨le_rfl,hVneg.le⟩)).trans hKneg
  have hχhi := congrArg K (hw.leftInvOn ⟨hVneg.le,le_rfl⟩)
  change _ = kM uIn t s at hL
  rw [hL] at hSolL hCentre hSlope
  obtain ⟨hR,hBelow,hImage,_,hReg₀,hRows⟩ :=
    hCompare V₀ hV.1 Ω₀ r₀ φ₀ hBG hExt ε hεR d.lapse d.radius d.scalar
      hSolL hCentre hSlope hTrace
  have hNative := hDom ▸ hSol
  have hFullSlope : ∀ p ∈ d.domain, 0 < partialV d.domain d.radius p :=
    hDom.symm ▸ (mainNoncollapsingProposition_bondiChartOnFullWidth hat hts
      (hlo.trans hhi) hχ hχlo hχhi hNative hSlope (fun p hp => (hP p hp).2.2)).2.1
  have hsX : s ≤ K V₀ := (hχ.mapsTo ⟨hlo.le.trans hhi.le,le_rfl⟩).1.trans
    (hχ.mapsTo ⟨hlo.le.trans hhi.le,le_rfl⟩).2
  have hRays : MapsTo (fun v => (uIn,v)) (Icc uIn (K V₀)) d.domain :=
    fun _ hv => hDom.symm ▸ ⟨le_rfl,hat.le,hv.1,hv.2⟩
  have hRaysSmall := hRays.mono_left (Icc_subset_Icc_right hsX)
  have hZero : d.radius (uIn,uIn) = 0 :=
    (d.centre (uIn,uIn) ⟨hRays ⟨le_rfl,(hat.trans hts).le.trans hsX⟩,rfl⟩).1
  have hRreg := d.solution.2.2.2.1.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)
  have hPreg := d.solution.2.2.2.2.1.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  obtain ⟨hMono,hBijFull,hReg,_⟩ := incomingConeBondiJetIdentities ((hat.trans hts).trans_le hsX)
    d.solution.2.1 hRays hRreg hPreg (fun v hv => hFullSlope (uIn,v) (hRays hv))
  obtain ⟨_,hBij,_,_⟩ := incomingConeBondiJetIdentities (hat.trans hts) d.solution.2.1
    hRaysSmall hRreg hPreg (fun v hv => hFullSlope (uIn,v) (hRaysSmall hv))
  simp only [hZero] at hReg hBij hBijFull
  have hxSol : x ∈ Icc uIn s := by
    have hxMap := hImage.symm ▸ (show d.radius (uIn,x) ∈ Icc 0 (d.radius (uIn,x)) from
      ⟨hR.le,le_rfl⟩)
    have hce : cEps c ε ≠ 0 := by
      exact mul_ne_zero (by linarith only [hεS,heS₁]) (b0Par_c_pos n hn).ne'
    have hxS : x ≤ s :=
      (RrChainC.rr64bW_curveStrictMono hΛ hce).monotoneOn
        (hat.le.trans ht.le) ht.le hat.le
    obtain ⟨v,hv,_⟩ := hxMap
    exact ⟨hv.1.trans hv.2,hxS⟩
  have hSmallEnd := hMono.monotoneOn (Icc_subset_Icc_right hsX hxSol)
    ⟨(hat.trans hts).le.trans hsX,le_rfl⟩ (hxSol.2.trans hsX)
  have hPatchEnd := hMono.monotoneOn (Icc_subset_Icc_right hsX hxSol)
    ⟨(hat.trans hts).le,hsX⟩ hxSol.2
  have hSame : EqOn (coneDatum uIn uIn s d.radius d.scalar)
      (coneDatum uIn uIn (K V₀) d.radius d.scalar) (Icc 0 (d.radius (uIn,x))) := by
    intro ρ hρ
    have hρ' : ρ ∈ Icc 0 (d.radius (uIn,s)) := ⟨hρ.1,hρ.2.trans hPatchEnd⟩
    obtain ⟨v,hv,hvρ⟩ := hBij.surjOn hρ'
    change d.radius (uIn,v) = ρ at hvρ
    have hInv := hBij.injOn.leftInvOn_invFunOn hv
    have hInv' := hMono.injOn.leftInvOn_invFunOn (Icc_subset_Icc_right hsX hv)
    change Function.invFunOn (fun v => d.radius (uIn,v)) (Icc uIn s)
      (d.radius (uIn,v)) = v at hInv
    change Function.invFunOn (fun v => d.radius (uIn,v)) (Icc uIn (K V₀))
      (d.radius (uIn,v)) = v at hInv'
    rw [hvρ] at hInv hInv'
    simp only [coneDatum,hInv,hInv']
  refine ⟨K,XL,hK,d,hMax,hDom,(fun V hV => ⟨(hTop V hV).1,(hTop V hV).2.2⟩),
    hR,hBelow,hImage,hReg,hReg₀,bn11_radialDatum_eqOn_of_nestedCones
      (φ := fun v => d.scalar (uIn,v)) le_rfl hBijFull hMono,?_⟩
  intro j hj ρ hρ
  rw [← mainNoncollapsing_convergenceOnCIn_derivativeRestrict hR hSmallEnd hReg hj hρ,
    ← iteratedDerivWithin_congr hSame hρ]
  exact hRows j hj ρ hρ

end CriticalCollapse.NonColl

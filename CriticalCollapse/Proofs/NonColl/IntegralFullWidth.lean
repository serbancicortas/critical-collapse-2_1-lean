module

public import CriticalCollapse.Proofs.BnChainA.PrescribedIntegralWhole
public import CriticalCollapse.Proofs.NonColl.PhysicalInterfaceJets
public import CriticalCollapse.Proofs.NonColl.PhysicalLowerCharts
public import CriticalCollapse.Proofs.RrChainB.I2MixedCentre
public import CriticalCollapse.Proofs.NonColl.WholeConeRegionGeometry

@[expose] public section

namespace CriticalCollapse.NonColl

open Set B0 B0x287 BnChainA BnChainB DoubleNull Elem GammaCe Gcc258 Geom LocRi191 NCData
  P51x289 RiiX2 RrChainB RrChainD

/-- Graph node P:main-noncollapsing-proposition#existence-single-solution
(BNASM-CLOSE §6.1). The entire BNASM-B2 conclusion supplies one normalized
maximal development and its exterior in the integral chart through old V₀.
The four physical regions fill that development, and its within-domain jets
agree across both strip interfaces. -/
theorem mainNoncollapsingProposition_integralFullWidth_of_inputs
    {n : ℕ} {Λ η : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0)
    (hη : 0 < η) (hη₁ : η ≤ 1/(4*(n : ℝ)))
    (A : ℝ) (hA : 0 < A) (C_H : ℝ) (hCH : 1 ≤ C_H)
    (hBNASMB2 : type_of% (bnasmB2_prescribed_integral hn hΛ hη hη₁ A hA C_H hCH)) :
    ∃ U > 0, ∃ Vstar > 0,
    ∀ uIn ∈ Ico (-U) (0:ℝ), ∀ V₀ ∈ Ioc (0:ℝ) Vstar,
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
    let a := phiCenterLog (cEps c ε)
    let Vneg := b0Vchart n (vCurveEps c Λ ε t)
    let old := Icc Vneg V₀
    let γ := fun V => Ω₀ (t,V) / derivWithin (fun x => r₀ (t,x)) old V
    let w := fun V => ∫ x in (0 : ℝ)..V, (2*|t|^(c^2)/γ x)^(ε*(2-ε))
    let inv := Function.invFunOn w old
    uIn < t ∧ t < 0 ∧ w 0 = 0 ∧
    w Vneg < 0 ∧ 0 < w V₀ ∧ IsIncrDiffeoOn 4 w inv old (Icc (w Vneg) (w V₀)) ∧
    ∃ (K J G : ℝ → ℝ) (XL : ℝ → ℝ × ℝ × ℝ),
      (∀ x, HasDerivAt K (J x) x ∧ 0 < J x) ∧
      IsIncrDiffeoOn 4 K (Function.invFunOn K (Icc (b0VGamma n t) V₀))
        (Icc (b0VGamma n t) V₀) (Icc t (K V₀)) ∧
      ∃ d : BackwardDevelopment 3 Λ (kM uIn t (K V₀)) (dataM uIn t (K V₀)) centerLine a
        (fun p => Real.exp (mixedDatum t a XL p).2.1)
        (fun p => (mixedDatum t a XL p).1)
        (fun p => (mixedDatum t a XL p).2.2),
      IsMaximalBackwardDevelopment d ∧ d.domain = kM uIn t (K V₀) ∧
      (∀ V ∈ Icc (b0VGamma n t) V₀,
        d.radius (t,K V) = r₀ (t,V) ∧ d.lapse (t,K V)*J V = G V ∧
        d.scalar (t,K V) = (1-ε)*φ₀ (t,V)) ∧
      let F := fun v : ℝ => if v ≤ t then v else K (b0Vchart n v)
      let cut := vCurveEps c Λ ε t
      let L := (fun p : ℝ × ℝ => (p.1,F p.2)) ''
        (regionIIEps uIn t c Λ ε ∩ {p | p.2 ≤ cut})
      let M := (fun p : ℝ × ℝ => (p.1,F p.2)) ''
        (regionIIEps uIn t c Λ ε ∩ {p | cut ≤ p.2})
      let R := (fun p : ℝ × ℝ => (p.1,K p.2)) '' regionExtEps uIn t V₀
      d.domain = (fun p : ℝ × ℝ => (p.1,F p.2)) '' regionIEps uIn t c Λ ε ∪ L ∪ M ∪ R ∧
      IsDoubleNullSolution 3 Λ d.domain d.lapse d.radius d.scalar ∧
      (let S := regionIIEps uIn t c Λ ε ∩ {p | p.2 ≤ cut}
       let D₁ := regionIEps uIn t c Λ ε ∪ S
       let m := 1/(2*(1-(cEps c ε)^2))
       let P := l94VChart m
       let Pi := inverseVChart m
       let T := (fun p : ℝ × ℝ => (p.1,P p.2)) '' S
       let ΩV := fun p : ℝ × ℝ => d.lapse (p.1,Pi p.2) * derivWithin Pi (Iio 0) p.2
       let rV := fun p : ℝ × ℝ => d.radius (p.1,Pi p.2)
       let φV := fun p : ℝ × ℝ => d.scalar (p.1,Pi p.2)
       EqOn F id (Icc uIn cut) ∧
       D₁ = kM uIn t cut ∧ IsDoubleNullSolution 3 Λ D₁ d.lapse d.radius d.scalar ∧
       HasCenterData D₁ a d.lapse d.radius d.scalar ∧
       (∀ p ∈ D₁, 0 < partialV D₁ d.radius p) ∧
       (∀ v ∈ Icc t cut, d.radius (t,v) = r₀ (t,b0Vchart n v) ∧
         d.scalar (t,v) = (1-ε)*φ₀ (t,b0Vchart n v)) ∧
       IsDoubleNullSolution 3 Λ T ΩV rV φV ∧
       (∀ p ∈ S, ΩV (p.1,P p.2) = 2*m*|P p.2|^(2*m-1)*d.lapse p ∧
         rV (p.1,P p.2) = d.radius p ∧ φV (p.1,P p.2) = d.scalar p) ∧
       ∀ p ∈ T, 0 < rV p ∧ 0 < partialV T rV p) ∧
      (let Jw := Icc (w Vneg) (w V₀)
       let Q := kR uIn t (w Vneg) (w V₀)
       let χ := K ∘ inv
       let r := paperChartField χ d.radius
       IsIncrDiffeoOn 4 χ (w ∘ Function.invFunOn K (Icc (b0VGamma n t) V₀))
         Jw (Icc (K Vneg) (K V₀)) ∧
       IsDoubleNullSolution 3 Λ Q (paperChartLapse Jw χ d.lapse) r
         (paperChartField χ d.scalar) ∧
       (∀ p ∈ Q, (p.1,χ p.2) ∈ d.domain ∧ 0 < r p ∧ 0 < partialV Q r p) ∧
       (∀ u ∈ Icc uIn t,
         paperChartLapse Jw χ d.lapse (u,w Vneg) * derivWithin w old Vneg =
           outgoingJacobian n Vneg * d.lapse (u,cut) ∧
         r (u,w Vneg) = d.radius (u,cut) ∧
         paperChartField χ d.scalar (u,w Vneg) = d.scalar (u,cut)) ∧
       ∀ V ∈ old,
         paperChartLapse Jw χ d.lapse (t,w V) = |t|^(-ε*c^2*(2-ε))*Ω₀ (t,V) ∧
         r (t,w V) = r₀ (t,V) ∧ paperChartField χ d.scalar (t,w V) = (1-ε)*φ₀ (t,V)) ∧
      (∀ i j, i+j ≤ 3 → ∀ u ∈ Icc uIn t,
        ((partialU L)^[i] ((partialV L)^[j] d.lapse)) (u,F cut) =
          ((partialU M)^[i] ((partialV M)^[j] d.lapse)) (u,F cut) ∧
        ((partialU M)^[i] ((partialV M)^[j] d.lapse)) (u,K 0) =
          ((partialU R)^[i] ((partialV R)^[j] d.lapse)) (u,K 0)) ∧
      (∀ i j, i+j ≤ 4 → ∀ u ∈ Icc uIn t,
        ((partialU L)^[i] ((partialV L)^[j] d.radius)) (u,F cut) =
          ((partialU M)^[i] ((partialV M)^[j] d.radius)) (u,F cut) ∧
        ((partialU M)^[i] ((partialV M)^[j] d.radius)) (u,K 0) =
          ((partialU R)^[i] ((partialV R)^[j] d.radius)) (u,K 0)) ∧
      (∀ i j, i+j ≤ 3 → ∀ u ∈ Icc uIn t,
        ((partialU L)^[i] ((partialV L)^[j] d.scalar)) (u,F cut) =
          ((partialU M)^[i] ((partialV M)^[j] d.scalar)) (u,F cut) ∧
        ((partialU M)^[i] ((partialV M)^[j] d.scalar)) (u,K 0) =
          ((partialU R)^[i] ((partialV R)^[j] d.scalar)) (u,K 0)) := by
  obtain ⟨U,hU,Vstar,hVstar,_,_,hWidth⟩ := hBNASMB2
  obtain ⟨US,hUS,eS,heS,heS16,hSeam⟩ := strip2G_sourceSeamBetween n hn hΛ
  let c := b0c n
  let C := (curveCoeffEps c Λ 0)^(-(1/(c^2+1)))
  have hC : 0 < C := by
    have hAbs : 0 < |Λ| := abs_pos.mpr hΛ.ne
    dsimp [C,curveCoeffEps]
    positivity
  refine ⟨min U (min US (C/2)),lt_min hU (lt_min hUS (by positivity)),Vstar,hVstar,?_⟩
  intro uIn hu V₀ hV Ω₀ r₀ φ₀ hBG hExt c' hData B F₀ hΩlim hRlim hφlim
  have huU : uIn ∈ Ico (-U) 0 := ⟨(neg_le_neg (min_le_left _ _)).trans hu.1,hu.2⟩
  have habs : |uIn| < C := by
    rw [abs_of_neg hu.2]
    have hle := (neg_le.mp hu.1).trans ((min_le_right U (min US (C/2))).trans (min_le_right US (C/2)))
    linarith only [hle,hC]
  obtain ⟨e,hE,H⟩ := hWidth uIn huU V₀ hV Ω₀ r₀ φ₀ hBG hExt hData B F₀ hΩlim hRlim hφlim
  obtain ⟨e',hE',hGeom⟩ := exists_smallEps_orderCutoff hΛ (b0Par_c_pos n hn).ne' habs
  refine ⟨min e (min e' eS),lt_min hE (lt_min hE' heS),?_⟩
  intro ε hε t a Vneg old γ w inv
  obtain ⟨hut,hLV,hVneg,hwNeg,hwPos,_,hwChart,K,J,O,G,XL,d,hMax,hJ,hK,hChart,hMixed,hTrace,
    _,_,_,_,_,hDom,_,cPos,hcPos,hRadius,_⟩ :=
    H ε ⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩
  change IsIncrDiffeoOn 4 w inv old (Icc (w Vneg) (w V₀)) at hwChart
  change EqOn K (inverseOutgoingChart n) (Icc (b0Vchart n t) (b0VC n Λ t)) at hK
  have heCut := hε.2.trans_le ((min_le_right e (min e' eS)).trans (min_le_right e' eS))
  have hε₁ : ε < 1 := heCut.trans_le (heS16.trans (by norm_num))
  obtain ⟨_,hSmall⟩ := hGeom ε hε.1 (hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have ht := uEps_neg hε.1
  have hce : cEps c ε ≠ 0 := mul_ne_zero (sub_pos.mpr hε₁).ne' (b0Par_c_pos n hn).ne'
  have hn₁ : 1 ≤ n := by omega
  have huS : |uIn| ≤ US := by
    rw [abs_of_neg hu.2]
    exact (neg_le.mp hu.1).trans ((min_le_right U (min US (C/2))).trans (min_le_left US (C/2)))
  obtain ⟨htCut,hCutB,hBneg,hLS,hSC⟩ := hSeam uIn hu.2 huS ε hε.1 heCut.le hut
  have hLC : b0Vchart n t < b0VC n Λ t := hLS.trans hSC
  have hKt : K (b0Vchart n t) = t :=
    (hK ⟨le_rfl,hLC.le⟩).trans (bnc01_power_inverse hn₁ ht)
  have hRegion := mainNoncollapsingProposition_wholeConeRegionGeometry hn₁ hut.le ht hV.1.le
    hΛ hce hSmall hChart.contDiffOn.continuousOn hChart.strictMonoOn.monotoneOn hKt
  have hSol : IsDoubleNullSolution 3 Λ (kM uIn t (K V₀)) d.lapse d.radius d.scalar :=
    Eq.mp (congrArg (fun S : Set (ℝ × ℝ) => IsDoubleNullSolution 3 Λ S d.lapse d.radius d.scalar)
      hDom) d.solution
  have hVmem : Vneg ∈ Icc (b0VGamma n t) V₀ := ⟨hLV.le,hVneg.le.trans hV.1.le⟩
  have hTopmem : V₀ ∈ Icc (b0VGamma n t) V₀ := ⟨hVmem.1.trans hVmem.2,le_rfl⟩
  let cut := vCurveEps c Λ ε t
  have hCutNeg : cut < 0 := vCurveEps_neg c Λ ε t hΛ hce ht
  have hKeq (v : ℝ) (hv : v ∈ Icc t cut) : K (b0Vchart n v) = v := by
    have hvneg := hv.2.trans_lt hCutNeg
    have hvL := (b0Vchart_le_iff hn₁ ht hvneg).2 hv.1
    have hvU : b0Vchart n v ≤ Vneg := (b0Vchart_le_iff hn₁ hvneg hCutNeg).2 hv.2
    exact (hK ⟨hvL,hvU.trans hSC.le⟩).trans (bnc01_power_inverse hn₁ hvneg)
  have hCutEq : K Vneg = cut := hKeq cut ⟨htCut.le,le_rfl⟩
  have hLowerCover : kM uIn t cut ⊆ d.domain := by
    rw [hDom]
    intro p hp
    exact ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans (hCutEq ▸ (hChart.mapsTo hVmem).2)⟩
  obtain ⟨_,_,hData⟩ := hMixed
  have hCentre := rr63Dc2I2_mixedFullCentre hΛ ht hData d hMax
  have hSubCrit : (cEps c ε)^2 < 1 := by
    change ((1-ε)*c)^2 < 1
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_right (show (1-ε)^2 ≤ 1 by nlinarith [hε.1,hε₁])
      (sq_nonneg c)).trans_lt (by simpa [c] using (b0Par_c_sq_mem n hn).1.2)
  have hLower := mainNoncollapsingProposition_physicalLowerCharts hut ht hΛ hce hSubCrit
    hSmall d.solution hCentre hLowerCover (fun p hp => hcPos.trans_le (hRadius p hp).1)
  have hS : (regionIIEps uIn t c Λ ε ∩ {p | p.2 ≤ cut}) =
      {p : ℝ × ℝ | p.1 ∈ Icc uIn t ∧ p.2 ∈ Icc (vCurveEps c Λ ε p.1) cut} := by
    ext p
    constructor
    · intro hp
      exact ⟨⟨hp.1.1,hp.1.2.1⟩,hp.1.2.2.1,hp.2⟩
    · intro hp
      exact ⟨⟨hp.1.1,hp.1.2,hp.2.1,hp.2.2.trans hCutNeg.le⟩,hp.2.2⟩
  have hNarrow := (bnasm_native_chart_restrict hChart hVmem hTopmem (hVneg.trans hV.1)).1
  let χ := K ∘ inv
  have hIntegral := bnc01_diffeomorphism_comp hwChart.symm hNarrow
  have hχlo : χ (w Vneg) = K Vneg :=
    congrArg K (hwChart.leftInvOn ⟨le_rfl,hVmem.2⟩)
  have hχhi : χ (w V₀) = K V₀ :=
    congrArg K (hwChart.leftInvOn ⟨hVmem.2,le_rfl⟩)
  have hχv : t < χ (w Vneg) := by
    rw [hχlo,← hKt]
    exact hChart.strictMonoOn ⟨le_rfl,hTopmem.1⟩ hVmem hLV
  have hTop : (uIn,χ (w V₀)) ∈ d.domain := by
    rw [hχhi,hDom]
    exact ⟨le_rfl,hut.le,hut.le.trans (hChart.mapsTo hTopmem).1,le_rfl⟩
  have hWidth : w Vneg < w V₀ := hwNeg.trans hwPos
  have hRectChart : IsIncrDiffeoOn 4 χ (w ∘ Function.invFunOn K (Icc (b0VGamma n t) V₀))
      (Icc (w Vneg) (w V₀)) (Icc (χ (w Vneg)) (χ (w V₀))) := by
    rw [hχlo,hχhi]
    exact hIntegral
  obtain ⟨hRect,hCovered,hPartials⟩ :=
    bnasm_native_contained_rectangle d hWidth hRectChart hut hχv hTop
  have hχValue (V : ℝ) (hV : V ∈ old) : χ (w V) = K V :=
    congrArg K (hwChart.leftInvOn hV)
  have hχDeriv (V : ℝ) (hV : V ∈ old) :
      derivWithin χ (Icc (w Vneg) (w V₀)) (w V) = J V * (derivWithin w old V)⁻¹ := by
    have hInv : HasDerivWithinAt inv (derivWithin inv (Icc (w Vneg) (w V₀)) (w V))
        (Icc (w Vneg) (w V₀)) (w V) :=
      hwChart.symm.hasDerivWithinAt (by norm_num) (hwChart.mapsTo hV)
    rw [hwChart.derivWithin_inv_eq (by norm_num) (hwChart.mapsTo hV),
      hwChart.leftInvOn hV] at hInv
    have hOuter : HasDerivAt K (J V) (inv (w V)) := by
      rw [hwChart.leftInvOn hV]
      exact (hJ V).1
    exact (hOuter.comp_hasDerivWithinAt (w V) hInv).derivWithin
      (uniqueDiffOn_Icc hWidth _ (hwChart.mapsTo hV))
  refine ⟨hut,ht,by simp [w],hwNeg,hwPos,hwChart,K,J,G,XL,hJ,hChart,d,hMax,hDom,hTrace,
    hDom.trans hRegion,d.solution,?_,⟨hIntegral,hRect,?_,?_,?_⟩,
    mainNoncollapsingProposition_wholeConeInterfaceJets hn₁ hut ht hV.1 hΛ hce hSmall hLC hJ hK hSol.2.2.1,
    mainNoncollapsingProposition_wholeConeInterfaceJets hn₁ hut ht hV.1 hΛ hce hSmall hLC hJ hK hSol.2.2.2.1,
    mainNoncollapsingProposition_wholeConeInterfaceJets hn₁ hut ht hV.1 hΛ hce hSmall hLC hJ hK hSol.2.2.2.2.1⟩
  · rw [hS]
    obtain ⟨hD₁,hSol₁,hCentre₁,hSlope₁,hPower,hPowerTrace,hPowerSlope⟩ := hLower
    refine ⟨?_,hD₁,hSol₁,hCentre₁,hSlope₁,?_,hPower,hPowerTrace,hPowerSlope⟩
    · intro v hv
      change (if v ≤ t then v else K (b0Vchart n v)) = v
      split
      · rfl
      · rename_i h
        exact hKeq v ⟨le_of_not_ge h,hv.2⟩
    · intro v hv
      have hv0 := hv.2.trans_lt hCutNeg
      have hmem : b0Vchart n v ∈ Icc (b0VGamma n t) V₀ :=
        ⟨(b0Vchart_le_iff hn₁ ht hv0).2 hv.1,(b0Vchart_neg hv0).le.trans hV.1.le⟩
      have h := hTrace (b0Vchart n v) hmem
      rw [hKeq v hv] at h
      exact ⟨h.1,h.2.2⟩
  · intro p hp
    have hPos := hCovered p hp
    refine ⟨hPos.1,hPos.2,?_⟩
    rw [(hPartials p hp).2]
    exact mul_pos (hRectChart.derivWithin_pos (by norm_num) hp.2)
      (hcPos.trans_le (hRadius _ hPos.1).1)
  · intro u _
    have hmem : Vneg ∈ old := ⟨le_rfl,hVmem.2⟩
    have hDerivK : J Vneg = outgoingJacobian n Vneg := by
      let I := Icc (b0Vchart n t) (b0VC n Λ t)
      have hV : Vneg ∈ I := ⟨hLV.le,hSC.le⟩
      have hUni := uniqueDiffOn_Icc hLC Vneg hV
      rw [← (hJ Vneg).1.hasDerivWithinAt.derivWithin hUni,
        derivWithin_congr hK (hK hV),
        (inverseOutgoingChart_hasDerivAt n Vneg).hasDerivWithinAt.derivWithin hUni]
    have hInvDeriv := inv_mul_cancel₀ (hwChart.derivWithin_pos (by norm_num) hmem).ne'
    have hχcut : χ (w Vneg) = cut := hχlo.trans hCutEq
    refine ⟨?_,?_,?_⟩
    · change d.lapse (u,χ (w Vneg)) * derivWithin χ (Icc (w Vneg) (w V₀)) (w Vneg) *
        derivWithin w old Vneg = _
      rw [hχcut,hχDeriv Vneg hmem,hDerivK,mul_assoc,mul_assoc,hInvDeriv,mul_one,mul_comm]
    · change d.radius (u,χ (w Vneg)) = _
      rw [hχcut]
    · change d.scalar (u,χ (w Vneg)) = _
      rw [hχcut]
  · obtain ⟨_,_,D,E,hEO,hER,hETrace⟩ :=
      bnasm_prescribed_cone_closure hn hΛ hut htCut hCutB hBneg hV.1 hBG hExt hJ hK hChart d
        (fun V hV => ⟨(hTrace V hV).1,(hTrace V hV).2.2⟩)
    have hNorm := bnasm_full_integral_outgoing_lapse (n := n) hVneg hV.1 E
    dsimp only at hNorm
    rw [hEO,hER] at hNorm
    intro V hV'
    have hVold : V ∈ Icc (b0VGamma n t) V₀ := ⟨hLV.le.trans hV'.1,hV'.2⟩
    have hMatch := (hNorm V hV').2
    change E.OmegaEpsSq (t,V) / derivWithin w old V = _ at hMatch
    rw [hETrace V hV',div_eq_mul_inv] at hMatch
    refine ⟨?_,?_,?_⟩
    · change d.lapse (t,χ (w V)) * derivWithin χ (Icc (w Vneg) (w V₀)) (w V) = _
      rw [hχValue V hV',hχDeriv V hV',← mul_assoc]
      exact hMatch
    · change d.radius (t,χ (w V)) = _
      rw [hχValue V hV']
      exact (hTrace V hVold).1
    · change d.scalar (t,χ (w V)) = _
      rw [hχValue V hV']
      exact (hTrace V hVold).2.2

end CriticalCollapse.NonColl

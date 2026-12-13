module

public import CriticalCollapse.Proofs.RrChainD.StandingWholeConeMixed
public import CriticalCollapse.Proofs.RrChainD.PrescribedConeCarriers
public import CriticalCollapse.Proofs.RrChainD.PrescribedMixedEstimates
public import CriticalCollapse.Proofs.RrChainD.MixedChartTransfer
public import CriticalCollapse.Proofs.BnChainA.IncomingStripRadius
public import CriticalCollapse.Proofs.BnChainA.LapseRescaling

@[expose] public section

namespace CriticalCollapse.RrChainD
open Set B0 B0x287 BnChainA DoubleNull Elem Eps290 GammaCe Gcc258 Geom LocRi191 NCData
  Rrx294 RrChainA RrChainC
open scoped ContDiff

/-- The prescribed STRIP2-G/J development also supplies the width and
absolute incoming radius data used to build its natural-width exterior
by the radius wave equation. The strip data and the incoming rows are
calculated on the same integral chart and the same maximal development. -/
theorem strip2GJ_prescribedSource_with_exterior_size_data {n : ℕ} {Λ eta : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0)
    (heta : 0 < eta) (heta1 : eta ≤ 1/(4*(n : ℝ))) (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, U ≤ 1 ∧ ∃ epsB > 0, epsB ≤ 1/16 ∧
    ∃ CG ≥ (1 : ℝ), ∃ CJ ≥ (1 : ℝ), ∃ CK > 0, ∃ CN > 0, ∃ Bwidth ≥ (0 : ℝ),
    ∀ uIn ∈ Ico (-U) 0, ∀ V₀ ∈ Ioc (0 : ℝ) 1, ∀ Ω₀ r₀ φ₀ : ℝ × ℝ → ℝ,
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
    ∀ eps : ℝ, 0 < eps → eps ≤ epsB → eps < eps1 uIn →
    let t := uEps eps
    let v := epsilonSeam c Λ eps
    let V := epsilonVSeam n c Λ eps
    let L := b0VGamma n t
    let a := phiCenterLog (cEps c eps)
    ∃ K J O G : ℝ → ℝ, ∃ XL : ℝ → ℝ × ℝ × ℝ,
    let X := K V₀
    ∃ d : BackwardDevelopment 3 Λ (kM uIn t X) (dataM uIn t X) centerLine a
      (fun p => Real.exp (mixedDatum t a XL p).2.1)
      (fun p => (mixedDatum t a XL p).1) (fun p => (mixedDatum t a XL p).2.2),
    IsMaximalBackwardDevelopment d ∧
    (∀ V, HasDerivAt K (J V) V ∧ 0 < J V) ∧
    EqOn K (GammaCe.inverseOutgoingChart n) (Icc L (b0VC n Λ t)) ∧
    IsIncrDiffeoOn 4 K (Function.invFunOn K (Icc L V₀)) (Icc L V₀) (Icc t X) ∧
    (∃ η > 0, MixedData 3 Λ uIn t X η a XL d.lapse d.radius d.scalar) ∧
    (∀ V ∈ Icc L V₀,
      d.radius (t,K V) = r₀ (t,V) ∧ d.lapse (t,K V)*J V = G V ∧
      d.scalar (t,K V) = (1-eps)*φ₀ (t,V)) ∧
    (∀ V ∈ Ico L 0,
      G V = 2*(n:ℝ)*|V|^((2*n-1:ℕ):ℝ)*O (GammaCe.inverseOutgoingChart n V)) ∧
    ContDiffOn ℝ ∞ O (Ico t 0) ∧ (∀ x ∈ Ico t 0, 0 < O x) ∧ O t = 1 ∧
    (∀ x ∈ Ico t 0, HasDerivWithinAt (fun s => Real.log (O s))
      (interiorLapseCoefficient t eps (fun s => r₀ (t,b0Vchart n s))
        (fun s => φ₀ (t,b0Vchart n s)) x) (Ico t 0) x) ∧
    ∃ D : NonCollapsingInteriorData t eps Λ,
    ∃ E : NonCollapsingExteriorData D v V V₀,
    E.domain = b0P n uIn V₀ ∧ E.OmegaSq = Ω₀ ∧ E.radius = r₀ ∧ E.phi = φ₀ ∧
    let map := fun p : ℝ × ℝ => (p.1,K p.2)
    let Ω := fun p : ℝ × ℝ => d.lapse (map p)*derivWithin K (Icc V 0) p.2
    let R := d.radius ∘ map
    let P := d.scalar ∘ map
    let vE := V
    let a0 := c^2
    let m := (n : ℝ)
    let T := |uEps eps|
    let γ := fun x => E.OmegaSq (uEps eps,x)/partialV E.domain E.radius (uEps eps,x)
    let w := tildeV eps a0 T γ
    let wE := w vE
    let fi := Function.invFunOn w (Icc vE 0)
    let Dw := strip2 uIn (uEps eps) wE
    let Ωw := fun p : ℝ × ℝ => Ω (p.1,fi p.2)*
      Real.exp (-coneLogJacobian E a0 (fi p.2))
    let rw := fun p : ℝ × ℝ => R (p.1,fi p.2)
    let φw := fun p : ℝ × ℝ => P (p.1,fi p.2)
    let Lw := fun p => Real.log (Ωw p)
    strip2 uIn t V ⊆ map ⁻¹' d.domain ∧
    IsDoubleNullSolution 3 Λ Dw Ωw rw φw ∧
    (∀ z ∈ Icc wE 0,
      φw (t,z) = (1-eps)*φ₀ (t,fi z) ∧
      Real.log (Ωw (t,z)) =
        -eps*a0*(2-eps)*Real.log T+Real.log (Ω₀ (t,fi z)) ∧
      rw (t,z) = r₀ (t,fi z)) ∧
    (ContDiffOn ℝ 3 φw (Dw) ∧
      ContDiffOn ℝ 3 Lw (Dw) ∧
      ContDiffOn ℝ 4 rw (Dw) ∧
      ∀ p ∈ Dw,
        CG⁻¹*(|p.1|^(a0+2)+|p.2|^(2*m-1)) ≤ partialV (Dw) rw p ∧
        partialV (Dw) rw p ≤ CG*(|p.1|^(a0+2)+|p.2|^(2*m-1)) ∧
        CG⁻¹*(|p.1|^a0/(|p.1|^(a0+2)+|p.2|^(2*m-1))) ≤ (Ωw p / (partialV (Dw) rw p)) ∧
        (Ωw p / (partialV (Dw) rw p)) ≤ CG*(|p.1|^a0/(|p.1|^(a0+2)+|p.2|^(2*m-1))) ∧
        CG⁻¹*|p.1|^a0 ≤ Ωw p ∧ Ωw p ≤ CG*|p.1|^a0 ∧
        |partialV (Dw) φw p| ≤ CG*(|p.1|^(a0+1)+|p.2|^(m-1)*|p.1|^(-(1 : ℝ)/2)) ∧
        |partialV (Dw) Lw p| ≤ CG*(|p.1|^(a0+1)+|p.2|^(m-1-m/(a0+2))) ∧
        |partialV (Dw) (partialV (Dw) rw) p| ≤ CG*(|p.1|^(2*a0+3)+|p.1|^(a0+2)*|p.2|^(m-1-m/(a0+2))+|p.2|^(2*m-2)) ∧
        |partialV (Dw) (partialV (Dw) φw) p| ≤ CG*(|p.1|^(2*a0+2)+|p.2|^(m-2)*|p.1|^(-(1 : ℝ)/2)) ∧
        |partialV (Dw) (partialV (Dw) Lw) p| ≤ CG*(|p.1|^(2*a0+2)+|p.2|^(m-2-m/(a0+2))) ∧
        |partialV (Dw) (partialV (Dw) (partialV (Dw) rw)) p| ≤ CG*(|p.1|^(3*a0+4)+|p.1|^(a0+2)*|p.2|^(m-2-m/(a0+2))+|p.2|^(2*m-3)) ∧
        |partialV (Dw) (partialV (Dw) (partialV (Dw) φw)) p| ≤ CG*(|p.1|^(3*a0+3)+|p.2|^(m-3)*|p.1|^(-(1 : ℝ)/2)+|p.2|^(m-2-m/(a0+2))*|p.1|^(a0+1)) ∧
        |partialU Dw φw p| ≤ CG*|p.1|^(-1 : ℝ)) ∧
      (∀ p ∈ Dw,
        |partialV (Dw) (partialV (Dw) (partialV (Dw) Lw)) p| ≤
          CJ*T^(-(1/(4*m-2)))*(|p.1|^(3*a0+3)+|p.2|^(m-2-m/(a0+2))+|p.2|^(m-3)*T^(-(1 : ℝ)/2)) ∧
        |partialV (Dw) (partialV (Dw) (partialV (Dw) (partialV (Dw) rw))) p| ≤
          CJ*T^(-(1/(4*m-2)))*(|p.1|^(4*a0+5)+|p.1|^(a0+2)*|p.2|^(m-2-m/(a0+2))+|p.2|^(m-3)+
            (|p.1|^(a0+2)+|p.2|^(2*m-1))*|p.2|^(m-3)*T^(-(1 : ℝ)/2))) ∧
      (∀ epsA epsZ : ℝ, 0 < epsA → epsA ≤ epsZ → epsZ ≤ epsB → epsZ < eps1 uIn →
        eps ∈ Icc epsA epsZ → ∀ p ∈ Dw,
          |partialV Dw (partialV Dw (partialV Dw Lw)) p| +
          |partialV Dw (partialV Dw (partialV Dw (partialV Dw rw))) p| ≤
            CK*(2 : ℝ)^((n : ℝ)/((2*(n : ℝ)-1)*epsA)) ∧
          CK*(2 : ℝ)^((n : ℝ)/((2*(n : ℝ)-1)*epsA)) ≤ CK*(2 : ℝ)^(4/(7*epsA))) ∧
      |wE| ≤ 1 ∧ |wE|^(2*(n : ℝ)-1+1) ≤ Bwidth*T^(a0+2) ∧
      ∀ u ∈ Icc uIn t,
        |rw (u,wE)-|u|/2| ≤ CN*|u|^(a0+2) ∧
        |partialU Dw rw (u,wE)+1/2| ≤ CN*|u|^2 := by
  obtain ⟨UM,hUM,_,HM⟩ := strip2G_standingWholeConeMixed n hn Λ hΛ
  obtain ⟨UT,hUT,eT,heT,heT16,HT⟩ := strip2G_sourceSeamBetween n hn hΛ
  obtain ⟨UE,hUE,hUE1,eE,heE,heE16,CG,hCG,CJ,hCJ,CK,hCK,HE⟩ :=
    strip2GJ_onPrescribedMixed hn hΛ heta heta1 A hA
  obtain ⟨UN,hUN,_,eN,heN,_,CN,hCN,HN⟩ :=
    bnasm_incoming_radius_from_prescribed_development hn hΛ
  obtain ⟨UW,hUW,_,eW,heW,_,_,_,KW,hKW,HW⟩ := strip2G_actualWidth n hn Λ hΛ
  let U := min (min UE UN) (min UW (min UT UM))
  let e := min (min eE (eN/2)) (min eW eT)
  let Bwidth := KW^(2*(n : ℝ))
  have hBwidth : 0 ≤ Bwidth := Real.rpow_nonneg (zero_le_one.trans hKW) _
  have hUE' : U ≤ UE := (min_le_left _ _).trans (min_le_left _ _)
  have heE0 : e ≤ eE := (min_le_left _ _).trans (min_le_left _ _)
  refine ⟨U,lt_min (lt_min hUE hUN) (lt_min hUW (lt_min hUT hUM)),hUE'.trans hUE1,
    e,lt_min (lt_min heE (half_pos heN)) (lt_min heW heT),
    heE0.trans heE16,CG,hCG,CJ,hCJ,CK,hCK,CN,hCN,Bwidth,hBwidth,?_⟩
  intro uIn huIn V₀ hV₀ Ω₀ r₀ φ₀ hBG hExt c hAdata eps he heB he1 t v V L a
  have huAbs : |uIn| ≤ U := by rw [abs_of_neg huIn.2]; exact neg_le.mp huIn.1
  have coneAt {U' : ℝ} (h : U ≤ U') : uIn ∈ Ico (-U') 0 :=
    ⟨(neg_le_neg h).trans huIn.1,huIn.2⟩
  have huE := coneAt hUE'
  have heE' := heB.trans heE0
  have heT' := heB.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨K,J,O,G,XL,d,hMax,hCenter,hu,ht,htb,hb,hbX,hJ,hK,hChart,hData,hTrace,
    hNeg,hO,hOpos,hO0,hORay⟩ :=
    HM uIn V₀ (huAbs.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
      huIn.2 hV₀.1 hV₀.2 Ω₀ r₀ φ₀ hBG hExt eps ⟨he,heE'.trans heE16⟩ he1
  obtain ⟨htv,hvb,hb0,hLV,hVB⟩ :=
    HT uIn huIn.2 (huAbs.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))) eps he heT' hu
  have hn1 : 1 ≤ n := by omega
  obtain ⟨hKV,_⟩ :=
    strip2G_wholeCone_seamChart hn1 (htv.trans hvb) htv.le hvb.le hb0 hK (fun V => (hJ V).1)
  have hVC : V < 0 := b0Vchart_neg (hvb.trans hb0)
  have hSub : Icc V 0 ⊆ Icc L V₀ := Icc_subset_Icc hLV.le hV₀.1.le
  have hC := hChart.contDiffOn.mono hSub
  have hK0 := hChart.strictMonoOn (hSub ⟨hVC.le,le_rfl⟩)
    (show V₀ ∈ Icc L V₀ from ⟨hLV.le.trans (hVC.le.trans hV₀.1.le),le_rfl⟩) hV₀.1
  have hχ := Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos ordConnected_Icc
    (show (Icc V 0).Nontrivial from ⟨V,⟨le_rfl,hVC.le⟩,0,⟨hVC.le,le_rfl⟩,hVC.ne⟩)
    hC (by norm_num) (fun V hV => by
      rw [(hJ V).1.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hVC V hV)]
      exact (hJ V).2)
  rw [hC.continuousOn.image_Icc_of_monotoneOn hVC.le (hChart.strictMonoOn.monotoneOn.mono hSub)] at hχ
  have hInt := strip2G_wholeCone_negativeTrace hn1 htv hvb hb0 hV₀.1.le hK hJ hNeg hTrace
  obtain ⟨D,E,hDom,hDO,hDR,hDF,hEDom,hEO,hER,hEF,hETrace⟩ :=
    strip2G_prescribedConeCarriers hn hΛ hu htv hvb hb0 hV₀.1 hBG hExt hK hJ hChart rfl
      d hCenter (fun V hV => ⟨(hTrace V hV).1,(hTrace V hV).2.2⟩)
  obtain ⟨hSol,hCD⟩ :=
    NonColl.nonCollapsingDataDefinition_smoothPaperBackground hn hΛ huIn.2 hV₀.1 hBG
  have hinv (z : ℝ) (hz0 : z < 0) : b0Vchart n (-|z|^(2*n)) = z := by
    have heq := b0Vchart_b0vOfV hn1 hz0
    rw [← GammaCe.inverseOutgoingChart_eq_b0vOfV] at heq
    simpa only [GammaCe.inverseOutgoingChart, abs_of_neg hz0] using heq
  have hR (z : ℝ) (_ : z ∈ Icc V 0) (hz0 : z < 0) :
      E.radius (t,z) = D.radius (Eiib299.chartW n (t,z)) := by
    rw [hER,hDR]
    change r₀ (t,z) = r₀ (t,b0Vchart n (-|z|^(2*n)))
    rw [hinv z hz0]
  have hF (z : ℝ) (_ : z ∈ Icc V 0) (hz0 : z < 0) :
      E.phi (t,z) = D.phi (Eiib299.chartW n (t,z)) := by
    rw [hEF,hDF]
    change φ₀ (t,z) = φ₀ (t,b0Vchart n (-|z|^(2*n)))
    rw [hinv z hz0]
  have hLapse (z : ℝ) (_ : z ∈ Icc V 0) (hz0 : z < 0) :
      E.OmegaSq (t,z) = (2*(n : ℝ)*|z|^(2*(n : ℝ)-1))*D.OmegaSq (Eiib299.chartW n (t,z)) := by
    rw [hEO,hDO]
    change Ω₀ (t,z) = (2*(n:ℝ)*|z|^(2*(n:ℝ)-1))*
      (Ω₀ (t,b0Vchart n (-|z|^(2*n)))/(2*(n:ℝ)*|b0Vchart n (-|z|^(2*n))|^(2*(n:ℝ)-1)))
    rw [hinv z hz0]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hNZ : 2*(n:ℝ)*|z|^(2*(n:ℝ)-1) ≠ 0 :=
      (mul_pos (mul_pos (by norm_num) hn0)
        (Real.rpow_pos_of_pos (abs_pos.mpr hz0.ne) _)).ne'
    rw [mul_comm (2*(n:ℝ)*|z|^(2*(n:ℝ)-1)),div_mul_cancel₀ _ hNZ]
  have hCorner :
      d.lapse (t,K V)*derivWithin K (Icc V 0) V = E.OmegaEpsSq (t,V) := by
    rw [(hJ V).1.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hVC V ⟨le_rfl,hVC.le⟩)]
    exact (hETrace V ⟨le_rfl,hVC.le.trans hV₀.1.le⟩).symm
  obtain ⟨η,hη,hMData⟩ := hData
  have hEst := HE uIn huE eps he heE' he1 V₀ hV₀.1 Ω₀ r₀ φ₀ hBG D E
    (by rw [hDO,hDR,hDF]; exact hSol 2 (by norm_num))
    (by rw [hDO,hDR,hDF]; exact hCD)
    (by rw [hDO,hDR,hDF]; exact hAdata) hR hF hLapse
    hMData d hMax htv hKV hK0.le hχ
    (fun x hx => ⟨(hInt x hx).2.1,(hInt x hx).2.2.2⟩)
    (fun z hz => by rw [hER]; exact (hTrace z (hSub hz)).1)
    (fun z hz => by rw [hEF]; exact (hTrace z (hSub hz)).2.2)
    hCorner
  have hMixedCover : Icc uIn t ×ˢ Icc (K V) (K 0) ⊆ d.domain := by
    intro p hp
    let q := Function.invFunOn K (Icc V 0) p.2
    have hq : q ∈ Icc V 0 := hχ.mapsTo_inv hp.2
    have hqp : K q = p.2 := hχ.rightInvOn hp.2
    have h := hEst.1 (show (p.1,q) ∈ strip2 uIn t V from ⟨hp.1.1,hp.1.2,hq⟩)
    change (p.1,K q) ∈ d.domain at h
    rwa [hqp] at h
  have hwSol :=
    (strip2G_renormalizedSolution_fromMixed (a := c^2) E hu hVC hV₀.1.le
      hχ d.solution hMixedCover).1
  have heN' : eps ∈ Ioo (0 : ℝ) (min eN (eps1 uIn)) :=
    ⟨he, lt_min ((heB.trans ((min_le_left _ _).trans (min_le_right _ _))).trans_lt
      (half_lt_self heN)) he1⟩
  have huN := coneAt ((min_le_left _ _).trans (min_le_right _ _))
  have huW := coneAt ((min_le_right _ _).trans (min_le_left _ _))
  have heW' := heB.trans ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨wneg,wunit,wsize,_,_⟩ := HW c eps uIn V₀ (b0c_sq_eq n hn) he heW' huW hu.le
    hV₀.1.le D E (by rw [hDO,hDR,hDF]; exact hSol 2 (by norm_num))
    (by rw [hDO,hDR,hDF]; exact hCD) hR hLapse
  let w := tildeV eps (c^2) |t| (fun x => E.OmegaSq (t,x)/partialV E.domain E.radius (t,x))
  let l := w V
  let I := Icc V 0
  let R : ℝ × ℝ → ℝ := fun p => d.radius (p.1,K (Function.invFunOn w I p.2))
  have hdiffeo := strip2G_actualChartC4 (a := c^2) E hVC hV₀.1.le
  have hAtLeft : Function.invFunOn w I l = V := hdiffeo.leftInvOn ⟨le_rfl,hVC.le⟩
  have hLneg : l < 0 := wneg
  have hWidthPow : |l|^(2*(n : ℝ)-1+1) ≤ Bwidth*|t|^(c^2+2) :=
    bnasm_integral_strip_width_power hn (zero_le_one.trans hKW) (abs_nonneg t) wsize
  have hKV' : K V = v := hKV
  have hvX : v ≤ K V₀ :=
    hKV' ▸ ((hχ.strictMonoOn ⟨le_rfl,hVC.le⟩ ⟨hVC.le,le_rfl⟩ hVC).le.trans hK0.le)
  have hIncoming := HN uIn huN V₀ hV₀.1 Ω₀ r₀ φ₀ hBG eps heN' (K V₀)
    hvX XL hMData d hMax
    (fun x hx => ⟨(hInt x hx).2.1,(hInt x hx).2.2.2⟩)
    (R := R) (l := l) (Q := strip2 uIn t l)
    (hEst.2.1.2.2.1.differentiableOn (by norm_num))
    (fun _ hx => ⟨hx.1,hx.2,le_rfl,hLneg.le⟩)
    (fun u _ =>
      congrArg (fun z : ℝ => d.radius (u,z)) ((congrArg K hAtLeft).trans hKV'))
  refine ⟨K,J,O,G,XL,d,hMax,hJ,hK,hChart,⟨η,hη,hMData⟩,hTrace,hNeg,hO,hOpos,hO0,hORay,
    D,E,hEDom,hEO,hER,hEF,hEst.1,hwSol,?_,hEst.2.1,hEst.2.2.1,?_,wunit,hWidthPow,hIncoming⟩
  · intro z hz
    let x := Function.invFunOn w I z
    have hx : x ∈ Icc V 0 := hdiffeo.mapsTo_inv hz
    have hxE : x ∈ Icc V V₀ := ⟨hx.1,hx.2.trans hV₀.1.le⟩
    obtain ⟨hr,_,hφ⟩ := hTrace x (hSub hx)
    refine ⟨hφ,?_,hr⟩
    have hP := E.solution.2.2.2.2.2.1 _ (E.cone x hxE)
    have hP' := E.solutionEps.2.2.2.2.2.1 _ (E.coneEps x hxE)
    have htAbs : 0 < |t| := abs_pos.mpr ht.ne
    have hlog := GammaCe.gammaFormulaOnCEps_exterior E x hxE
    rw [E.dRadius_eq hxE] at hlog
    let jac := (2*|t|^(c^2)/(E.OmegaSq (t,x)/partialV E.domain E.radius (t,x)))^(eps*(2-eps))
    have hJac : 0 < jac := by
      dsimp [jac]
      exact Real.rpow_pos_of_pos
        (div_pos (by positivity) (div_pos hP (E.dRadius_pos x hxE))) _
    have hScale : E.OmegaEpsSq (t,x)/jac = |t|^(-eps*c^2*(2-eps))*E.OmegaSq (t,x) :=
      bn02_lapse_rescaling_algebra hP hP' (E.dRadius_pos x hxE) htAbs hlog
    have hKDeriv := (hJ x).1.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hVC x hx)
    have hValue := hETrace x hxE
    have hRenormalized :
        d.lapse (t,K x)*derivWithin K (Icc V 0) x*
          Real.exp (-coneLogJacobian E (c^2) x) =
        |t|^(-eps*c^2*(2-eps))*E.OmegaSq (t,x) := by
      have hLogJac : coneLogJacobian E (c^2) x = Real.log jac := rfl
      rw [hKDeriv,← hValue,hLogJac,Real.exp_neg,Real.exp_log hJac,← div_eq_mul_inv]
      exact hScale
    change Real.log (d.lapse (t,K x)*derivWithin K (Icc V 0) x*
      Real.exp (-coneLogJacobian E (c^2) x)) =
      -eps*c^2*(2-eps)*Real.log |t|+Real.log (Ω₀ (t,x))
    rw [hRenormalized,Real.log_mul (Real.rpow_pos_of_pos htAbs _).ne' hP.ne',
      Real.log_rpow htAbs,hEO]
  · intro epsA epsZ heA hAZ hZ hZ1 hJDeps p hp
    exact hEst.2.2.2 epsA epsZ heA hAZ (hZ.trans heE0) hZ1 hJDeps p hp

end CriticalCollapse.RrChainD

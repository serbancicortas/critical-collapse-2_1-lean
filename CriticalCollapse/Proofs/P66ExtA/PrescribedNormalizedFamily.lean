module

public import CriticalCollapse.Proofs.RrChainD.StandingWholeConeMixed
public import CriticalCollapse.Proofs.RrChainD.PrescribedConeCarriers
public import CriticalCollapse.Proofs.RrChainD.PrescribedMixedEstimates
public import CriticalCollapse.Proofs.P66ExtA.PrescribedStripJets
public import CriticalCollapse.Proofs.P66ExtA.PrescribedIncomingRadius
public import CriticalCollapse.Proofs.P66ExtA.IncomingSourceWidth

@[expose] public section

namespace CriticalCollapse.P66ExtA
open Set B0 B0x287 BnChainA DoubleNull Elem Eps290 GammaCe Gcc258 Geom LocRi191 NCData
  Rrx294 RrChainA RrChainC RrChainD BnChainA
open scoped ContDiff

/-- STRIP2-G/J and TeX L.2779–2802. Construct the prescribed native
development and the inputs on its closed second strip in the full
exterior chart, retaining the STRIP2-G/J pointwise and regularity rows.
The lower trace and its uniform radius bounds refer to the same
native development as the normalized outgoing data. -/
theorem exteriorStrip_prescribedFullChart {n : ℕ} {Λ eta : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0)
    (heta : 0 < eta) (heta1 : eta ≤ 1/(4*(n : ℝ))) (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, U ≤ 1 ∧ ∃ epsB > 0, epsB ≤ 1/16 ∧
    ∃ CG ≥ (1 : ℝ), ∃ CJ ≥ (1 : ℝ), ∃ CK > 0, ∃ A₀ > 0, ∃ K_W ≥ (1 : ℝ),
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
    ∀ eps : ℝ, 0 < eps → eps < epsB → eps < eps1 uIn →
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
    let a0 := c^2
    let m := (n : ℝ)
    let T := |uEps eps|
    let γ := fun x => Ω₀ (uEps eps,x)/partialV (b0P n uIn V₀) r₀ (uEps eps,x)
    let w := tildeV eps a0 T γ
    let wE := w V
    let W := w V₀
    let fi := Function.invFunOn w (Icc V V₀)
    let χ := K ∘ fi
    let Dw := kR uIn (uEps eps) wE 0
    let Ωw := outgoingChartLapse (Icc wE W) χ d.lapse
    let rw := outgoingChartField χ d.radius
    let φw := outgoingChartField χ d.scalar
    let Lw := fun p => Real.log (Ωw p)
    uIn < t ∧ t < K V ∧ V < 0 ∧ wE < 0 ∧ 0 < W ∧
    |wE| ≤ 1 ∧ |wE| ≤ K_W*T^((a0+2)/(2*m)) ∧
    IsIncrDiffeoOn 4 w fi (Icc V V₀) (Icc wE W) ∧
    IsIncrDiffeoOn 4 K (Function.invFunOn K (Icc V V₀)) (Icc V V₀) (Icc (K V) (K V₀)) ∧
    MapsTo (fun p : ℝ × ℝ => (p.1,χ p.2)) Dw d.domain ∧
    IsDoubleNullSolution 3 Λ Dw Ωw rw φw ∧
    (∀ s ∈ Icc uIn t,
      rw (s,wE) = d.radius (s,v) ∧
      |d.radius (s,v)+s/2| ≤ A₀*|s|^((1-eps)^2*a0+2) ∧
      |derivWithin (fun x => d.radius (x,v)) (Icc uIn t) s+1/2| ≤ A₀*|s|^(2 : ℝ)) ∧
    (∀ z ∈ Icc wE W,
      (rw (t,z),Lw (t,z),φw (t,z)) =
      (r₀ (t,fi z),-eps*a0*(2-eps)*Real.log |t|+Real.log (Ω₀ (t,fi z)),(1-eps)*φ₀ (t,fi z))) ∧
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
        |((partialV Dw)^[2] rw) p| ≤ CG*(|p.1|^(2*a0+3)+|p.1|^(a0+2)*|p.2|^(m-1-m/(a0+2))+|p.2|^(2*m-2)) ∧
        |((partialV Dw)^[2] φw) p| ≤ CG*(|p.1|^(2*a0+2)+|p.2|^(m-2)*|p.1|^(-(1 : ℝ)/2)) ∧
        |((partialV Dw)^[2] Lw) p| ≤ CG*(|p.1|^(2*a0+2)+|p.2|^(m-2-m/(a0+2))) ∧
        |((partialV Dw)^[3] rw) p| ≤ CG*(|p.1|^(3*a0+4)+|p.1|^(a0+2)*|p.2|^(m-2-m/(a0+2))+|p.2|^(2*m-3)) ∧
        |((partialV Dw)^[3] φw) p| ≤ CG*(|p.1|^(3*a0+3)+|p.2|^(m-3)*|p.1|^(-(1 : ℝ)/2)+|p.2|^(m-2-m/(a0+2))*|p.1|^(a0+1)) ∧
        |partialU Dw φw p| ≤ CG*|p.1|^(-1 : ℝ)) ∧
      (∀ p ∈ Dw,
        |((partialV Dw)^[3] Lw) p| ≤
          CJ*T^(-(1/(4*m-2)))*(|p.1|^(3*a0+3)+|p.2|^(m-2-m/(a0+2))+|p.2|^(m-3)*T^(-(1 : ℝ)/2)) ∧
        |((partialV Dw)^[4] rw) p| ≤
          CJ*T^(-(1/(4*m-2)))*(|p.1|^(4*a0+5)+|p.1|^(a0+2)*|p.2|^(m-2-m/(a0+2))+|p.2|^(m-3)+
            (|p.1|^(a0+2)+|p.2|^(2*m-1))*|p.2|^(m-3)*T^(-(1 : ℝ)/2))) ∧
      ∀ epsA epsZ : ℝ, 0 < epsA → epsA ≤ epsZ → epsZ ≤ epsB → epsZ < eps1 uIn →
        eps ∈ Icc epsA epsZ → ∀ p ∈ Dw,
          |partialV Dw (partialV Dw (partialV Dw Lw)) p| +
          |partialV Dw (partialV Dw (partialV Dw (partialV Dw rw))) p| ≤
            CK*(2 : ℝ)^((n : ℝ)/((2*(n : ℝ)-1)*epsA)) ∧
          CK*(2 : ℝ)^((n : ℝ)/((2*(n : ℝ)-1)*epsA)) ≤ CK*(2 : ℝ)^(4/(7*epsA)) := by
  obtain ⟨UM,hUM,_,HM⟩ := strip2G_standingWholeConeMixed n hn Λ hΛ
  obtain ⟨UT,hUT,eT,heT,heT16,HT⟩ := strip2G_sourceSeamBetween n hn hΛ
  obtain ⟨UE,hUE,hUE1,eE,heE,heE16,CG,hCG,CJ,hCJ,CK,hCK,HE⟩ :=
    strip2GJ_onPrescribedMixed hn hΛ heta heta1 A hA
  obtain ⟨UR,hUR,_,eR,heR,_,A₀,hA₀,HR⟩ := exteriorStrip_prescribedLowerRadius hn hΛ
  obtain ⟨UW,hUW,eW,heW,_,K_W,hKW,HW⟩ := incomingRadius_sourceWidth n hn Λ hΛ
  let U := min UE (min UT (min UM (min UR UW)))
  let e := min eE (min eT (min eR eW))
  have hUE' : U ≤ UE := min_le_left _ _
  have hUT' : U ≤ UT := (min_le_right _ _).trans (min_le_left _ _)
  have hUM' : U ≤ UM := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hUR' : U ≤ UR :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hUW' : U ≤ UW :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have heE' : e ≤ eE := min_le_left _ _
  have heT' : e ≤ eT := (min_le_right _ _).trans (min_le_left _ _)
  have heR' : e ≤ eR := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have heW' : e ≤ eW := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨U,lt_min hUE (lt_min hUT (lt_min hUM (lt_min hUR hUW))),hUE'.trans hUE1,
    e,lt_min heE (lt_min heT (lt_min heR heW)),heE'.trans heE16,CG,hCG,CJ,hCJ,CK,hCK,A₀,hA₀,K_W,hKW,?_⟩
  intro uIn huIn V₀ hV₀ Ω₀ r₀ φ₀ hBG hExt c hAdata eps he heB he1 t v V L a
  have huAbs : |uIn| ≤ U := by rw [abs_of_neg huIn.2]; exact neg_le.mp huIn.1
  have huE : uIn ∈ Ico (-UE) 0 := ⟨(neg_le_neg hUE').trans huIn.1,huIn.2⟩
  have heE'' := heB.le.trans heE'
  obtain ⟨K,J,O,G,XL,d,hMax,hCenter,hu,ht,htb,hb,hbX,hJ,hK,hChart,hData,hTrace,
    hNeg,hO,hOpos,hO0,hORay⟩ :=
    HM uIn V₀ (huAbs.trans hUM') huIn.2 hV₀.1 hV₀.2 Ω₀ r₀ φ₀ hBG hExt eps
      ⟨he,heE''.trans heE16⟩ he1
  obtain ⟨htv,hvb,hb0,hLV,hVB⟩ :=
    HT uIn huIn.2 (huAbs.trans hUT') eps he (heB.le.trans heT') hu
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
  have hEst := HE uIn huE eps he heE'' he1 V₀ hV₀.1 Ω₀ r₀ φ₀ hBG D E
    (by rw [hDO,hDR,hDF]; exact hSol 2 (by norm_num))
    (by rw [hDO,hDR,hDF]; exact hCD)
    (by rw [hDO,hDR,hDF]; exact hAdata) hR hF hLapse
    hMData d hMax htv hKV hK0.le hχ
    (fun x hx => ⟨(hInt x hx).2.1,(hInt x hx).2.2.2⟩)
    (fun z hz => by rw [hER]; exact (hTrace z (hSub hz)).1)
    (fun z hz => by rw [hEF]; exact (hTrace z (hSub hz)).2.2)
    hCorner
  have hSubFull : Icc V V₀ ⊆ Icc L V₀ := Icc_subset_Icc hLV.le le_rfl
  have hCFull := hChart.contDiffOn.mono hSubFull
  have hKFull : IsIncrDiffeoOn 4 K (Function.invFunOn K (Icc V V₀))
      (Icc V V₀) (Icc (K V) (K V₀)) := by
    have hInterval := hVC.trans hV₀.1
    have h := Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos ordConnected_Icc
      (show (Icc V V₀).Nontrivial from
        ⟨V,⟨le_rfl,hInterval.le⟩,V₀,⟨hInterval.le,le_rfl⟩,hInterval.ne⟩)
      hCFull (by norm_num) (fun z hz => by
        rw [(hJ z).1.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hInterval z hz)]
        exact (hJ z).2)
    rwa [hCFull.continuousOn.image_Icc_of_monotoneOn hInterval.le
      (hChart.strictMonoOn.monotoneOn.mono hSubFull)] at h
  have hTex (z : ℝ) (hz : z ∈ Icc V V₀) :
      d.lapse (t,K z)*J z = E.OmegaEpsSq (t,z) ∧
      d.radius (t,K z) = E.radius (t,z) ∧ d.scalar (t,K z) = (1-eps)*E.phi (t,z) := by
    have hh := hTrace z (hSubFull hz)
    exact ⟨(hETrace z hz).symm,hER.symm ▸ hh.1,hEF.symm ▸ hh.2.2⟩
  have hRectEq (z : ℝ) : strip2 uIn t z = kR uIn t z 0 := by
    ext p
    change (_ ∧ _ ∧ _ ∧ _) ↔ (_ ∧ _) ∧ (_ ∧ _)
    tauto
  have hOldCover : MapsTo (fun p : ℝ × ℝ => (p.1,K p.2)) (kR uIn t V 0) d.domain := by
    rw [← hRectEq V]
    exact hEst.1
  obtain ⟨hlo,hW,_,hF,hFirst,hCover,hSolStrip,_,hOutgoing⟩ :=
    exteriorStrip_normalized_from_mixed (q := c^2) hu ht hVC hV₀.1 E hKFull
      (fun z => (hJ z).1) (hKV.symm ▸ htv) d hOldCover hTex
  have hDsol := hSol 2 (by norm_num)
  have hDsol' : IsDoubleNullSolution 2 Λ (b0D uIn) D.OmegaSq D.radius D.phi := by
    rw [hDO,hDR,hDF]
    exact hDsol
  have hDcenter : HasCenterData (b0D uIn) (phiCenterLog c) D.OmegaSq D.radius D.phi := by
    rw [hDO,hDR,hDF]
    exact hCD
  have hUWidth : uIn ∈ Ico (-UW) 0 := ⟨(neg_le_neg hUW').trans huIn.1,huIn.2⟩
  have hUTrace : uIn ∈ Ico (-UR) 0 := ⟨(neg_le_neg hUR').trans huIn.1,huIn.2⟩
  have hWidth := HW c eps uIn V₀ (b0c_sq_eq n hn) ⟨he,heB.le.trans heW'⟩
    hUWidth hu.le hV₀.1.le D E hDsol' hDcenter hR hLapse V ⟨le_rfl,hVC.le⟩
  have hvX : v ≤ K V₀ := by
    change K V = v at hKV
    rw [← hKV]
    exact (hKFull.mapsTo ⟨le_rfl,(hVC.trans hV₀.1).le⟩).2
  have hNative (z : ℝ) (hz : z ∈ Icc t v) :
      d.radius (t,z) = r₀ (t,b0Vchart n z) ∧
      d.scalar (t,z) = (1-eps)*φ₀ (t,b0Vchart n z) := by
    have hz0 := hz.2.trans_lt (hvb.trans hb0)
    have hRange : b0Vchart n z ∈ Icc L V₀ := by
      exact ⟨(b0Vchart_le_iff hn1 ht hz0).2 hz.1,(b0Vchart_neg hz0).le.trans hV₀.1.le⟩
    have hKz := (strip2G_wholeCone_seamChart hn1 (htv.trans hvb) hz.1
      (hz.2.trans hvb.le) hb0 hK (fun z => (hJ z).1)).1
    obtain ⟨hR,_,hP⟩ := hTrace (b0Vchart n z) hRange
    rw [hKz] at hR hP
    exact ⟨hR,hP⟩
  obtain ⟨_,hRadius⟩ := HR uIn hUTrace V₀ hV₀.1 Ω₀ r₀ φ₀ hBG eps
    ⟨he,lt_min (heB.trans_le heR') he1⟩ (K V₀) hvX XL hMData d hMax hNative
  obtain ⟨hΩeq,hLjets,hRjets,hPjets,hUjet⟩ :=
    exteriorStrip_fullChartJets (a := uIn) hVC hV₀.1 E (fun z => (hJ z).1)
      d.lapse d.radius d.scalar hF hFirst
  have hLower : ∀ s ∈ Icc uIn t,
      outgoingChartField (K ∘ Function.invFunOn
        (tildeV eps (c^2) |t| (fun x => E.OmegaSq (t,x)/partialV E.domain E.radius (t,x)))
        (Icc V V₀)) d.radius
        (s,tildeV eps (c^2) |t| (fun x => E.OmegaSq (t,x)/partialV E.domain E.radius (t,x)) V) =
          d.radius (s,v) := by
    intro s _
    let w := tildeV eps (c^2) |t| (fun x => E.OmegaSq (t,x)/partialV E.domain E.radius (t,x))
    change d.radius (s,K (Function.invFunOn w (Icc V V₀) (w V))) = d.radius (s,v)
    have hInv : Function.invFunOn w (Icc V V₀) (w V) = V :=
      hF.leftInvOn ⟨le_rfl,(hVC.trans hV₀.1).le⟩
    rw [hInv]
    exact congrArg (fun z => d.radius (s,z)) hKV
  refine ⟨K,J,O,G,XL,d,hMax,hJ,hK,hChart,⟨η,hη,hMData⟩,hTrace,hNeg,hO,hOpos,hO0,hORay,
    D,E,hEDom,hEO,hER,hEF,?_⟩
  have hRaw := hEst.2
  dsimp only at hRaw
  have hRectEq' (z : ℝ) : strip2 uIn (uEps eps) z = kR uIn (uEps eps) z 0 := hRectEq z
  simp only [hRectEq'] at hRaw
  rw [← hEO,← hER,← hEDom,← hEF]
  refine ⟨hu,hKV.symm ▸ htv,hVC,hlo,hW,hWidth.1,hWidth.2,hF,hKFull,hCover,hSolStrip,
    fun s hs => ⟨hLower s hs,hRadius s hs⟩,?_,?_,?_,?_⟩
  · intro z hz
    obtain ⟨hR,hL,hP⟩ := hOutgoing z hz
    exact Prod.ext hR (Prod.ext hL hP)
  · refine ⟨hSolStrip.2.2.2.2.1,
      hSolStrip.2.2.1.log (fun p hp => (hSolStrip.2.2.2.2.2.1 p hp).ne'),
      hSolStrip.2.2.2.1,?_⟩
    intro p hp
    have h := hRaw.1.2.2.2 p hp
    have eR1 := hRjets 1 hp
    have eR2 := hRjets 2 hp
    have eR3 := hRjets 3 hp
    have eL1 := hLjets 1 hp
    have eL2 := hLjets 2 hp
    have eP1 := hPjets 1 hp
    have eP2 := hPjets 2 hp
    have eP3 := hPjets 3 hp
    simp only [Function.iterate_succ_apply',Function.iterate_zero_apply] at eR1 eR2 eR3 eL1 eL2 eP1 eP2 eP3 ⊢
    rw [← hΩeq hp,← eR1,← eR2,← eR3,← eL1,← eL2,← eP1,← eP2,← eP3,← hUjet hp]
    exact h
  · intro p hp
    have h := hRaw.2.1 p hp
    have eL := hLjets 3 hp
    have eR := hRjets 4 hp
    simp only [Function.iterate_succ_apply',Function.iterate_zero_apply] at eL eR ⊢
    rw [← eL,← eR]
    exact h
  · intro epsA epsZ heA hAZ hZ hZ1 hJDeps p hp
    have h := hRaw.2.2 epsA epsZ heA hAZ (hZ.trans heE') hZ1 hJDeps p hp
    have eL := hLjets 3 hp
    have eR := hRjets 4 hp
    simp only [Function.iterate_succ_apply',Function.iterate_zero_apply] at eL eR
    rw [← eL,← eR]
    exact h

end CriticalCollapse.P66ExtA

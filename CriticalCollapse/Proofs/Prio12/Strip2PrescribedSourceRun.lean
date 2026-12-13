module

public import CriticalCollapse.Proofs.RrChainD.StandingWholeConeMixed
public import CriticalCollapse.Proofs.RrChainD.PrescribedConeCarriers
public import CriticalCollapse.Proofs.RrChainD.PrescribedMixedEstimates
public import CriticalCollapse.Proofs.RrChainD.PrescribedMixedBootstrap

@[expose] public section

namespace CriticalCollapse.Prio12
open Set B0 B0x287 BnChainA DoubleNull Elem Eps290 GammaCe Gcc258 Geom LocRi191 NCData
  Rrx294 RrChainA RrChainC RrChainD
open scoped ContDiff

/-- Graph nodes STRIP2-B and STRIP2-G (STRIP2-CLOSE §§2–4).
The prescribed common mixed development covers the closed physical
strip with the four corrected dispersion estimates. Its renormalized
chart satisfies G0–G4, both additional lapse rows and REG. Both
calculations use the same prescribed cone and the same development. -/
theorem strip2BG_prescribedSource {n : ℕ} {Λ eta : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0)
    (heta : 0 < eta) (heta1 : eta ≤ 1/(4*(n : ℝ))) (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, U ≤ 1 ∧ ∃ epsB > 0, epsB ≤ 1/16 ∧
    ∃ CB > 0, ∃ CG ≥ (1 : ℝ),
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
    let B := strip2 uIn t V
    let b := (cEps c eps)^2
    let mB := (2*(n : ℝ)-1)*(1-eps)^2
    let gEnd := fun z => E.OmegaEpsSq (t,z)/partialV E.domainEps E.radiusEps (t,z)
    let rVEnd := fun z => partialV E.domain E.radius (t,z)
    let ψ := stripPsi t V P
    let f := partialU B ψ
    let g := partialV B ψ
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
    B ⊆ map ⁻¹' d.domain ∧ IsDoubleNullSolution 3 Λ B Ω R P ∧
    (∀ p ∈ B,
      let γ := Ω p/partialV B R p
      0 < R p ∧ 0 < γ ∧ 0 < partialV B R p ∧
      ((∫ z in V..p.2, g (p.1,z)^2) +
        (∫ s in p.1..t, ∫ z in V..p.2, |s|⁻¹ * g (s,z)^2) ≤
        CB*|p.1|^(2+(4*(n : ℝ)-1)/(8*(n : ℝ)^2)-2*eta)) ∧
      ((∫ s in p.1..t, |s|^(c^2)*f (s,p.2)^2) ≤
        CB*|p.1|^((5*(n : ℝ)-1)/(4*(n : ℝ)^2)-2*eta)) ∧
      abs (|p.1|^b/γ-stripInvGammaWeight Λ b t gEnd p) ≤
        CB*|p.1|^(2-c^2*(c^2+1)-eta)*(|p.2|^mB+|p.1|^(b+2)) ∧
      |partialV B R p-stripDvRA Λ b t gEnd rVEnd p| ≤
        CB*|p.1|^(2-c^2*(c^2+1)-eta)*(|p.2|^mB+|p.1|^(b+2))) ∧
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
        |partialU Dw φw p| ≤ CG*|p.1|^(-1 : ℝ)) := by
  obtain ⟨UM,hUM,_,HM⟩ := strip2G_standingWholeConeMixed n hn Λ hΛ
  obtain ⟨UT,hUT,eT,heT,heT16,HT⟩ := strip2G_sourceSeamBetween n hn hΛ
  obtain ⟨UE,hUE,hUE1,eE,heE,heE16,CG,hCG,_,_,_,_,HE⟩ :=
    strip2GJ_onPrescribedMixed hn hΛ heta heta1 A hA
  obtain ⟨UB,hUB,_,eB,heB,_,CB,hCB,_,_,HB⟩ :=
    strip2G_sourceBootstrap_onPrescribedMixed hn hΛ heta heta1 A hA
  let U := min UE (min UT (min UM UB))
  let e := min eE (min eT eB)
  refine ⟨U,lt_min hUE (lt_min hUT (lt_min hUM hUB)),(min_le_left _ _).trans hUE1,
    e,lt_min heE (lt_min heT heB),(min_le_left _ _).trans heE16,CB,hCB,CG,hCG,?_⟩
  intro uIn huIn V₀ hV₀ Ω₀ r₀ φ₀ hBG hExt c hAdata eps he heB he1 t v V L a
  have huAbs : |uIn| ≤ U := by rw [abs_of_neg huIn.2]; exact neg_le.mp huIn.1
  have huE : uIn ∈ Ico (-UE) 0 :=
    ⟨(neg_le_neg (min_le_left UE _)).trans huIn.1,huIn.2⟩
  have heE' := heB.trans (min_le_left eE (min eT eB))
  have heT' := heB.trans ((min_le_right _ _).trans (min_le_left eT eB))
  have heB' := heB.trans ((min_le_right _ _).trans (min_le_right eT eB))
  have huB : uIn ∈ Ico (-UB) 0 :=
    ⟨(neg_le_neg ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))).trans huIn.1,huIn.2⟩
  obtain ⟨K,J,O,G,XL,d,hMax,hCenter,hu,ht,htb,hb,hbX,hJ,hK,hChart,hData,hTrace,
    hNeg,hO,hOpos,hO0,hORay⟩ :=
    HM uIn V₀ (huAbs.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
      huIn.2 hV₀.1 hV₀.2 Ω₀ r₀ φ₀ hBG hExt eps ⟨he,heE'.trans heE16⟩ he1
  obtain ⟨htv,hvb,hb0,hLV,hVB⟩ :=
    HT uIn huIn.2 (huAbs.trans ((min_le_right _ _).trans (min_le_left _ _))) eps he heT' hu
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
  have hPaper : IsDoubleNullSolution 2 Λ (b0D uIn) D.OmegaSq D.radius D.phi := by
    rw [hDO,hDR,hDF]
    exact hSol 2 (by norm_num)
  have hPaperCenter : HasCenterData (b0D uIn) (phiCenterLog c) D.OmegaSq D.radius D.phi := by
    rw [hDO,hDR,hDF]
    exact hCD
  have hCurve : HasCurveCData c Λ uIn (regionI c Λ uIn) A D.OmegaSq D.radius D.phi := by
    rw [hDO,hDR,hDF]
    exact hAdata
  have hNegative (x : ℝ) (hx : x ∈ Icc t v) :
      d.radius (t,x) = r₀ (t,b0Vchart n x) ∧ d.scalar (t,x) = (1-eps)*φ₀ (t,b0Vchart n x) :=
    ⟨(hInt x hx).2.1,(hInt x hx).2.2.2⟩
  have hRadius (z : ℝ) (hz : z ∈ Icc V 0) : d.radius (t,K z) = E.radius (t,z) := by
    rw [hER]
    exact (hTrace z (hSub hz)).1
  have hScalar (z : ℝ) (hz : z ∈ Icc V 0) :
      d.scalar (t,K z) = (1-eps)*E.phi (t,z) := by
    rw [hEF]
    exact (hTrace z (hSub hz)).2.2
  have hEst := HE uIn huE eps he heE' he1 V₀ hV₀.1 Ω₀ r₀ φ₀ hBG D E
    hPaper hPaperCenter hCurve hR hF hLapse hMData d hMax htv hKV hK0.le hχ
    hNegative hRadius hScalar hCorner
  have hDisp := HB uIn huB eps he heB' he1 hu V₀ hV₀.1 Ω₀ r₀ φ₀ hBG D E
    hPaper hPaperCenter hCurve hR hF hLapse hMData d hMax htv hKV hK0.le hχ
    hNegative hRadius hScalar hCorner
  exact ⟨K,J,O,G,XL,d,hMax,hJ,hK,hChart,⟨η,hη,hMData⟩,hTrace,hNeg,hO,hOpos,hO0,hORay,
    D,E,hEDom,hEO,hER,hEF,hDisp.1,hDisp.2.1,hDisp.2.2.2,hEst.2.1⟩

/-- Graph node STRIP2-B (STRIP2-CLOSE §2). The physical closed strip
of the prescribed mixed development satisfies A1–A4, with its original
outgoing data and uniform cone and perturbation cutoffs. -/
theorem strip2B_prescribedSource {n : ℕ} {Λ eta : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0)
    (heta : 0 < eta) (heta1 : eta ≤ 1/(4*(n : ℝ))) (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, U ≤ 1 ∧ ∃ epsB > 0, epsB ≤ 1/16 ∧
    ∃ CB > 0,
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
    let B := strip2 uIn t V
    let b := (cEps c eps)^2
    let mB := (2*(n : ℝ)-1)*(1-eps)^2
    let gEnd := fun z => E.OmegaEpsSq (t,z)/partialV E.domainEps E.radiusEps (t,z)
    let rVEnd := fun z => partialV E.domain E.radius (t,z)
    let ψ := stripPsi t V P
    let f := partialU B ψ
    let g := partialV B ψ
    B ⊆ map ⁻¹' d.domain ∧ IsDoubleNullSolution 3 Λ B Ω R P ∧
    (∀ p ∈ B,
      let γ := Ω p/partialV B R p
      0 < R p ∧ 0 < γ ∧ 0 < partialV B R p ∧
      ((∫ z in V..p.2, g (p.1,z)^2) +
        (∫ s in p.1..t, ∫ z in V..p.2, |s|⁻¹ * g (s,z)^2) ≤
        CB*|p.1|^(2+(4*(n : ℝ)-1)/(8*(n : ℝ)^2)-2*eta)) ∧
      ((∫ s in p.1..t, |s|^(c^2)*f (s,p.2)^2) ≤
        CB*|p.1|^((5*(n : ℝ)-1)/(4*(n : ℝ)^2)-2*eta)) ∧
      abs (|p.1|^b/γ-stripInvGammaWeight Λ b t gEnd p) ≤
        CB*|p.1|^(2-c^2*(c^2+1)-eta)*(|p.2|^mB+|p.1|^(b+2)) ∧
      |partialV B R p-stripDvRA Λ b t gEnd rVEnd p| ≤
        CB*|p.1|^(2-c^2*(c^2+1)-eta)*(|p.2|^mB+|p.1|^(b+2))) := by
  obtain ⟨U,hU,hU1,e,he,he16,CB,hCB,CG,hCG,run⟩ :=
    strip2BG_prescribedSource hn hΛ heta heta1 A hA
  refine ⟨U,hU,hU1,e,he,he16,CB,hCB,?_⟩
  intro uIn hu V₀ hV₀ Ω₀ r₀ φ₀ hBG hExt c hCurve eps heps hepsB hRange
    t v V L a
  obtain ⟨K,J,O,G,XL,d,hMax,hJ,hK,hChart,hMixed,hTrace,hNeg,hO,hOpos,hO0,hRay,
    D,E,hDom,hEO,hER,hEF,hCover,hSol,hB,hG⟩ :=
    run uIn hu V₀ hV₀ Ω₀ r₀ φ₀ hBG hExt hCurve eps heps hepsB hRange
  exact ⟨K,J,O,G,XL,d,hMax,hJ,hK,hChart,hMixed,hTrace,hNeg,hO,hOpos,hO0,hRay,
    D,E,hDom,hEO,hER,hEF,hCover,hSol,hB⟩

/-- Graph node STRIP2-G (STRIP2-CLOSE §§3–4). On the prescribed
development the closed renormalized strip has G0–G4, both additional
lapse rows and the scalar, log-lapse and radius regularity. -/
theorem strip2G_prescribedSource {n : ℕ} {Λ eta : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0)
    (heta : 0 < eta) (heta1 : eta ≤ 1/(4*(n : ℝ))) (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, U ≤ 1 ∧ ∃ epsB > 0, epsB ≤ 1/16 ∧
    ∃ CG ≥ (1 : ℝ),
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
        |partialU Dw φw p| ≤ CG*|p.1|^(-1 : ℝ)) := by
  obtain ⟨U,hU,hU1,e,he,he16,CB,hCB,CG,hCG,run⟩ :=
    strip2BG_prescribedSource hn hΛ heta heta1 A hA
  refine ⟨U,hU,hU1,e,he,he16,CG,hCG,?_⟩
  intro uIn hu V₀ hV₀ Ω₀ r₀ φ₀ hBG hExt c hCurve eps heps hepsB hRange
    t v V L a
  obtain ⟨K,J,O,G,XL,d,hMax,hJ,hK,hChart,hMixed,hTrace,hNeg,hO,hOpos,hO0,hRay,
    D,E,hDom,hEO,hER,hEF,hCover,hSol,hB,hG⟩ :=
    run uIn hu V₀ hV₀ Ω₀ r₀ φ₀ hBG hExt hCurve eps heps hepsB hRange
  exact ⟨K,J,O,G,XL,d,hMax,hJ,hK,hChart,hMixed,hTrace,hNeg,hO,hOpos,hO0,hRay,
    D,E,hDom,hEO,hER,hEF,hCover,hG⟩

end CriticalCollapse.Prio12

module

public import CriticalCollapse.Proofs.BnChainB.SecondStripZeroOrderTransport
public import CriticalCollapse.Proofs.RrChainD.PrescribedMixedEstimates
public import CriticalCollapse.Proofs.RrChainD.StandingWholeConeMixed
public import CriticalCollapse.Proofs.RrChainD.PrescribedConeCarriers
public import CriticalCollapse.Proofs.Rrx294.CoordinateBounds
public import CriticalCollapse.Proofs.RiiOwnerC.ActualCurveData
public import CriticalCollapse.Proofs.BnChainB.PrescribedSecondStripBounds

@[expose] public section
namespace CriticalCollapse.BnChainB

open Set Elem NCData Rrx294 GammaCe RrChainA RrChainC RrChainD Geom LocRi191 Gcc258 DoubleNull
  B0 B0x287 BnChainA Eps290
open scoped ContDiff

/-- Graph node BNCD-H5 (LAST6-CLOSE §3.2, items 1–5).
The prescribed mixed development supplies the complete native weighted
rows. Its covered physical strip yields both the incoming estimates and
the dispersion estimates, which close the logarithmic bootstrap
inequalities needed by the full zeroth-order comparison. -/
theorem bncdH5_native_rows_on_prescribed_mixed {n : ℕ} {Λ eta : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0)
    (heta : 0 < eta) (heta1 : eta ≤ 1/(4*(n : ℝ))) (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, U ≤ 1 ∧ ∃ epsB > 0, epsB ≤ 1/16 ∧
    ∃ CG ≥ (1 : ℝ),
    ∀ uIn ∈ Ico (-U) 0, ∀ eps : ℝ,
      0 < eps → eps ≤ epsB → eps < eps1 uIn →
      ∀ V0 > (0 : ℝ),
      ∀ Ω₀ r₀ φ₀ : ℝ × ℝ → ℝ,
      (IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω₀ r₀ φ₀ ∧
        (∀ k : ℕ, ContDiffOn ℝ k (paperLapse n Ω₀) (b0D uIn) ∧
          ContDiffOn ℝ k (fun p => r₀ (toUV n p)) (b0D uIn) ∧
          ContDiffOn ℝ k (fun p => φ₀ (toUV n p)) (b0D uIn)) ∧
        ∀ u ∈ Ico uIn 0, r₀ (u,b0VGamma n u) = 0 ∧
          hawkingMass Λ (b0P n uIn V0) Ω₀ r₀ (u,b0VGamma n u) = 0 ∧
          φ₀ (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
          partialV (b0P n uIn V0) r₀ (u,b0VGamma n u) /
            (2*(n:ℝ)*|b0VGamma n u|^(2*(n:ℝ)-1)) = 1/2) →
      ∀ (I : NonCollapsingInteriorData (uEps eps) eps Λ)
        (E : NonCollapsingExteriorData I (epsilonSeam (b0c n) Λ eps) (epsilonVSeam n (b0c n) Λ eps) V0),
      let c := b0c n
      let t := uEps eps
      let v := epsilonSeam c Λ eps
      let V := epsilonVSeam n c Λ eps
      let S := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ S I.OmegaSq I.radius I.phi →
      HasCenterData S (phiCenterLog c) I.OmegaSq I.radius I.phi →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A I.OmegaSq I.radius I.phi →
      (∀ z ∈ Icc V 0, z < 0 → E.radius (t,z) = I.radius (Eiib299.chartW n (t,z))) →
      (∀ z ∈ Icc V 0, z < 0 → E.phi (t,z) = I.phi (Eiib299.chartW n (t,z))) →
      (∀ z ∈ Icc V 0, z < 0 →
        E.OmegaSq (t,z) = (2*(n : ℝ)*|z|^(2*(n : ℝ)-1))*I.OmegaSq (Eiib299.chartW n (t,z))) →
      ∀ {X η : ℝ} {XL : ℝ → ℝ × ℝ × ℝ}
        {Ωc rc φc : ℝ × ℝ → ℝ},
      let aCentre := phiCenterLog (cEps c eps)
      MixedData 3 Λ uIn t X η aCentre XL Ωc rc φc →
      ∀ (d : BackwardDevelopment 3 Λ (kM uIn t X) (dataM uIn t X)
        centerLine aCentre (fun p => Real.exp (mixedDatum t aCentre XL p).2.1)
          (fun p => (mixedDatum t aCentre XL p).1)
          (fun p => (mixedDatum t aCentre XL p).2.2)),
      IsMaximalBackwardDevelopment d →
      ∀ {ξ ξi : ℝ → ℝ},
      t < v → ξ V = v → ξ 0 ≤ X →
      IsIncrDiffeoOn 4 ξ ξi (Icc V 0) (Icc (ξ V) (ξ 0)) →
      (∀ w ∈ Icc t v,
        d.radius (t,w) = r₀ (t,b0Vchart n w) ∧
        d.scalar (t,w) = (1-eps)*φ₀ (t,b0Vchart n w)) →
      let map := fun p : ℝ × ℝ => (p.1,ξ p.2)
      let Ω := fun p : ℝ × ℝ => d.lapse (map p)*derivWithin ξ (Icc V 0) p.2
      let R := d.radius ∘ map
      let P := d.scalar ∘ map
      (∀ z ∈ Icc V 0, R (t,z) = E.radius (t,z)) →
      (∀ z ∈ Icc V 0, P (t,z) = (1-eps)*E.phi (t,z)) →
      Ω (t,V) = E.OmegaEpsSq (t,V) →
    let vE := V
    let a0 := c^2
    let T := |uEps eps|
    let γ := fun x => E.OmegaSq (uEps eps,x)/partialV E.domain E.radius (uEps eps,x)
    let w := tildeV eps a0 T γ
    let wE := w vE
    let fi := Function.invFunOn w (Icc vE 0)
    let Dw := Icc uIn t ×ˢ Icc wE 0
    let Ωw := fun p : ℝ × ℝ => Ω (p.1,fi p.2)*
      Real.exp (-coneLogJacobian E a0 (fi p.2))
    let rw := fun p : ℝ × ℝ => R (p.1,fi p.2)
    let φw := fun p : ℝ × ℝ => P (p.1,fi p.2)
    strip2 uIn t V ⊆ map ⁻¹' d.domain ∧
    IsDoubleNullSolution 3 Λ Dw Ωw rw φw ∧
    ∀ p ∈ Dw,
      |p.1|^a0/CG ≤ Ωw p ∧ Ωw p ≤ CG*|p.1|^a0 ∧ 0 ≤ rw p ∧
      |rw p-|p.1|/2| ≤ CG*|p.1|^(a0+2) ∧
      |partialV Dw rw p| ≤ CG*(|p.1|^(a0+2)+|p.2|^((2*n : ℕ)-1)) ∧
      |partialV Dw φw p| ≤ CG*(|p.1|^(a0+1)+|p.2|^((n : ℕ)-1)*|p.1|^(-(1/2 : ℝ))) ∧
      |partialV Dw (fun q => Real.log (Ωw q)) p| ≤
        CG*(|p.1|^(a0+1)+|p.2|^((n : ℝ)-1-(n : ℝ)/(a0+2))) := by
  let c := b0c n
  have hc := b0c_sq_eq n hn
  obtain ⟨UB,hUB,_,eB,heB,_,CB,hCB,CN,hCN,bRows⟩ :=
    strip2G_sourceBootstrap_onPrescribedMixed hn hΛ heta heta1 A hA
  obtain ⟨_,_,hz,_,_⟩ := strip2B_sourceExponents (eta := eta) hn hc
  have hPowers := strip2B_A3SourcePowers hn heta heta1
  change 0 < (6*(n : ℝ)⁻¹-((n : ℝ)⁻¹)^2)/4 ∧
    0 < (6*(n : ℝ)⁻¹-((n : ℝ)⁻¹)^2)/4-eta ∧ _ at hPowers
  have hMargin : 0 < 2-c^2*(c^2+1)-eta := hz ▸ hPowers.2.1
  obtain ⟨UM,hUM,_,mRows⟩ := strip2G_actualDispersionMargins hn hΛ hc hMargin hCB
  obtain ⟨UE,hUE,_,eE,heE,heE1,CG,hCG,eRows⟩ :=
    bncdH5_native_rows_from_physical_incoming hn hΛ hc A hA hCN.le
  let U := min (1/2) (min UB (min UM UE))
  let e := min eB (eE/2)
  have hU1 : U ≤ 1/2 := min_le_left _ _
  refine ⟨U,lt_min (by norm_num) (lt_min hUB (lt_min hUM hUE)),hU1.trans (by norm_num),
    e,lt_min heB (half_pos heE),
    ((min_le_right _ _).trans (half_le_self heE.le)).trans heE1,CG,hCG,?_⟩
  intro uIn huIn eps he hE he1 V0 hV0 Ω₀ r₀ φ₀ hBG I E c' t v V S hSol hCenter hCurve hR hF hO
    X η XL Ωc rc φc aCentre hData d hMax ξ ξi hv hEq hTop hξ hInteriorTrace
    map Ω R P hRadius hScalarData hCorner vE a0 T γ w wE fi Dw Ωw rw φw
  have hu1 : -1 < uIn := by linarith only [huIn.1,hU1]
  have hu : uIn < t := ((bn01_between_iff huIn.2 hu1 he).mpr he1).1
  have hVC : V < 0 := (rrP_actualVSeamUnit I E he).1
  have hInner := min_le_right (1/2 : ℝ) (min UB (min UM UE))
  have hUB' := hInner.trans (min_le_left UB (min UM UE))
  have hRest := hInner.trans (min_le_right UB (min UM UE))
  have admissible {Q : ℝ} (hQ : U ≤ Q) : uIn ∈ Ico (-Q) 0 :=
    ⟨(neg_le_neg hQ).trans huIn.1,huIn.2⟩
  have huB := admissible hUB'
  have huM := admissible (hRest.trans (min_le_left UM UE))
  have huE := admissible (hRest.trans (min_le_right UM UE))
  have hE' : eps < eE := (hE.trans (min_le_right eB (eE/2))).trans_lt (half_lt_self heE)
  obtain ⟨hCover,hs,hIncoming,hDisp⟩ :=
    bRows uIn huB eps he (hE.trans (min_le_left eB (eE/2))) he1 hu V0 hV0 Ω₀ r₀ φ₀ hBG
      I E hSol hCenter hCurve hR hF hO hData d hMax hv hEq hTop hξ hInteriorTrace
      hRadius hScalarData hCorner
  have hTrace := strip2G_prescribedOutgoingTrace E hVC hV0.le hu.le hs hRadius hScalarData hCorner
  obtain ⟨E',hDom,hΩ,hr,hφ,hDomE,hΩE,hrE,hφE,hG⟩ :=
    strip2G_realizeClosedStripCone E hVC hV0.le hs hu.le
      (fun V hV => (hTrace V hV).1) (fun V hV => (hTrace V hV).2.1)
      (fun V hV => (hTrace V hV).2.2)
  let G := strip2 uIn t V
  have hCover' : G ⊆ E'.domainEps := by rw [hDomE]
  have hR' (z : ℝ) (hz : z ∈ Icc V 0) (hz0 : z < 0) :
      E'.radius (t,z) = I.radius (Eiib299.chartW n (t,z)) := by rw [hr]; exact hR z hz hz0
  have hF' (z : ℝ) (hz : z ∈ Icc V 0) (hz0 : z < 0) :
      E'.phi (t,z) = I.phi (Eiib299.chartW n (t,z)) := by rw [hφ]; exact hF z hz hz0
  have hO' (z : ℝ) (hz : z ∈ Icc V 0) (hz0 : z < 0) :
      E'.OmegaSq (t,z) = (2*(n : ℝ)*|z|^(2*(n : ℝ)-1))*I.OmegaSq (Eiib299.chartW n (t,z)) := by
    rw [hΩ]
    exact hO z hz hz0
  have hLogs := mRows uIn huM eps he (hE'.le.trans heE1) hu 0 le_rfl I E'
    hSol hCenter hR' hO' hCover' (by
      intro p hp
      have hRow := hDisp p hp
      have hpV : p.2 ∈ Icc V 0 := hp.2.2
      dsimp only [stripInvGammaWeight,stripDvRA]
      rw [hG p.2 hpV,hDom,hr,hΩE,hrE]
      refine ⟨hRow.2.2.1,?_,?_⟩
      · simpa only [stripInvGammaWeight,add_comm] using hRow.2.2.2.2.2.1
      · simpa only [stripInvGammaWeight,stripDvRA,add_comm] using hRow.2.2.2.2.2.2)
  have hEst := eRows uIn huE eps he hE' he1 hu 0 le_rfl I E'
    hSol hCenter hCurve hR' hO' hF' hCover'
    (by simpa only [hDomE,hrE,hφE] using hIncoming) hLogs
  simp only [coneLogJacobian,hΩ,hr,hDom,hΩE,hrE,hφE] at hEst
  exact ⟨hCover,hEst⟩


/-- Graph node BNCD-H5 (LAST6-CLOSE §3.2). For the fixed admissible
background and compact perturbation interval, the prescribed mixed
development has all five bounds on the closed second strip in the
common BNC-01 chart. The source data and the prescribed development
are identified before the two chart transfers. -/
theorem bncdH5_prescribed_source {n : ℕ} {Λ eta : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0)
    (heta : 0 < eta) (heta1 : eta ≤ 1/(4*(n : ℝ))) :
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
    ∀ vStar < (0 : ℝ), ∀ εa εb εfam : ℝ,
    0 < εa → εb < εfam → εfam ≤ min epsB (eps1 uIn) →
    let a₀ := c^2
    let H := bnc01CommonCoordinate n vStar
    let F := fun eps V => ∫ z in (0 : ℝ)..V,
      (2*|uEps eps|^a₀/(Ω₀ (uEps eps,z)/partialV (b0P n uIn V₀) r₀ (uEps eps,z)))^(eps*(2-eps))
    let t₀ := (2 : ℝ)^(-(1/εa))
    ∃ K ≥ (1 : ℝ), ∃ B ≥ (1 : ℝ),
    let D₁ := CG*((1+B^((2*n : ℕ)-1))+
      (1+B^((n : ℕ)-1)*t₀^(-(1/2 : ℝ)))+
      (1+B^((n : ℝ)-1-(n : ℝ)/(a₀+2))))
    let M := stripConstant CG K t₀ a₀ D₁
    1 ≤ M ∧ ∀ eps ∈ Icc εa εb,
    let t := uEps eps
    let v := epsilonSeam c Λ eps
    let V := epsilonVSeam n c Λ eps
    let L := b0VGamma n t
    let a := phiCenterLog (cEps c eps)
    ∃ χ J O G : ℝ → ℝ, ∃ XL : ℝ → ℝ × ℝ × ℝ,
    let X := χ V₀
    ∃ d : BackwardDevelopment 3 Λ (kM uIn t X) (dataM uIn t X) centerLine a
      (fun p => Real.exp (mixedDatum t a XL p).2.1)
      (fun p => (mixedDatum t a XL p).1) (fun p => (mixedDatum t a XL p).2.2),
    IsMaximalBackwardDevelopment d ∧
    (∀ V, HasDerivAt χ (J V) V ∧ 0 < J V) ∧
    EqOn χ (GammaCe.inverseOutgoingChart n) (Icc L (b0VC n Λ t)) ∧
    IsIncrDiffeoOn 4 χ (Function.invFunOn χ (Icc L V₀)) (Icc L V₀) (Icc t X) ∧
    (∃ η > 0, MixedData 3 Λ uIn t X η a XL d.lapse d.radius d.scalar) ∧
    (∀ V ∈ Icc L V₀,
      d.radius (t,χ V) = r₀ (t,V) ∧ d.lapse (t,χ V)*J V = G V ∧
      d.scalar (t,χ V) = (1-eps)*φ₀ (t,V)) ∧
    (∀ V ∈ Ico L 0,
      G V = 2*(n:ℝ)*|V|^((2*n-1:ℕ):ℝ)*O (GammaCe.inverseOutgoingChart n V)) ∧
    ContDiffOn ℝ ∞ O (Ico t 0) ∧ (∀ x ∈ Ico t 0, 0 < O x) ∧ O t = 1 ∧
    (∀ x ∈ Ico t 0, HasDerivWithinAt (fun s => Real.log (O s))
      (interiorLapseCoefficient t eps (fun s => r₀ (t,b0Vchart n s))
        (fun s => φ₀ (t,b0Vchart n s)) x) (Ico t 0) x) ∧
    ∃ D : NonCollapsingInteriorData t eps Λ,
    ∃ E : NonCollapsingExteriorData D v V V₀,
    E.domain = b0P n uIn V₀ ∧ E.OmegaSq = Ω₀ ∧ E.radius = r₀ ∧ E.phi = φ₀ ∧
    let map := fun p : ℝ × ℝ => (p.1,χ p.2)
    let Ω := fun p : ℝ × ℝ => d.lapse (map p)*derivWithin χ (Icc V 0) p.2
    let R := d.radius ∘ map
    let P := d.scalar ∘ map
    let fi := Function.invFunOn (F eps) (Icc V 0)
    let Ωw := fun p : ℝ × ℝ => Ω (p.1,fi p.2)*Real.exp (-coneLogJacobian E a₀ (fi p.2))
    let rw := fun p : ℝ × ℝ => R (p.1,fi p.2)
    let φw := fun p : ℝ × ℝ => P (p.1,fi p.2)
    let W := Icc (H V) (H 0)
    let Q := Icc uIn t ×ˢ W
    let x := F eps ∘ Function.invFunOn H (Icc L V₀)
    let Ωξ := paperChartLapse W x Ωw
    let rξ := paperChartField x rw
    let φξ := paperChartField x φw
    strip2 uIn t V ⊆ map ⁻¹' d.domain ∧
    ∀ p ∈ Q, M⁻¹ ≤ Ωξ p ∧ Ωξ p ≤ M ∧ 0 ≤ rξ p ∧ rξ p ≤ M ∧
      |partialV Q rξ p|+|partialV Q φξ p|+
      |partialV Q (fun q => Real.log (Ωξ q)) p| ≤ M := by
  obtain ⟨A,hA,UA,hUA,curveRows⟩ := RiiOwnerC.actualSource_curveData n hn Λ hΛ
  obtain ⟨UM,hUM,_,HM⟩ := strip2G_standingWholeConeMixed n hn Λ hΛ
  obtain ⟨UT,hUT,eT,heT,heT16,HT⟩ := strip2G_sourceSeamBetween n hn hΛ
  obtain ⟨UE,hUE,hUE1,eE,heE,heE16,CG,hCG,HE⟩ :=
    bncdH5_native_rows_on_prescribed_mixed hn hΛ heta heta1 A hA
  obtain ⟨UC,hUC,HC⟩ := bncdH5_on_prescribed_second_strip_of_weighted_rows hn hΛ
  let U₀ := min UE (min UT (min UM UC))
  let U := min UA U₀
  let e := min eE eT
  refine ⟨U,lt_min hUA (lt_min hUE (lt_min hUT (lt_min hUM hUC))),
    ((min_le_right _ _).trans (min_le_left _ _)).trans hUE1,
    e,lt_min heE heT,(min_le_left _ _).trans heE16,CG,hCG,?_⟩
  intro uIn huIn V₀ hV₀ Ω₀ r₀ φ₀ hBG hExt c vStar hvStar εa εb εfam hεa hεb hFam a₀ H F t₀
  have huAbs : |uIn| ≤ U₀ :=
    (by rw [abs_of_neg huIn.2]; exact neg_le.mp huIn.1 : |uIn| ≤ U).trans (min_le_right _ _)
  have huA : uIn ∈ Ico (-UA) 0 :=
    ⟨(neg_le_neg (min_le_left UA U₀)).trans huIn.1,huIn.2⟩
  have huE : uIn ∈ Ico (-UE) 0 :=
    ⟨by
      have h := huAbs.trans (min_le_left UE _)
      rw [abs_of_neg huIn.2] at h
      exact neg_le.mp h,huIn.2⟩
  have hUC' : U₀ ≤ UC :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hFam' : εfam ≤ min (1/16 : ℝ) (eps1 uIn) := le_min
    ((hFam.trans (min_le_left _ _)).trans ((min_le_left _ _).trans heE16))
    (hFam.trans (min_le_right _ _))
  obtain ⟨K₀,hK₀,B,hB,hM,hCommon⟩ := HC (κ := kappaLN n (b0c n) Λ)
    huIn.2 (huAbs.trans hUC') hV₀.1 hBG hExt hεa hεb hFam' hvStar hCG
  refine ⟨K₀,hK₀,B,hB,hM,?_⟩
  intro eps heJ t v V L a
  have he : 0 < eps := hεa.trans_le heJ.1
  have heF : eps < εfam := heJ.2.trans_lt hεb
  have he1 := heF.trans_le (hFam.trans (min_le_right _ _))
  have heE' := heF.le.trans ((hFam.trans (min_le_left _ _)).trans (min_le_left _ _))
  have heT' := heF.le.trans ((hFam.trans (min_le_left _ _)).trans (min_le_right _ _))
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
    exact curveRows c (b0c_sq_eq n hn) uIn huA _ _ _ (hSol 2 le_rfl) hCD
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
  refine ⟨K,J,O,G,XL,d,hMax,hJ,hK,hChart,⟨η,hη,hMData⟩,hTrace,hNeg,hO,hOpos,hO0,hORay,
    D,E,hEDom,hEO,hER,hEF,hEst.1,?_⟩
  have hw : tildeV eps a₀ |t| (fun z => E.OmegaSq (t,z)/partialV E.domain E.radius (t,z)) = F eps := by
    rw [hEDom,hEO,hER]
    rfl
  have hwRows := hEst.2
  dsimp only at hwRows
  rw [hw] at hwRows
  exact hCommon eps heJ _ _ _ hwRows.1 hwRows.2

end CriticalCollapse.BnChainB

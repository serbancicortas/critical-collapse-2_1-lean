module

public import CriticalCollapse.Proofs.RrChainD.PrescribedMixedBootstrap
public import CriticalCollapse.Proofs.RrChainD.PhysicalIncomingEstimates
public import CriticalCollapse.Proofs.RrChainD.DispersionMargins
public import CriticalCollapse.Proofs.RrChainD.BootstrapConeRealization

@[expose] public section

namespace CriticalCollapse.RrChainD
open Set Elem NCData Rrx294 GammaCe RrChainA RrChainC Geom LocRi191 Gcc258 DoubleNull B0 B0x287

/-- STRIP2-CLOSE §§2–5 and STRIP2J-CLOSE §2. On the prescribed mixed
development, the renormalized closed strip satisfies G0–G4, S1, REG
and the J estimates. The standing data bound A precedes all cutoffs. -/
theorem strip2GJ_onPrescribedMixed {n : ℕ} {Λ eta : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0)
    (heta : 0 < eta) (heta1 : eta ≤ 1/(4*(n : ℝ))) (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, U ≤ 1 ∧ ∃ epsB > 0, epsB ≤ 1/16 ∧
    ∃ CG ≥ (1 : ℝ), ∃ CJ ≥ (1 : ℝ), ∃ CK > 0,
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
        |partialU Dw φw p| ≤ CG*|p.1|^(-1 : ℝ)) ∧
      (∀ p ∈ Dw,
        |partialV (Dw) (partialV (Dw) (partialV (Dw) Lw)) p| ≤
          CJ*T^(-(1/(4*m-2)))*(|p.1|^(3*a0+3)+|p.2|^(m-2-m/(a0+2))+|p.2|^(m-3)*T^(-(1 : ℝ)/2)) ∧
        |partialV (Dw) (partialV (Dw) (partialV (Dw) (partialV (Dw) rw))) p| ≤
          CJ*T^(-(1/(4*m-2)))*(|p.1|^(4*a0+5)+|p.1|^(a0+2)*|p.2|^(m-2-m/(a0+2))+|p.2|^(m-3)+
            (|p.1|^(a0+2)+|p.2|^(2*m-1))*|p.2|^(m-3)*T^(-(1 : ℝ)/2))) ∧
      ∀ epsA epsZ : ℝ, 0 < epsA → epsA ≤ epsZ → epsZ ≤ epsB → epsZ < eps1 uIn →
        eps ∈ Icc epsA epsZ → ∀ p ∈ Dw,
          |partialV Dw (partialV Dw (partialV Dw Lw)) p| +
          |partialV Dw (partialV Dw (partialV Dw (partialV Dw rw))) p| ≤
            CK*(2 : ℝ)^((n : ℝ)/((2*(n : ℝ)-1)*epsA)) ∧
          CK*(2 : ℝ)^((n : ℝ)/((2*(n : ℝ)-1)*epsA)) ≤ CK*(2 : ℝ)^(4/(7*epsA)) := by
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
  obtain ⟨UE,hUE,_,eE,heE,heE1,CG,hCG,CJ,hCJ,CK,hCK,eRows⟩ :=
    strip2GJ_fromPhysicalIncoming hn hΛ hc A hA hCN.le
  let U := min (1/2) (min UB (min UM UE))
  let e := min eB eE
  have hU1 : U ≤ 1/2 := min_le_left _ _
  refine ⟨U,lt_min (by norm_num) (lt_min hUB (lt_min hUM hUE)),hU1.trans (by norm_num),
    e,lt_min heB heE,(min_le_right _ _).trans heE1,CG,hCG,CJ,hCJ,CK,hCK,?_⟩
  intro uIn huIn eps he hE he1 V0 hV0 Ω₀ r₀ φ₀ hBG I E c' t v V S hSol hCenter hCurve hR hF hO
    X η XL Ωc rc φc aCentre hData d hMax ξ ξi hv hEq hTop hξ hInteriorTrace
    map Ω R P hRadius hScalarData hCorner vE a0 m T γ w wE fi Dw Ωw rw φw Lw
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
  have hE' := hE.trans (min_le_right eB eE)
  obtain ⟨hCover,hs,hIncoming,hDisp⟩ :=
    bRows uIn huB eps he (hE.trans (min_le_left eB eE)) he1 hu V0 hV0 Ω₀ r₀ φ₀ hBG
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
  have hLogs := mRows uIn huM eps he (hE'.trans heE1) hu 0 le_rfl I E'
    hSol hCenter hR' hO' hCover' (by
      intro p hp
      have hRow := hDisp p hp
      have hpV : p.2 ∈ Icc V 0 := hp.2.2
      dsimp only [stripInvGammaWeight,stripDvRA]
      rw [hG p.2 hpV,hDom,hr,hΩE,hrE]
      refine ⟨hRow.2.2.1,?_,?_⟩
      · simpa only [stripInvGammaWeight,add_comm] using hRow.2.2.2.2.2.1
      · simpa only [stripInvGammaWeight,stripDvRA,add_comm] using hRow.2.2.2.2.2.2)
  have hEst := eRows uIn huE eps he hE' he1 0 le_rfl I E'
    hSol hCenter hR' hCurve hF' hO' hCover'
    (by simpa only [hDomE,hrE,hφE] using hIncoming) hLogs
  simp only [coneLogJacobian,hΩ,hr,hDom,hΩE,hrE,hφE] at hEst
  refine ⟨hCover,hEst.1,fun p hp => ⟨(hEst.2 p hp).1,(hEst.2 p hp).2.1⟩,?_⟩
  intro epsA epsZ heA _ _ _ hJ p hp
  exact (hEst.2 p hp).2.2 epsA heA hJ.1

end CriticalCollapse.RrChainD

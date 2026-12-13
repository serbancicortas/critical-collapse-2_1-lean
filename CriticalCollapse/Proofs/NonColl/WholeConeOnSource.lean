module

public import CriticalCollapse.Proofs.NonColl.WholeConeTuple
public import CriticalCollapse.Proofs.NonColl.ConeRayIdentification
public import CriticalCollapse.Proofs.NonColl.LandedBackgroundJetCompatibility
public import CriticalCollapse.Proofs.BnChainA.LandedConeData

set_option autoImplicit false

@[expose] public section

namespace CriticalCollapse.NonColl
open Set Filter B0 B0x287 B0ChainB BnChainA CentreExt DoubleNull Elem Eps290 EpsChainA
open Gcc258 LocRi191 Gt36Q.Gluing
open scoped ContDiff

/-- Graph nodes P:non-collapsing-data-definition and
P:non-collapsing-data-definition#local-existence-near-corner (paper
L.2368–2383, VP-8): for the constructed Definition 6.1 cone, one common
double-null chart contains all the cone and centre data. In that chart
there is a solution near every data point and a maximal backward
development whose fields glue to the entire same-data regular-centre
future solution in the common chart. The construction applies to each
background with the source solution, regular centre, and exterior expansion
bound. The expansion coefficient is fixed before the uniform cone cutoffs. -/
theorem nonCollapsingDataDefinition_wholeConeDevelopment_onSource
    (n : ℕ) (hn : 4 ≤ n) (Λ κ : ℝ) (hΛ : Λ < 0) (hκ : 0 < κ) :
    ∃ U Vstar : ℝ, 0 < U ∧ 0 < Vstar ∧
    ∀ uIn V₀ : ℝ, |uIn| ≤ U → uIn < 0 → 0 < V₀ → V₀ ≤ Vstar →
    ∀ Ω₂ r φ : ℝ × ℝ → ℝ,
      (IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ω₂ r φ ∧
        (∀ k : ℕ, ContDiffOn ℝ k (paperLapse n Ω₂) (b0D uIn) ∧
          ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
          ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
        ∀ u ∈ Ico uIn 0, r (u,b0VGamma n u)=0 ∧
          hawkingMass Λ (b0P n uIn V₀) Ω₂ r (u,b0VGamma n u)=0 ∧
          φ (u,b0VGamma n u)=-b0c n*Real.log (-u) ∧
          partialV (b0P n uIn V₀) r (u,b0VGamma n u)/
            (2*(n:ℝ)*|b0VGamma n u|^(2*(n:ℝ)-1))=1/2) →
    (∀ p ∈ regionExt uIn V₀,
      κ/4*|p.1|^(b0c n^2+2) ≤ partialV (regionExt uIn V₀) r p) →
    ∃ εCap > 0, ∀ ε ∈ Ioo (0:ℝ) εCap,
      let t := uEps ε
      let VC := b0VC n Λ t
      let L := b0VGamma n t
      let c := b0c n
      let cε := (1-ε)*c
      ∃ K J O OB G : ℝ → ℝ, ∃ XL : ℝ → ℝ × ℝ × ℝ,
        let b := K VC
        let X := K V₀
        uIn < t ∧ t < b ∧ b < 0 ∧ b < X ∧
        (∀ V, HasDerivAt K (J V) V ∧ 0 < J V) ∧
        EqOn K (GammaCe.inverseOutgoingChart n) (Icc L VC) ∧
        IsIncrDiffeoOn 4 K (Function.invFunOn K (Icc L V₀)) (Icc L V₀) (Icc t X) ∧
        ContDiffOn ℝ ∞ O (Ico t 0) ∧ (∀ v ∈ Ico t 0, 0 < O v) ∧ O t = 1 ∧
        (∀ v ∈ Ico t 0, HasDerivWithinAt (fun s => Real.log (O s))
          (interiorLapseCoefficient t ε (fun s => r (t,b0Vchart n s))
            (fun s => φ (t,b0Vchart n s)) v) (Ico t 0) v) ∧
        (∀ other : ℝ → ℝ, (∀ v ∈ Ico t 0, 0 < other v) → other t = 1 →
          (∀ v ∈ Ico t 0, HasDerivWithinAt (fun s => Real.log (other s))
            (interiorLapseCoefficient t ε (fun s => r (t,b0Vchart n s))
              (fun s => φ (t,b0Vchart n s)) v) (Ico t 0) v) → EqOn other O (Ico t 0)) ∧
        ContDiffOn ℝ 3 OB (Icc VC V₀) ∧ (∀ V ∈ Icc VC V₀, 0 < OB V) ∧
        OB VC = 2*(n:ℝ)*|VC|^((2*n-1:ℕ):ℝ)*O (GammaCe.inverseOutgoingChart n VC) ∧
        (∀ V ∈ Icc VC V₀, HasDerivWithinAt (fun s => Real.log (OB s))
          (exteriorLapseCoefficient VC V₀ ε (fun s => r (t,s))
            (fun s => φ (t,s)) V) (Icc VC V₀) V) ∧
        (∀ other : ℝ → ℝ, (∀ V ∈ Icc VC V₀, 0 < other V) →
          other VC = 2*(n:ℝ)*|VC|^((2*n-1:ℕ):ℝ)*O (GammaCe.inverseOutgoingChart n VC) →
          (∀ V ∈ Icc VC V₀, HasDerivWithinAt (fun s => Real.log (other s))
            (exteriorLapseCoefficient VC V₀ ε (fun s => r (t,s))
              (fun s => φ (t,s)) V) (Icc VC V₀) V) → EqOn other OB (Icc VC V₀)) ∧
        (∀ V ∈ Ico L 0, G V = 2*(n:ℝ)*|V|^((2*n-1:ℕ):ℝ)*O (GammaCe.inverseOutgoingChart n V)) ∧
        EqOn G OB (Icc VC V₀) ∧
        (∀ V ∈ Icc 0 V₀, G V / bnTildeJacobian n uIn V₀ Ω₂ r ε V =
          |t|^(-ε*c^2*(2-ε))*Ω₂ (t,V)) ∧
        ContDiffOn ℝ 3 XL (Icc t X) ∧ ContDiffOn ℝ 4 (fun v => (XL v).1) (Icc t X) ∧
        (∀ v ∈ Icc t X, GtCore148.edgeRay (Icc t X) XL v = 0) ∧
        (∀ v ∈ Ioc t X, 0 < (XL v).1) ∧
        (∀ v ∈ Icc t X, 0 < derivWithin (fun ξ => (XL ξ).1) (Icc t X) v) ∧
        (∀ v ∈ Icc t b, (XL v).1 = r (toUV n (t,v)) ∧
          Real.exp (XL v).2.1 = O v ∧
          (XL v).2.2 = (1-ε)*φ (toUV n (t,v))) ∧
        (XL t).2.1 = 0 ∧
        (∀ V ∈ Icc L V₀, (XL (K V)).1 = r (t,V) ∧ Real.exp (XL (K V)).2.1 * J V = G V ∧
          (XL (K V)).2.2 = (1-ε)*φ (t,V)) ∧
        (∃ (N : Set (ℝ × ℝ)) (W R F : ℝ × ℝ → ℝ),
          IsBackwardSolution c ε Λ t N W R F
            (fun v => Real.exp (XL v).2.1) (fun v => (XL v).1) (fun v => (XL v).2.2) ∧
          ∀ p ∈ Geom.dataM uIn t X, N ∈ nhdsWithin p (Geom.kM uIn t X)) ∧
        ∃ m : BackwardDevelopment 3 Λ (Geom.kM uIn t X)
          (Geom.dataM uIn t X) centerLine (phiCenterLog cε)
          (fun p => Real.exp (mixedDatum t (phiCenterLog cε) XL p).2.1)
          (fun p => (mixedDatum t (phiCenterLog cε) XL p).1)
          (fun p => (mixedDatum t (phiCenterLog cε) XL p).2.2),
          IsMaximalBackwardDevelopment m ∧
          m.domain = backwardUnionDomain 3 Λ (Geom.kM uIn t X)
            (Geom.dataM uIn t X) centerLine (phiCenterLog cε)
            (fun p => Real.exp (mixedDatum t (phiCenterLog cε) XL p).2.1)
            (fun p => (mixedDatum t (phiCenterLog cε) XL p).1)
            (fun p => (mixedDatum t (phiCenterLog cε) XL p).2.2) ∧
          IsDoubleNullSolution 3 Λ m.domain m.lapse m.radius m.scalar ∧
          HasCenterData m.domain (phiCenterLog cε) m.lapse m.radius m.scalar ∧
          (∀ u ∈ Icc uIn t, m.scalar (u,u) = -cε * Real.log (-u)) ∧
          (∀ v ∈ Icc t X, m.lapse (t,v) = Real.exp (XL v).2.1 ∧
            m.radius (t,v) = (XL v).1 ∧ m.scalar (t,v) = (XL v).2.2) ∧
          (∀ (D : Set (ℝ × ℝ)) (ΩF rF φF : ℝ × ℝ → ℝ),
            IsDoubleNullSolution 3 Λ D ΩF rF φF →
            GluingRegularCentre Λ D ΩF rF →
            (∃ Q, IsOpen Q ∧ D = Q ∩ centreTriangle t X) →
            (∀ v ∈ Icc t X, (t,v) ∈ D ∧
              ΩF (t,v) = Real.exp (XL v).2.1 ∧ rF (t,v) = (XL v).1 ∧ φF (t,v) = (XL v).2.2) →
            ∃ Ω' r' φ' : ℝ × ℝ → ℝ,
              IsDoubleNullSolution 3 Λ (m.domain ∪ D) Ω' r' φ' ∧
              EqOn Ω' m.lapse m.domain ∧ EqOn Ω' ΩF D ∧
              EqOn r' m.radius m.domain ∧ EqOn r' rF D ∧
              EqOn φ' m.scalar m.domain ∧ EqOn φ' φF D) := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨UG,hUG,_,geom⟩ := nonCollapsingData_canonicalCone n hn Λ hΛ
  obtain ⟨UD,hUD,data⟩ := bn02_coneData_of_solution n hn Λ hΛ
  refine ⟨min UG UD/2,1,by positivity,one_pos,?_⟩
  intro uIn V₀ hu huIn hV₀ hVstar Ω₂ r φ hs hExpansion
  have hExt : ∀ p ∈ regionExt uIn V₀,
      κ/4*|p.1|^(b0c n^2+2) ≤ partialV (regionExt uIn V₀) r p ∧
      0 < κ/4*|p.1|^(b0c n^2+2) := by
    intro p hp
    exact ⟨hExpansion p hp, mul_pos (by positivity)
      (Real.rpow_pos_of_pos (abs_pos.mpr hp.2.1.ne) _)⟩
  have inG : uIn ∈ Ioo (-UG) 0 := by
    refine ⟨?_,huIn⟩
    have := hu.trans (div_le_div_of_nonneg_right (min_le_left UG UD) (by norm_num : (0:ℝ) ≤ 2))
    linarith [neg_abs_le uIn]
  have inD : uIn ∈ Ioo (-UD) 0 := by
    refine ⟨?_,huIn⟩
    have := hu.trans (div_le_div_of_nonneg_right (min_le_right UG UD) (by norm_num : (0:ℝ) ≤ 2))
    linarith [neg_abs_le uIn]
  have inV : V₀ ∈ Ioc 0 1 := ⟨hV₀,hVstar⟩
  obtain ⟨gcap,hgcap,geo⟩ := geom uIn inG V₀ inV
  obtain ⟨dcap,hdcap,cone⟩ := data uIn inD V₀ inV
  obtain ⟨hsPaper,hCentre⟩ :=
    nonCollapsingDataDefinition_smoothPaperBackground hn hΛ huIn hV₀ hs
  refine ⟨min gcap (min dcap 1),lt_min hgcap (lt_min hdcap one_pos),?_⟩
  intro ε hε t VC L c cε
  have hG : ε ∈ Ioo 0 gcap := ⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩
  have hD : ε ∈ Ioo 0 dcap := ⟨hε.1,hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hε₂ : ε < 2 := by
    have h₁ : ε < 1 := hε.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  obtain ⟨hat,ht,_,_,_,_,hLC,hC,hstart,_⟩ := geo ε hG
  obtain ⟨O,OB,R,P,G,ψ,hraw,_,⟨r0,_,O0⟩,⟨hScale,_,_⟩,_,cO,pO,dO,uO,cOB,pOB,OB0,dOB,uOB,_,_,_,cG,pG,gI,gE⟩ :=
    cone κ Ω₂ r φ hs hExt ε hD
  have hLI : L ∈ Icc L V₀ := ⟨le_rfl,(hLC.trans (hC.trans hV₀)).le⟩
  have rzero : r (t,L) = 0 := (hraw L hLI).1.symm.trans r0
  obtain ⟨crI,cφI,_,_,drI,drE,_,_,_⟩ := nonCollapsingData_backgroundTraces_of_fullInputs
    hn hΛ huIn hV₀ hs hExt (a := t) (VC := VC) ⟨hat.le,ht⟩ hC hstart
  have mapsV : MapsTo (fun V : ℝ => (t,V)) (Icc L V₀) (b0P n uIn V₀) :=
    fun V hV => ⟨hat.le,ht,hV.1,hV.2⟩
  have cR : ContDiffOn ℝ 4 (fun V => r (t,V)) (Icc L V₀) :=
    hs.1.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) mapsV
  have cP : ContDiffOn ℝ 3 (fun V => φ (t,V)) (Icc L V₀) :=
    hs.1.2.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) mapsV
  obtain ⟨dr,dG⟩ := nonCollapsingDataDefinition_wholeConeSourceRay hn1 ht hLC hC hV₀
    (cR.of_le (by norm_num)) (cP.of_le (by norm_num)) (crI.of_le (by norm_num))
    (cφI.of_le (by norm_num)) drI drE (cG.of_le (by norm_num)) pG pO dO dOB gI gE
  obtain ⟨K,J,XL,htb,hb,hbX,dK,eqK,chart,cXL,crXL,hRay,hPos,hNear,hL0,hWhole⟩ :=
    nonCollapsingDataDefinition_wholeConeTuple hn1 ht hLC hC hV₀
      cR cP cG pG rzero O0 gI dr dG
  have sub : centreTriangle uIn (K VC) ⊆ b0D uIn :=
    fun p hp => ⟨hp.1,hp.2.1,hp.2.2.trans_lt hb⟩
  have uT : UniqueDiffOn ℝ (centreTriangle uIn (K VC)) :=
    uniqueDiffOn_centreTriangle (hat.trans htb)
  have hsT : ∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (centreTriangle uIn (K VC))
      (paperLapse n Ω₂) (fun p => r (toUV n p)) (fun p => φ (toUV n p)) :=
    fun k hk => Model2.isDoubleNullSolution_mono (hsPaper k hk) sub uT
  have hcT := LocRi191.hasCenterData_restrict (hsPaper 2 (by norm_num)) hCentre sub uT
  have hRadiusTrace : EqOn (fun v => (XL v).1)
      ((fun V => r (t,V)) ∘ Function.invFunOn K (Icc L V₀)) (Icc t (K V₀)) := by
    intro v hv
    have h := hWhole _ (chart.mapsTo_inv hv)
    rw [chart.rightInvOn hv] at h
    exact h.1
  have hCone : ∀ v ∈ Icc t (K V₀),
      0 < derivWithin (fun ξ => (XL ξ).1) (Icc t (K V₀)) v := by
    intro v hv
    have hV := chart.mapsTo_inv hv
    have dh := (cR.differentiableOn (by norm_num) _ hV).hasDerivWithinAt
    have hcomp := dh.comp v (chart.symm.hasDerivWithinAt (by norm_num) hv) chart.mapsTo_inv
    rw [derivWithin_congr hRadiusTrace (hRadiusTrace hv),
      hcomp.derivWithin (chart.uniqueDiffOn' v hv)]
    exact mul_pos (dr _ hV) (chart.symm.derivWithin_pos (by norm_num) hv)
  have hGscale (V : ℝ) (hV : V ∈ Icc 0 V₀) :
      G V / bnTildeJacobian n uIn V₀ Ω₂ r ε V = |t|^(-ε*c^2*(2-ε))*Ω₂ (t,V) := by
    rw [gE V ⟨hC.le.trans hV.1,hV.2⟩]
    exact hScale V hV
  refine ⟨K,J,O,OB,G,XL,hat,htb,hb,hbX,dK,eqK,chart,cO,pO,O0,dO,uO,
    cOB,pOB,OB0,dOB,uOB,gI,gE,hGscale,cXL,crXL,hRay,hPos,hCone,hNear,hL0,hWhole,?_,?_⟩
  · exact nonCollapsingDataDefinition_fullConeNeighbourhood
      hat htb hb hΛ (b0Par_c_pos n hn).ne' hε.1 hε₂ hsT hcT hbX.le
      cXL crXL hRay hPos (fun v hv => (hNear v hv).1) (fun v hv => (hNear v hv).2.2) hL0
  · obtain ⟨m,hm,huEq,hsol,hcentre,hprofile,htrace,_⟩ :=
      nonCollapsingDataDefinition_fullConeData
        hat htb hb hΛ (b0Par_c_pos n hn).ne' hε.1 hε₂ hsT hcT hbX.le
        cXL crXL hRay hPos (fun v hv => (hNear v hv).1) (fun v hv => (hNear v hv).2.2) hL0
    refine ⟨m,hm,huEq,hsol,hcentre,hprofile,htrace,?_⟩
    intro D ΩF rF φF hF hReg hD hFcone
    obtain ⟨OL,hOL,hLeft⟩ := m.relativeOpen
    obtain ⟨OR,hOR,hRight⟩ := hD
    have hShape : Geom.kM uIn t (K V₀) = centreLeftPiece uIn t (K V₀) := by
      ext p
      change (uIn ≤ p.1 ∧ p.1 ≤ t ∧ p.1 ≤ p.2 ∧ p.2 ≤ K V₀) ↔
        (uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ K V₀) ∧ p.1 ≤ t
      tauto
    have hLeft' : m.domain = OL ∩ centreLeftPiece uIn t (K V₀) :=
      hLeft.trans (congrArg (fun S => OL ∩ S) hShape)
    have hOpenCone : ∀ v ∈ Icc t (K V₀), (t,v) ∈ OL ∩ OR := by
      intro v hv
      have hM : (t,v) ∈ m.domain := m.contains (Or.inr ⟨rfl,hv⟩)
      exact ⟨(hLeft' ▸ hM).1,(hRight ▸ (hFcone v hv).1).1⟩
    obtain ⟨geom⟩ := nonCollapsingData_relativeGluingGeometry hat (htb.trans hbX) hOL hOR hOpenCone
    rw [← hLeft',← hRight] at geom
    have hRegL := nonCollapsingDataDefinition_regularCentre hsol hcentre geom.segmentsL
    obtain ⟨Ω',r',φ',eΩL,eΩR,erL,erR,eφL,eφR,cΩ,cr,cφ⟩ :=
      MiscSmall.nonCollapsingData_agreementWithFutureDevelopment geom hsol hF hRegL hReg
        (fun v hv => (htrace v hv).1.trans (hFcone v hv).2.1.symm)
        (fun v hv => (htrace v hv).2.1.trans (hFcone v hv).2.2.1.symm)
        (fun v hv => (htrace v hv).2.2.trans (hFcone v hv).2.2.2.symm)
    exact ⟨Ω',r',φ',B0ChainA.glue_solution_of_field_agreement hsol hF
      ⟨eΩL,erL,eφL⟩ ⟨eΩR,erR,eφR⟩ cΩ cr cφ,eΩL,eΩR,erL,erR,eφL,eφR⟩

end CriticalCollapse.NonColl

module

public import CriticalCollapse.Proofs.NonColl.WholeConeDevelopment
public import CriticalCollapse.Proofs.RrChainD.MixedDataFromDevelopment

@[expose] public section

namespace CriticalCollapse.RrChainD
open Set B0 B0x287 B0ChainB BnChainA CentreExt DoubleNull Elem Eps290 EpsChainA
  Gcc258 Geom LocRi191 NCData NonColl Rrx294
open scoped ContDiff

/-- Definition 6.1 (L.2303–2328) and Definition 6.2 (L.2368–2383).
Construct the prescribed whole-cone mixed development for each fixed
background satisfying the B0 solution and exterior radius bounds. -/
theorem strip2G_standingWholeConeMixed (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, U ≤ 1/2 ∧
    ∀ uIn V₀ : ℝ, |uIn| ≤ U → uIn < 0 → 0 < V₀ → V₀ ≤ 1 →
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
      kappaLN n (b0c n) Λ/4*|p.1|^(b0c n^2+2) ≤ partialV (regionExt uIn V₀) r p ∧
      0 < kappaLN n (b0c n) Λ/4*|p.1|^(b0c n^2+2)) →
    ∀ ε ∈ Ioc (0:ℝ) (1/16), ε < eps1 uIn →
    let t := uEps ε
    let VC := b0VC n Λ t
    let L := b0VGamma n t
    let c := b0c n
    let a := phiCenterLog ((1-ε)*c)
    ∃ K J O G : ℝ → ℝ, ∃ XL : ℝ → ℝ × ℝ × ℝ,
      let X := K V₀
      ∃ m : BackwardDevelopment 3 Λ (kM uIn t X) (dataM uIn t X) centerLine a
        (fun p => Real.exp (mixedDatum t a XL p).2.1)
        (fun p => (mixedDatum t a XL p).1) (fun p => (mixedDatum t a XL p).2.2),
      IsMaximalBackwardDevelopment m ∧ HasCenterData m.domain a m.lapse m.radius m.scalar ∧
      uIn < t ∧ t < 0 ∧ t < K VC ∧ K VC < 0 ∧ K VC < X ∧
      (∀ V, HasDerivAt K (J V) V ∧ 0 < J V) ∧
      EqOn K (GammaCe.inverseOutgoingChart n) (Icc L VC) ∧
      IsIncrDiffeoOn 4 K (Function.invFunOn K (Icc L V₀)) (Icc L V₀) (Icc t X) ∧
      (∃ η > 0, MixedData 3 Λ uIn t X η a XL m.lapse m.radius m.scalar) ∧
      (∀ V ∈ Icc L V₀,
        m.radius (t,K V) = r (t,V) ∧ m.lapse (t,K V)*J V = G V ∧
        m.scalar (t,K V) = (1-ε)*φ (t,V)) ∧
      (∀ V ∈ Ico L 0,
        G V = 2*(n:ℝ)*|V|^((2*n-1:ℕ):ℝ)*O (GammaCe.inverseOutgoingChart n V)) ∧
      ContDiffOn ℝ ∞ O (Ico t 0) ∧ (∀ v ∈ Ico t 0, 0 < O v) ∧ O t = 1 ∧
      (∀ v ∈ Ico t 0, HasDerivWithinAt (fun s => Real.log (O s))
        (interiorLapseCoefficient t ε (fun s => r (t,b0Vchart n s))
          (fun s => φ (t,b0Vchart n s)) v) (Ico t 0) v) := by
  have hn1 : 1 ≤ n := by omega
  let K₀ := b0K n Λ ^ (-(1/(b0c n^2+1)))
  have hK₀ : 0 < K₀ := Real.rpow_pos_of_pos (b0K_pos n hΛ) _
  let U := min 1 K₀/2
  have hU : 0 < U := by dsimp only [U]; positivity
  have hU1 : U ≤ 1/2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  refine ⟨U,hU,hU1,?_⟩
  intro uIn V₀ hu huIn hV₀ _ Ω₂ r φ hs hExt ε hε hε1 t VC L c a
  have hu₁ : -1 < uIn := by rw [abs_of_neg huIn] at hu; linarith
  have hat := ((bn01_between_iff huIn hu₁ hε.1).mpr hε1).1
  have ht := uEps_neg hε.1
  have hsmall : |uIn| < K₀ := hu.trans_lt
    ((half_lt_self (lt_min one_pos hK₀)).trans_le (min_le_right _ _))
  have hStart := (b0Par_P1 n hn hΛ huIn).mpr hsmall t ⟨hat.le,ht⟩
  have hb₀ := b0vC_neg n hΛ ht
  have hLC : L < VC := (b0Vchart_lt_iff hn1 ht hb₀).mpr hStart
  have hC : VC < 0 := b0Vchart_neg hb₀
  have hInv : GammaCe.inverseOutgoingChart n VC = b0vC n Λ t := by
    rw [GammaCe.inverseOutgoingChart_eq_b0vOfV]
    have hi := b0Vchart_b0vOfV hn1 hC
    exact le_antisymm
      ((b0Vchart_le_iff hn1 (b0vOfV_neg hC) hb₀).mp hi.le)
      ((b0Vchart_le_iff hn1 hb₀ (b0vOfV_neg hC)).mp hi.symm.le)
  have hstart := hInv.symm ▸ hStart
  have hε₂ : ε < 2 := hε.2.trans_lt (by norm_num)
  obtain ⟨hsPaper,hCentre⟩ :=
    nonCollapsingDataDefinition_smoothPaperBackground hn hΛ huIn hV₀ hs
  obtain ⟨crI,cφI,crB,cφB,drI,drE,hRMatch,hφMatch,rzero⟩ :=
    nonCollapsingData_backgroundTraces_of_fullInputs hn hΛ huIn hV₀ hs hExt
      (a := t) (VC := VC) ⟨hat.le,ht⟩ hC hstart
  obtain ⟨_,_,O,OB,R,P,G,ψ,cO,pO,O0,dO,_,cOB,pOB,OB0,dOB,_,overlap,
    cRData,cPData,cG,pR,pG,R0,gIData,gEData,_,_,_,_,_⟩ :=
    nonCollapsingDataOnUEpsilonDefinition_of_sourceTraces hn1 hε.1 hC hV₀
      hstart crI cφI crB cφB drI drE hRMatch hφMatch rzero
  have gI : ∀ V ∈ Ico L 0,
      G V = 2*(n:ℝ)*|V|^((2*n-1:ℕ):ℝ)*O (GammaCe.inverseOutgoingChart n V) :=
    fun V hV => (gIData V hV).2.2
  have gE : EqOn G OB (Icc VC V₀) := fun V hV => (gEData V hV).2.2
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
  obtain ⟨m,hm,_,_,hcentre,_,htrace,_⟩ :=
    nonCollapsingDataDefinition_fullConeData
      hat htb hb hΛ (b0Par_c_pos n hn).ne' hε.1 hε₂ hsT hcT hbX.le
      cXL crXL hRay hPos (fun v hv => (hNear v hv).1) (fun v hv => (hNear v hv).2.2) hL0
  have hMixed := strip2GJ_mixedData_fromDevelopment hat ht (htb.trans hbX)
    cXL crXL hRay hPos m hcentre
  refine ⟨K,J,O,G,XL,m,hm,hcentre,hat,ht,htb,hb,hbX,dK,eqK,chart,hMixed,?_,
    gI,cO,pO,O0,dO⟩
  intro V hV
  obtain ⟨hR,hO,hP⟩ := hWhole V hV
  obtain ⟨hmO,hmR,hmP⟩ := htrace (K V) (chart.mapsTo hV)
  exact ⟨hmR.trans hR,(congrArg (fun z => z*J V) hmO).trans hO,hmP.trans hP⟩

end CriticalCollapse.RrChainD

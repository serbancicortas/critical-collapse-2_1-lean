module

public import CriticalCollapse.Proofs.CondCOV_NEGFAM.TerminalLapse
public import CriticalCollapse.Proofs.NonColl.WholeConeTuple
public import CriticalCollapse.Proofs.NonColl.ConeRayIdentification
public import CriticalCollapse.Proofs.NonColl.LandedBackgroundJetCompatibility
public import CriticalCollapse.Proofs.BnChainA.LandedConeData
public import CriticalCollapse.Proofs.FrontierBP.Background
public import CriticalCollapse.Proofs.BnChainA.CommonCoordinate

@[expose] public section

namespace CriticalCollapse.Cond

open Set Function B0 B0x287 BnChainA DoubleNull Elem FrontierBP Geom LocRi191

open B0ChainB CentreExt Eps290 EpsChainA Gcc258 NonColl
open scoped ContDiff

set_option autoImplicit false

/-- The landed corner construction gives the prescribed maximal member and all
three terminal traces needed by COV-V6 before the coverage conclusion is used. -/
theorem COV_NEGFAM_standing_member (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > (0 : ℝ), ∀ u V₀ : ℝ, |u| ≤ U → u < 0 → 0 < V₀ → V₀ ≤ 1 →
    ∃ δ > (0 : ℝ), ∀ Ω r φ : ℝ × ℝ → ℝ,
    IsB0Solution n Λ u V₀ Ω r φ →
    (∀ p ∈ regionExt u V₀, kappaLN n (b0c n) Λ / 4 * |p.1|^(b0c n^2+2) ≤
      partialV (regionExt u V₀) r p ∧ 0 < kappaLN n (b0c n) Λ / 4 * |p.1|^(b0c n^2+2)) →
    ∀ ε ∈ Ioo 0 δ,
    let t := uEps ε
    let a := phiCenterLog ((1-ε)*b0c n)
    let L := Icc (b0VGamma n t) V₀
    let DB := b0P n u V₀
    ∃ (K J : ℝ → ℝ) (XL : ℝ → ℝ × ℝ × ℝ),
      u < t ∧ t < 0 ∧
      (∀ V, HasDerivAt K (J V) V ∧ 0 < J V) ∧
      EqOn K (GammaCe.inverseOutgoingChart n) (Icc (b0VGamma n t) (b0VC n Λ t)) ∧
      IsIncrDiffeoOn 4 K (invFunOn K L) L (Icc t (K V₀)) ∧
      ∃ dev : BackwardDevelopment 3 Λ (kM u t (K V₀)) (dataM u t (K V₀)) centerLine a
        (fun p => Real.exp (Gcc258.mixedDatum t a XL p).2.1)
        (fun p => (Gcc258.mixedDatum t a XL p).1)
        (fun p => (Gcc258.mixedDatum t a XL p).2.2),
        IsMaximalBackwardDevelopment dev ∧ (∀ V ∈ L,
          dev.radius (t,K V) = r (t,V) ∧ dev.scalar (t,K V) = (1-ε)*φ (t,V) ∧
          dev.lapse (t,K V)*J V = (2:ℝ)^(ε*(2-ε)) *
            (Gt36.bondiGamma DB Ω r (t,V))^((1-ε)^2) * partialV DB r (t,V)) ∧
        ∀ V ∈ Icc 0 V₀, dev.lapse (t,K V) * J V / bnTildeJacobian n u V₀ Ω r ε V =
          |t|^(-ε * b0c n^2 * (2-ε)) * Ω (t,V) := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨UG,hUG,_,geom⟩ := nonCollapsingData_canonicalCone n hn Λ hΛ
  obtain ⟨UD,hUD,data⟩ := bn02_coneData_of_solution n hn Λ hΛ
  refine ⟨min UG UD/2,by positivity,?_⟩
  intro uIn V₀ hub huIn hV₀ hVstar
  have inG : uIn ∈ Ioo (-UG) 0 := by
    refine ⟨?_,huIn⟩
    have := hub.trans (div_le_div_of_nonneg_right (min_le_left UG UD) (by norm_num : (0:ℝ) ≤ 2))
    linarith [neg_abs_le uIn]
  have inD : uIn ∈ Ioo (-UD) 0 := by
    refine ⟨?_,huIn⟩
    have := hub.trans (div_le_div_of_nonneg_right (min_le_right UG UD) (by norm_num : (0:ℝ) ≤ 2))
    linarith [neg_abs_le uIn]
  have inV : V₀ ∈ Ioc 0 1 := ⟨hV₀,hVstar⟩
  obtain ⟨gcap,hgcap,geo⟩ := geom uIn inG V₀ inV
  obtain ⟨dcap,hdcap,cone⟩ := data uIn inD V₀ inV
  refine ⟨min gcap (min dcap 1),lt_min hgcap (lt_min hdcap one_pos),?_⟩
  intro Ω₂ r φ hs hExt
  obtain ⟨hsPaper,hCentre⟩ :=
    nonCollapsingDataDefinition_smoothPaperBackground hn hΛ huIn hV₀ hs
  intro ε hε t a I DB
  let VC := b0VC n Λ t
  let L := b0VGamma n t
  have hG : ε ∈ Ioo 0 gcap := ⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩
  have hD : ε ∈ Ioo 0 dcap := ⟨hε.1,hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hε₂ : ε < 2 := by
    have h₁ : ε < 1 := hε.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  obtain ⟨hat,ht,_,_,_,_,hLC,hC,hstart,_⟩ := geo ε hG
  obtain ⟨O,OB,R,P,G,ψ,hraw,_,⟨r0,_,O0⟩,⟨hScale,_,_⟩,_,cO,pO,dO,uO,cOB,pOB,OB0,dOB,uOB,_,_,_,cG,pG,gI,gE⟩ :=
    cone (kappaLN n (b0c n) Λ) Ω₂ r φ hs hExt ε hD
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
  obtain ⟨dev,hMax,_,_,_,_,hTop,_⟩ :=
    nonCollapsingDataDefinition_fullConeData
      hat htb hb hΛ (b0Par_c_pos n hn).ne' hε.1 hε₂ hsT hcT hbX.le
      cXL crXL hRay hPos (fun v hv => (hNear v hv).1) (fun v hv => (hNear v hv).2.2) hL0
  have hl : L < 0 := b0Vchart_neg ht
  have hWidth := hl.trans hV₀
  have hLeft : L ∈ I := ⟨le_rfl,hWidth.le⟩
  have hLine (V : ℝ) (hV' : V ∈ I) : (t,V) ∈ DB := ⟨hat.le,ht,hV'⟩
  have hSlope (V : ℝ) (hV' : V ∈ I) : 0 < partialV DB r (t,V) := by
    have h := dr V hV'
    rwa [(GammaCe.trace_hasDerivWithinAt hLine
      (hs.1.2.2.2.1.differentiableOn (by norm_num) _ (hLine V hV'))).derivWithin
      (uniqueDiffOn_Icc hWidth V hV')] at h
  have hTrace (V : ℝ) (hv : V ∈ I) := hTop (K V) (chart.mapsTo hv)
  have hr (V : ℝ) (hv : V ∈ I) := (hTrace V hv).2.1.trans (hWhole V hv).1
  have hφ (V : ℝ) (hv : V ∈ I) := (hTrace V hv).2.2.trans (hWhole V hv).2.2
  let jac := 2*(n:ℝ)*|L|^(2*(n:ℝ)-1)
  have hjac : 0 < jac := mul_pos (by positivity [show 0 < n by omega])
    (Real.rpow_pos_of_pos (abs_pos.mpr hl.ne) _)
  have hVertex := (hs.2.2 t ⟨hat.le,ht⟩).2.2.2
  change partialV DB r (t,L) / jac = 1/2 at hVertex
  have hsVertex := (div_eq_iff hjac.ne').mp hVertex
  have hLapse := (hCentre.2 (t,t) ⟨hat.le,le_rfl,ht⟩ rfl).2.2.2.2.1
  change Ω₂ (t,L) / jac = 1 at hLapse
  have hΓ : Gt36.bondiGamma DB Ω₂ r (t,L) = 2 := by
    apply (div_eq_iff (hSlope L hLeft).ne').mpr
    linarith only [hsVertex,(div_eq_iff hjac.ne').mp hLapse]
  have hCast : ((2*n-1 : ℕ) : ℝ) = 2*(n:ℝ)-1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2*n)]
    norm_num
  have hGleft : G L = jac := by
    have hi : GammaCe.inverseOutgoingChart n L = t := bnc01_power_inverse (by omega : 1 ≤ n) ht
    rw [gI L ⟨le_rfl,hl⟩,hi,O0,mul_one,hCast]
  have hAnchor : dev.lapse (t,K L) * J L =
      (2:ℝ)^(ε*(2-ε)) * (Gt36.bondiGamma DB Ω₂ r (t,L))^((1-ε)^2) * partialV DB r (t,L) := by
    rw [(hTrace L hLeft).1,(hWhole L hLeft).2.1,hGleft,hΓ,← Real.rpow_add (by norm_num : (0:ℝ)<2),
      show ε*(2-ε)+(1-ε)^2 = 1 by ring,Real.rpow_one,hsVertex]
    ring
  have hFull := COV_NEGFAM_terminal_lapse_from_label hWidth hLeft hs.1 dev.solution hLine
    (fun v hv => dev.contains (Or.inr ⟨rfl,hv⟩)) chart (fun V _ => dK V) hSlope hr hφ hAnchor
  refine ⟨K,J,XL,hat,ht,dK,eqK,chart,dev,hMax,(fun V hv => ⟨hr V hv,hφ V hv,hFull V hv⟩),?_⟩
  intro V hv
  have hV : V ∈ I := ⟨hl.le.trans hv.1,hv.2⟩
  rw [(hTrace V hV).1,(hWhole V hV).2.1,gE V ⟨hC.le.trans hv.1,hv.2⟩]
  exact hScale V hv

end CriticalCollapse.Cond

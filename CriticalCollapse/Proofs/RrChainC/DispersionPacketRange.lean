module

public import CriticalCollapse.Proofs.EpsChainA.CanonicalCone
public import CriticalCollapse.Proofs.Prio12.MixedRegionICoverage
public import CriticalCollapse.Proofs.RrChainC.FirstStripSourceIncomingRows
public import CriticalCollapse.Proofs.RrChainC.StripDispersionOnBackground

@[expose] public section
namespace CriticalCollapse.RrChainC

open Set Eps290 EpsChainA B0 B0x287 BnChainA DoubleNull Elem GammaCe Geom Gcc258
  LocRi191 NCData Prio12 Rrx294 RrChainA RrChainD
open scoped ContDiff

/-- STRIP2-B, STRIP2-CLOSE §2.1. The actual outgoing cone is available for the full BN-01 interval. -/
theorem strip2_canonicalConeOnPacketRange (n : ℕ) (hn : 4 ≤ n)
    (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, U ≤ 1 ∧ ∀ uIn ∈ Ioo (-U) (0 : ℝ), ∀ V0 ∈ Ioc (0 : ℝ) 1,
      ∀ eps ∈ Ioo (0 : ℝ) (eps1 uIn),
        uIn < uEps eps ∧ uEps eps < 0 ∧ |uEps eps| < 1 ∧
        |uEps eps|^(-2*eps) = 4 ∧
        uEps eps < b0vC n Λ (uEps eps) ∧ b0vC n Λ (uEps eps) < 0 ∧
        b0VGamma n (uEps eps) < b0VC n Λ (uEps eps) ∧
        b0VC n Λ (uEps eps) < 0 ∧
        uEps eps < GammaCe.inverseOutgoingChart n (b0VC n Λ (uEps eps)) ∧
        V0-b0VC n Λ (uEps eps) ≤ 2 := by
  let K := b0K n Λ ^ (-(1/(b0c n^2+1)))
  have hK : 0 < K := Real.rpow_pos_of_pos (b0K_pos n hΛ) _
  let U := min 1 K / 2
  have hU : 0 < U := by dsimp [U]; positivity
  have hU1 : U ≤ 1 := by dsimp [U]; linarith only [min_le_left (1 : ℝ) K]
  refine ⟨U,hU,hU1,?_⟩
  intro uIn huIn V0 hV0
  have hsmall : |uIn| < K := by
    rw [abs_of_neg huIn.2]
    have hh := min_le_right (1 : ℝ) K
    dsimp only [U] at huIn
    linarith only [huIn.1,hh,hK]
  have hP1 := (b0Par_P1 n hn hΛ huIn.2).mpr hsmall
  intro eps heps
  have hu1 : -1 < uIn := by linarith only [huIn.1,hU1]
  have haIn : uIn < uEps eps := ((bn01_between_iff huIn.2 hu1 heps.1).mpr heps.2).1
  have ha : uEps eps < 0 := uEps_neg heps.1
  have ha1 : |uEps eps| < 1 := by
    rw [abs_of_neg ha]
    linarith only [haIn,huIn.1,hU1]
  have hvc : uEps eps < b0vC n Λ (uEps eps) := hP1 _ ⟨haIn.le,ha⟩
  have hvc0 := b0vC_neg n hΛ ha
  have hV : b0VGamma n (uEps eps) < b0VC n Λ (uEps eps) :=
    (b0Vchart_lt_iff (by omega : 1 ≤ n) ha hvc0).mpr hvc
  have hVC0 := b0Vchart_neg (n := n) hvc0
  have hInv : GammaCe.inverseOutgoingChart n (b0VC n Λ (uEps eps)) =
      b0vC n Λ (uEps eps) := by
    rw [GammaCe.inverseOutgoingChart_eq_b0vOfV]
    have hi := b0Vchart_b0vOfV (by omega : 1 ≤ n) hVC0
    exact le_antisymm
      ((b0Vchart_le_iff (by omega) (b0vOfV_neg hVC0) hvc0).mp hi.le)
      ((b0Vchart_le_iff (by omega) hvc0 (b0vOfV_neg hVC0)).mp hi.symm.le)
  have hγ : -1 ≤ b0VGamma n (uEps eps) := by
    have hh := Real.rpow_le_one (abs_nonneg (uEps eps)) ha1.le (chartExp_pos (by omega : 1 ≤ n)).le
    change -1 ≤ -(|uEps eps|^(1/(2*(n : ℝ))))
    linarith only [hh]
  refine ⟨haIn,ha,ha1,bn01_abs_rpow_neg_two_eps heps.1,hvc,hvc0,hV,hVC0,?_,?_⟩
  · rwa [hInv]
  · linarith only [hV,hγ,hV0.2]

/-- STRIP2-B, STRIP2-CLOSE §2.1. The characteristic Raychaudhuri data retain the full BN-01 interval. -/
theorem strip2_sourceConeRayOnPacketRange (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∀ uIn ∈ Ioo (-U) (0 : ℝ), ∀ V0 ∈ Ioc (0 : ℝ) 1,
      ∀ (κ : ℝ) (Ω2 radius scalar : ℝ × ℝ → ℝ),
    ∀ (_hB0SOL :
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 radius scalar ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => radius (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => scalar (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        radius (u,b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω2 radius (u,b0VGamma n u) = 0 ∧
        scalar (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) radius (u,b0VGamma n u) /
          (2*(n : ℝ)*|b0VGamma n u|^(2*(n : ℝ)-1)) = 1/2)
    (_hB0EXTPOS : ∀ p ∈ regionExt uIn V0,
      κ/4*|p.1|^(b0c n^2+2) ≤ partialV (regionExt uIn V0) radius p ∧
        0 < κ/4*|p.1|^(b0c n^2+2)),
    ∀ eps ∈ Ioo (0 : ℝ) (eps1 uIn),
      let a := uEps eps
      let L := b0VGamma n a
      let S := Icc L V0
      uIn < a ∧ a < 0 ∧
      ∃ O R P G : ℝ → ℝ,
        (∀ V ∈ S, R V = radius (a,V) ∧ P V = (1-eps)*scalar (a,V)) ∧
        O a = 1 ∧
        (∀ V ∈ Ico L 0,
          G V = 2*(n : ℝ)*|V|^((2*n-1 : ℕ) : ℝ)*O (inverseOutgoingChart n V)) ∧
        ContDiffOn ℝ 4 R S ∧ ContDiffOn ℝ 3 P S ∧ ContDiffOn ℝ 3 G S ∧
        (∀ V ∈ S, 0 < G V) ∧ (∀ V ∈ S, 0 < derivWithin R S V) ∧
        ∀ V ∈ S, derivWithin (fun t => Real.log (G t)) S V * derivWithin R S V =
          derivWithin (derivWithin R S) S V + R V*(derivWithin P S V)^2 := by
  obtain ⟨U,hU,_,H⟩ := strip2_canonicalConeOnPacketRange n hn Λ hΛ
  refine ⟨U,hU,?_⟩
  intro uIn huIn V0 hV0
  intro κ Ω2 radius scalar hB0SOL hB0EXTPOS eps heps a L S
  obtain ⟨haIn,ha,_,_,_,_,hLVC,hVC,hstart,_⟩ := H uIn huIn V0 hV0 eps heps
  let VC := b0VC n Λ a
  let r := fun v => radius (a,b0Vchart n v)
  let p := fun v => scalar (a,b0Vchart n v)
  let rBar := fun V => radius (a,V)
  let pBar := fun V => scalar (a,V)
  change L < VC at hLVC
  change VC < 0 at hVC
  change a < inverseOutgoingChart n VC at hstart
  have hn1 : 1 ≤ n := by omega
  have hL : L < 0 := hLVC.trans hVC
  have hInv : inverseOutgoingChart n L = a := epsilonVertex_inverseChart hn1 heps.1
  obtain ⟨hr,hp,hrBar,hpBar,hrv,hrvBar,hrmatch,hpmatch,hrCenter⟩ :=
    nonCollapsingData_backgroundTraces_of_fullInputs hn hΛ huIn.2 hV0.1
      hB0SOL hB0EXTPOS ⟨haIn.le,ha⟩ hVC hstart
  obtain ⟨_,_,O,OB,R,P,G,_,_,hOp,hOa,hOd,_,_,_,_,hOBd,_,_,hR,hP,hG,hRv,hGp,_,
      hLtrace,hRtrace,_,_,_,_,_⟩ :=
    nonCollapsingDataOnUEpsilonDefinition_of_sourceTraces hn1 heps.1
      hVC hV0.1 hstart hr hp hrBar hpBar hrv hrvBar hrmatch hpmatch hrCenter
  refine ⟨haIn,ha,O,R,P,G,?_,hOa,fun V hV => (hLtrace V hV).2.2,hR,hP,hG,hGp,hRv,?_⟩
  · intro V hV
    by_cases hneg : V < 0
    · have h := hLtrace V ⟨hV.1,hneg⟩
      have hChart : b0Vchart n (inverseOutgoingChart n V) = V := by
        rw [inverseOutgoingChart_eq_b0vOfV]
        exact b0Vchart_b0vOfV hn1 hneg
      exact ⟨by simpa only [r,hChart] using h.1, by simpa only [p,hChart] using h.2.1⟩
    · exact ⟨(hRtrace V ⟨hVC.le.trans (le_of_not_gt hneg),hV.2⟩).1,
        (hRtrace V ⟨hVC.le.trans (le_of_not_gt hneg),hV.2⟩).2.1⟩
  · let k := inverseOutgoingChart n
    let J := outgoingJacobian n
    have hGlog : ContDiffOn ℝ 1 (fun V => Real.log (G V)) S :=
      (hG.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).log (fun V hV => (hGp V hV).ne')
    have hpc : ContDiffOn ℝ 1 (p ∘ k) (Ico L 0) := by
      obtain ⟨hk,hmap,_⟩ := inverseOutgoingChart_on_overlap hn1 hL hInv.ge
      exact (hp.of_le (by simp)).comp (hk.of_le (by norm_num)) hmap
    have hRayL := gtContDm6_negativeConeRay hn1 hL hInv.ge
      (hr.of_le (by simp)) (hp.of_le (by simp)) hrv hOp hOd
    refine gtContDm6_gluedConeRay hLVC hVC hV0.1.le
      (hR.of_le (by norm_num)) (hP.of_le (by norm_num)) hGlog hRv
      (rL := r ∘ k) (pL := fun V => (1-eps)*(p ∘ k) V)
      (gL := fun V => J V*O (k V))
      (rR := rBar) (pR := fun V => (1-eps)*pBar V) (gR := OB) ?_ hRtrace ?_ ?_
    · intro V hV
      simpa only [k,J,Function.comp_apply,outgoingJacobian_sourceFormula n hV.2] using hLtrace V hV
    · intro V hV
      simpa only [raychaudhuriCoefficient,sub_zero,one_mul,
        derivWithin_const_mul (1-eps) (hpc.differentiableOn (by norm_num) V hV)] using hRayL V hV
    · intro V hV
      have hd : derivWithin (fun v => (1-eps)*pBar v) (Icc VC V0) V =
          (1-eps)*derivWithin pBar (Icc VC V0) V :=
        derivWithin_const_mul (1-eps) (hpBar.differentiableOn (by norm_num) V hV)
      simp only [raychaudhuriCoefficient,sub_zero,one_mul,hd]
      simpa only [exteriorLapseCoefficient] using hOBd V hV

/-- STRIP2-B, STRIP2-CLOSE §2.1. The prescribed mixed development realizes the cone for the full BN-01 interval. -/
theorem strip2_mixedDataOnPacketRange
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∀ uIn ∈ Ioo (-U) (0 : ℝ), ∀ V0 ∈ Ioc (0 : ℝ) 1,
      ∀ (κ : ℝ) (Ω2 radius scalar : ℝ × ℝ → ℝ),
    ∀ (_hB0SOL :
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 radius scalar ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => radius (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => scalar (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        radius (u,b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω2 radius (u,b0VGamma n u) = 0 ∧
        scalar (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) radius (u,b0VGamma n u) /
          (2*(n : ℝ)*|b0VGamma n u|^(2*(n : ℝ)-1)) = 1/2)
    (_hB0EXTPOS : ∀ p ∈ regionExt uIn V0,
      κ/4*|p.1|^(b0c n^2+2) ≤ partialV (regionExt uIn V0) radius p ∧
        0 < κ/4*|p.1|^(b0c n^2+2)),
    HasCenterData (b0D uIn) (fun t => -b0c n*Real.log (-t))
      (paperLapse n Ω2) (fun p => radius (toUV n p)) (fun p => scalar (toUV n p)) →
    ∀ eps ∈ Ioo (0 : ℝ) (eps1 uIn),
    ∀ vEnd ∈ Ioo (uEps eps) (0 : ℝ),
      let a := uEps eps
      let L := b0VGamma n a
      ∃ vStar ∈ Ioo vEnd (0 : ℝ), ∃ O R P G : ℝ → ℝ,
        O a = 1 ∧
        (∀ V ∈ Icc L V0, R V = radius (a,V) ∧ P V = (1-eps)*scalar (a,V)) ∧
        (∀ V ∈ Ico L 0,
          G V = 2*(n : ℝ)*|V|^((2*n-1 : ℕ) : ℝ)*O (inverseOutgoingChart n V)) ∧
        let H := bnc01CommonCoordinate n vStar
        let X₂ := H V0
        let F := Function.invFunOn H (Icc L V0)
        let XL := fun ξ => (R (F ξ),Real.log (derivWithin F (Icc a X₂) ξ*G (F ξ)),P (F ξ))
        let a₀ := fun u => -((1-eps)*b0c n)*Real.log (-u)
        ∃ δ > 0, ∃ Ωc rc φc : ℝ × ℝ → ℝ,
          MixedData 3 Λ uIn a X₂ δ a₀ XL Ωc rc φc ∧
          ∃ d : BackwardDevelopment 3 Λ (kM uIn a X₂) (dataM uIn a X₂)
            centerLine a₀ (fun p => Real.exp (mixedDatum a a₀ XL p).2.1)
            (fun p => (mixedDatum a a₀ XL p).1) (fun p => (mixedDatum a a₀ XL p).2.2),
          IsMaximalBackwardDevelopment d := by
  obtain ⟨U,hU,H⟩ := strip2_sourceConeRayOnPacketRange n hn Λ hΛ
  refine ⟨U,hU,?_⟩
  intro uIn huIn V0 hV0
  intro κ Ω2 radius scalar hB0SOL hB0EXTPOS hc eps heps vEnd hvEnd a L
  obtain ⟨haIn,_,O,R,P,G,hdata,hO,hGneg,hR,hP,hG,hGp,hRv,hRay⟩ :=
    H uIn huIn V0 hV0 κ Ω2 radius scalar hB0SOL hB0EXTPOS eps heps
  obtain ⟨vStar,hvI⟩ := exists_between hvEnd.2
  refine ⟨vStar,hvI,O,R,P,G,hO,hdata,hGneg,?_⟩
  have ha : a < vStar := hvEnd.1.trans hvI.1
  have hs := (B0ChainB.paperChart_solutionAndPartialV hn huIn.2 hV0.1 hB0SOL.1).1
  obtain ⟨δ,hδ,Ωc,rc,φc,hM,_⟩ := bndO1_mixed_data_from_source_cone
    hn hΛ haIn ha hvI.2 ⟨hV0.1.le,le_rfl⟩ hs hc hdata hO hGneg hR hP hG hGp hRv hRay
  obtain ⟨d,hmax,_,_⟩ := Rm267.gtContM_of_data hΛ hM
  exact ⟨δ,hδ,Ωc,rc,φc,hM,d,hmax⟩

/-- STRIP2-B, STRIP2-CLOSE §2.1. The perturbed Region I is covered with a uniform cap intersected with the BN-01 interval. -/
theorem strip2_regionICoverageOnPacketRange
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ e > 0, ∀ uIn ∈ Ioo (-U) (0 : ℝ), ∀ V0 ∈ Ioc (0 : ℝ) 1,
      ∀ (κ : ℝ) (Ω2 radius scalar : ℝ × ℝ → ℝ),
    ∀ (_hB0SOL :
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 radius scalar ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => radius (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => scalar (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        radius (u,b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω2 radius (u,b0VGamma n u) = 0 ∧
        scalar (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) radius (u,b0VGamma n u) /
          (2*(n : ℝ)*|b0VGamma n u|^(2*(n : ℝ)-1)) = 1/2)
    (_hB0EXTPOS : ∀ p ∈ regionExt uIn V0,
      κ/4*|p.1|^(b0c n^2+2) ≤ partialV (regionExt uIn V0) radius p ∧
        0 < κ/4*|p.1|^(b0c n^2+2)),
    HasCenterData (b0D uIn) (fun t => -b0c n*Real.log (-t))
      (paperLapse n Ω2) (fun p => radius (toUV n p)) (fun p => scalar (toUV n p)) →
    ∀ eps ∈ Ioo (0 : ℝ) (min e (eps1 uIn)),
      let a := uEps eps
      let L := b0VGamma n a
      let vEnd := Rrx294.epsilonSeam (b0c n) Λ eps
      ∃ vStar ∈ Ioo vEnd (0 : ℝ), ∃ O R P G : ℝ → ℝ,
        O a = 1 ∧
        (∀ V ∈ Icc L V0, R V = radius (a,V) ∧ P V = (1-eps)*scalar (a,V)) ∧
        (∀ V ∈ Ico L 0,
          G V = 2*(n : ℝ)*|V|^((2*n-1 : ℕ) : ℝ)*O (inverseOutgoingChart n V)) ∧
        let H := bnc01CommonCoordinate n vStar
        let X₂ := H V0
        let F := Function.invFunOn H (Icc L V0)
        let XL := fun ξ => (R (F ξ),Real.log (derivWithin F (Icc a X₂) ξ*G (F ξ)),P (F ξ))
        let a₀ := fun u => -((1-eps)*b0c n)*Real.log (-u)
        ∃ δ > 0, ∃ Ωc rc φc : ℝ × ℝ → ℝ,
          MixedData 3 Λ uIn a X₂ δ a₀ XL Ωc rc φc ∧
          ∃ d : BackwardDevelopment 3 Λ (kM uIn a X₂) (dataM uIn a X₂)
            centerLine a₀ (fun p => Real.exp (mixedDatum a a₀ XL p).2.1)
            (fun p => (mixedDatum a a₀ XL p).1) (fun p => (mixedDatum a a₀ XL p).2.2),
          IsMaximalBackwardDevelopment d ∧
          let RI := regionIEps uIn a (b0c n) Λ eps
          RI ⊆ d.domain ∧ IsDoubleNullSolution 3 Λ RI d.lapse d.radius d.scalar ∧
          HasCenterData RI (phiCenterLog (cEps (b0c n) eps)) d.lapse d.radius d.scalar ∧
          (∃ M > 0, ∀ p ∈ RI, (p.2-p.1)/2 ≤ d.radius p ∧ d.lapse p ≤ M) ∧
          (∀ v ∈ Icc a vEnd, H (b0Vchart n v) = v ∧
            d.radius (a,v) = radius (a,b0Vchart n v) ∧
            d.scalar (a,v) = (1-eps)*scalar (a,b0Vchart n v)) := by
  obtain ⟨UM,hUM,HM⟩ := strip2_mixedDataOnPacketRange n hn Λ hΛ
  obtain ⟨UR,hUR,_,eR,heR,_,HR⟩ := strip2G_sourceRegionICoverage hn hΛ
  obtain ⟨US,hUS,eS,heS,heS16,HS⟩ := strip2G_sourceSeamBetween n hn hΛ
  let U := min UM (min UR (min US (1/2)))
  have hU1 : U ≤ 1/2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let e := min eR eS
  refine ⟨U,lt_min hUM (lt_min hUR (lt_min hUS (by norm_num))),e,lt_min heR heS,?_⟩
  intro uIn hu V0 hV0
  have hUM' : uIn ∈ Ioo (-UM) (0 : ℝ) :=
    ⟨(neg_le_neg (min_le_left _ _)).trans_lt hu.1,hu.2⟩
  have hUR' : uIn ∈ Ico (-UR) (0 : ℝ) :=
    ⟨(neg_le_neg ((min_le_right _ _).trans (min_le_left _ _))).trans hu.1.le,hu.2⟩
  have hu1 : -(1:ℝ) < uIn := by linarith only [hu.1,hU1]
  have huS : |uIn| ≤ US := by
    rw [abs_of_neg hu.2]
    exact (neg_lt.mp hu.1).le.trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  intro κ Ω r φ hB hExt hCentre eps he a L vEnd
  have heM' : eps ∈ Ioo (0 : ℝ) (eps1 uIn) :=
    ⟨he.1,he.2.trans_le (min_le_right _ _)⟩
  have heR' : eps ∈ Ioo (0 : ℝ) (min eR (eps1 uIn)) :=
    ⟨he.1,he.2.trans_le (min_le_min (min_le_left _ _) le_rfl)⟩
  have heS' : eps ≤ eS := he.2.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hut := ((bn01_between_iff hu.2 hu1 he.1).mpr
    (heR'.2.trans_le (min_le_right _ _))).1
  obtain ⟨hav,hvb,hb0,_,_⟩ := HS uIn hu.2 huS eps he.1 heS' hut
  have hv0 := hvb.trans hb0
  obtain ⟨vStar,hvStar,O,R,P,G,hO,hFields,hG,δ,hδ,Ωc,rc,φc,hMix,d,hMax⟩ :=
    HM uIn hUM' V0 hV0 κ Ω r φ hB hExt hCentre eps heM' vEnd ⟨hav,hv0⟩
  refine ⟨vStar,hvStar,O,R,P,G,hO,hFields,hG,δ,hδ,Ωc,rc,φc,hMix,d,hMax,?_⟩
  have hn1 : 1 ≤ n := by omega
  let H := bnc01CommonCoordinate n vStar
  let F := Function.invFunOn H (Icc L V0)
  have hMono : StrictMono H := (bnc01_common_smooth hn1 hvStar.2).2.1
  have hTop : vEnd ≤ H V0 := by
    rw [← bnc01_common_centre hn1 hvStar.2 hvStar.1.le]
    exact hMono.monotone ((b0Vchart_neg hv0).le.trans hV0.1.le)
  have hTrace (v : ℝ) (hv : v ∈ Icc a vEnd) :
      H (b0Vchart n v) = v ∧ d.radius (a,v) = r (a,b0Vchart n v) ∧
        d.scalar (a,v) = (1-eps)*φ (a,b0Vchart n v) := by
    have hvn := hv.2.trans_lt hv0
    have hV : b0Vchart n v ∈ Icc L V0 :=
      ⟨(b0Vchart_le_iff hn1 (uEps_neg he.1) hvn).mpr hv.1,
        (b0Vchart_neg hvn).le.trans hV0.1.le⟩
    have hChart : H (b0Vchart n v) = v :=
      bnc01_common_centre hn1 hvStar.2 (hv.2.trans hvStar.1.le)
    have hInv : F v = b0Vchart n v := by
      calc
        F v = F (H (b0Vchart n v)) := congrArg F hChart.symm
        _ = b0Vchart n v := hMono.injective.injOn.leftInvOn_invFunOn hV
    have hData : (a,v) ∈ dataM uIn a (H V0) := Or.inr ⟨rfl,hv.1,hv.2.trans hTop⟩
    have hr : d.radius (a,v) = R (F v) := by
      simpa only [mixedDatum, Prod.fst, show a = uEps eps from rfl, ite_true]
        using d.data.2.1 hData
    have hp : d.scalar (a,v) = P (F v) := by
      simpa only [mixedDatum, Prod.fst, Prod.snd, show a = uEps eps from rfl, ite_true]
        using d.data.2.2 hData
    exact ⟨hChart,(hr.trans (congrArg R hInv)).trans (hFields _ hV).1,
      (hp.trans (congrArg P hInv)).trans (hFields _ hV).2⟩
  have hRI := HR uIn hUR' V0 hV0.1 Ω r φ hB eps heR' (H V0) hTop _ hMix d hMax
    (fun v hv => (hTrace v hv).2)
  have hce : cEps (b0c n) eps ≠ 0 :=
    mul_ne_zero (by linarith only [heS'.trans heS16]) (b0Par_c_pos n hn).ne'
  have ha0 : a < 0 := uEps_neg he.1
  have hDiff := RrChainB.rr63Dc2I2_regionUniqueDiff hut ha0 hΛ hce hav
  have hSol := Model2.isDoubleNullSolution_mono d.solution hRI hDiff
  have hFullCentre := RrChainB.rr63Dc2I2_mixedFullCentre hΛ ha0 hMix d hMax
  have hRICentre := hasCenterData_restrict (gtContU_solution_two d.solution) hFullCentre hRI hDiff
  have hBg := (B0ChainB.paperChart_solutionAndPartialV hn hu.2 hV0.1 hB.1).1
  let Rb := fun p : ℝ × ℝ => r (toUV n p)
  have hbgCone (v : ℝ) (hv : v ∈ Icc a vEnd) : (a,v) ∈ b0D uIn :=
    ⟨hut.le,hv.1,hv.2.trans_lt hv0⟩
  have hdCone (v : ℝ) (hv : v ∈ Icc a vEnd) : (a,v) ∈ d.domain :=
    d.contains (Or.inr ⟨rfl,hv.1,hv.2.trans hTop⟩)
  have hConeEq : EqOn (fun v => d.radius (a,v)) (fun v => Rb (a,v)) (Icc a vEnd) :=
    fun v hv => (hTrace v hv).2.1
  have hCone (v : ℝ) (hv : v ∈ Icc a vEnd) : 1/2 ≤ partialV d.domain d.radius (a,v) := by
    have hD := trace_hasDerivWithinAt hdCone
      (d.solution.2.2.2.1.differentiableOn (by norm_num) _ (hdCone v hv))
    have hBdg := trace_hasDerivWithinAt hbgCone
      (hBg.2.2.2.1.differentiableOn (by norm_num) _ (hbgCone v hv))
    rw [(uniqueDiffOn_Icc hav v hv).eq_deriv _ hD (hBdg.congr_of_mem hConeEq hv)]
    have hSeg (s : ℝ) (hs : s ∈ Icc a v) : (s,v) ∈ b0D uIn :=
      ⟨hut.le.trans hs.1,hs.2,hv.2.trans_lt hv0⟩
    exact improveA3_partialV_lower (gtContU_solution_two hBg) hΛ.le hv.1 hSeg
      (fun s hs => (hCentre.1 (s,v) (hSeg s hs)).1)
      (hCentre.2 (v,v) (hSeg v ⟨hv.1,le_rfl⟩) rfl).1
  obtain ⟨hCompact,_⟩ := RrChainB.rr63Dc2I2_regionCompactPast ha0 hTop
  obtain ⟨M,hM⟩ := hCompact.bddAbove_image hSol.2.2.1.continuousOn
  refine ⟨hRI,hSol,hRICentre,⟨max M 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩,hTrace⟩
  intro p hp
  exact ⟨(RrChainB.rr63Dc2I2_mixedRadiusLower hΛ.le ha0 hTop d hCone p ⟨hRI hp,hp⟩).2,
    (hM ⟨p,hp,rfl⟩).trans (le_max_left _ _)⟩

/-- STRIP2-B, STRIP2-CLOSE §§2.2–2.7. The incoming rows hold throughout the stated parameter range with uniform coefficients. -/
theorem strip2_incomingRowsOnPacketRange
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ Cγ > 0, ∃ Cr > 0, ∃ Cu > 0, ∃ Cφ > 0, ∃ e > 0,
    ∀ uIn ∈ Ioo (-U) (0 : ℝ), ∀ V0 ∈ Ioc (0 : ℝ) 1,
      ∀ (κ : ℝ) (Ω2 radius scalar : ℝ × ℝ → ℝ),
    ∀ (_hB0SOL :
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 radius scalar ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => radius (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => scalar (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        radius (u,b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω2 radius (u,b0VGamma n u) = 0 ∧
        scalar (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) radius (u,b0VGamma n u) /
          (2*(n : ℝ)*|b0VGamma n u|^(2*(n : ℝ)-1)) = 1/2)
    (_hB0EXTPOS : ∀ p ∈ regionExt uIn V0,
      κ/4*|p.1|^(b0c n^2+2) ≤ partialV (regionExt uIn V0) radius p ∧
        0 < κ/4*|p.1|^(b0c n^2+2)),
    HasCenterData (b0D uIn) (fun t => -b0c n*Real.log (-t))
      (paperLapse n Ω2) (fun p => radius (toUV n p)) (fun p => scalar (toUV n p)) →
    ∀ eps ∈ Ioo (0 : ℝ) (min e (eps1 uIn)),
      let a := uEps eps
      let L := b0VGamma n a
      let vEnd := Rrx294.epsilonSeam (b0c n) Λ eps
      ∃ vStar ∈ Ioo vEnd (0 : ℝ), ∃ O R P G : ℝ → ℝ,
        O a = 1 ∧
        (∀ V ∈ Icc L V0, R V = radius (a,V) ∧ P V = (1-eps)*scalar (a,V)) ∧
        (∀ V ∈ Ico L 0,
          G V = 2*(n : ℝ)*|V|^((2*n-1 : ℕ) : ℝ)*O (inverseOutgoingChart n V)) ∧
        let H := bnc01CommonCoordinate n vStar
        let X₂ := H V0
        let F := Function.invFunOn H (Icc L V0)
        let XL := fun ξ => (R (F ξ),Real.log (derivWithin F (Icc a X₂) ξ*G (F ξ)),P (F ξ))
        let a₀ := fun u => -((1-eps)*b0c n)*Real.log (-u)
        ∃ δ > 0, ∃ Ωc rc φc : ℝ × ℝ → ℝ,
          MixedData 3 Λ uIn a X₂ δ a₀ XL Ωc rc φc ∧
          ∃ d : BackwardDevelopment 3 Λ (kM uIn a X₂) (dataM uIn a X₂)
            centerLine a₀ (fun p => Real.exp (mixedDatum a a₀ XL p).2.1)
            (fun p => (mixedDatum a a₀ XL p).1) (fun p => (mixedDatum a a₀ XL p).2.2),
          IsMaximalBackwardDevelopment d ∧
          let RI := regionIEps uIn a (b0c n) Λ eps
          RI ⊆ d.domain ∧ IsDoubleNullSolution 3 Λ RI d.lapse d.radius d.scalar ∧
          HasCenterData RI (phiCenterLog (cEps (b0c n) eps)) d.lapse d.radius d.scalar ∧
          (∃ M > 0, ∀ p ∈ RI, (p.2-p.1)/2 ≤ d.radius p ∧ d.lapse p ≤ M) ∧
          let P₀ := kM uIn a vEnd
          let S := firstStrip (b0c n) Λ uIn eps
          let cε := cEps (b0c n) eps
          P₀ ⊆ d.domain ∧ IsDoubleNullSolution 3 Λ S d.lapse d.radius d.scalar ∧
          (∀ p ∈ S,
            |d.radius p-|p.1|/2| ≤ Cr*|p.1|^(cε^2+2) ∧
            |partialU S d.radius p+1/2| ≤ Cu*|p.1|^2 ∧
            abs (partialU S d.scalar p-cε/|p.1|) ≤ Cφ*|p.1|^(1-alphaC cε) ∧
            |(d.lapse p/partialV S d.radius p)/gammaA cε Λ p-1| ≤ Cγ*|p.1|^(2-alphaC cε)) ∧
          (∀ v ∈ Icc a vEnd, H (b0Vchart n v) = v ∧
            d.radius (a,v) = radius (a,b0Vchart n v) ∧
            d.scalar (a,v) = (1-eps)*scalar (a,b0Vchart n v)) := by
  obtain ⟨UR,hUR,eR,heR,HR⟩ := strip2_regionICoverageOnPacketRange n hn Λ hΛ
  obtain ⟨US,hUS,eS,heS,_,Cγ,hCγ,Cr,hCr,Cu,hCu,Cφ,hCφ,HS⟩ :=
    rr64b1_prescribedIncomingRows hn hΛ
  refine ⟨min UR (min US 1),lt_min hUR (lt_min hUS one_pos),Cγ,hCγ,Cr,hCr,Cu,hCu,Cφ,hCφ, min eR eS, lt_min heR heS,?_⟩
  intro uIn hu V0 hV0
  have huR : uIn ∈ Ioo (-UR) 0 :=
    ⟨(neg_le_neg (min_le_left _ _)).trans_lt hu.1,hu.2⟩
  have huS : uIn ∈ Ico (-US) 0 :=
    ⟨(neg_le_neg ((min_le_right _ _).trans (min_le_left _ _))).trans hu.1.le,hu.2⟩
  intro κ Ωb rb φb hB hExt hCentre eps he t L vEnd
  have heR' : eps ∈ Ioo (0 : ℝ) (min eR (eps1 uIn)) :=
    ⟨he.1,he.2.trans_le (min_le_min (min_le_left _ _) le_rfl)⟩
  have heS' : eps ∈ Ioo (0 : ℝ) (min eS (eps1 uIn)) :=
    ⟨he.1,he.2.trans_le (min_le_min (min_le_right _ _) le_rfl)⟩
  obtain ⟨vStar,hvStar,O,R,P,G,hO,hFields,hG,δ,hδ,Ωc,rc,φc,hMix,d,hMax,hRI,hSol,hCI,hBounds,hTrace⟩ :=
    HR uIn huR V0 hV0 κ Ωb rb φb hB hExt hCentre eps heR'
  let H := bnc01CommonCoordinate n vStar
  let F := Function.invFunOn H (Icc L V0)
  let XL := fun ξ => (R (F ξ),Real.log (derivWithin F (Icc t (H V0)) ξ*G (F ξ)),P (F ξ))
  let a₀ := fun u => -((1-eps)*b0c n)*Real.log (-u)
  have hn1 : 1 ≤ n := by omega
  have hv0 := hvStar.1.trans hvStar.2
  have hEdge : H (b0Vchart n vEnd) = vEnd :=
    bnc01_common_centre hn1 hvStar.2 hvStar.1.le
  have hTop : vEnd ≤ H V0 := calc
    vEnd = H (b0Vchart n vEnd) := hEdge.symm
    _ ≤ H V0 := (bnc01_common_smooth hn1 hvStar.2).2.1.monotone
      ((b0Vchart_neg hv0).le.trans hV0.1.le)
  have hTraceI (v : ℝ) (hv : (t,v) ∈ regionIEps uIn t (b0c n) Λ eps) :
      d.radius (t,v) = rb (toUV n (t,v)) ∧ d.scalar (t,v) = (1-eps)*φb (toUV n (t,v)) :=
    (hTrace v ⟨hv.2.2.1,hv.2.2.2⟩).2
  have hSolI : IsDoubleNullSolution 3 Λ (regionIEps uIn t (b0c n) Λ eps) d.lapse d.radius d.scalar :=
    hSol
  obtain ⟨hP,hS,hRows⟩ := HS uIn huS V0 hV0.1 Ωb rb φb hB.1 hCentre eps heS' (H V0) δ
    hMix.u_lt hTop a₀ XL Ωc rc φc hMix d hMax hSolI.2.1 hRI hCI hTraceI
  exact ⟨vStar,hvStar,O,R,P,G,hO,hFields,hG,δ,hδ,Ωc,rc,φc,hMix,d,hMax,
    hRI,hSol,hCI,hBounds,hP,hS,hRows,hTrace⟩

/-- Graph node STRIP2-B, STRIP2-CLOSE §§2.1–2.10. The corrected dispersion bounds hold on the prescribed second strip with a uniform cap intersected with the BN-01 interval. -/
theorem strip2B_dispersionOnPacketRange (n : ℕ) (hn : 4 ≤ n) (Λ η A : ℝ)
    (hΛ : Λ < 0) (hη : 0 < η) (hη1 : η ≤ 1/(4*(n : ℝ))) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∃ epsB > 0, ∀ uIn ∈ Ico (-U) (0 : ℝ), ∀ V0 ∈ Ioc (0 : ℝ) 1,
      ∀ (κ : ℝ) (Ωb rb φb : ℝ × ℝ → ℝ),
      (IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ωb rb φb ∧
        (∀ k : ℕ,
          ContDiffOn ℝ k (paperLapse n Ωb) (b0D uIn) ∧
          ContDiffOn ℝ k (fun p => rb (toUV n p)) (b0D uIn) ∧
          ContDiffOn ℝ k (fun p => φb (toUV n p)) (b0D uIn)) ∧
        ∀ u ∈ Ico uIn 0,
          rb (u,b0VGamma n u) = 0 ∧
          hawkingMass Λ (b0P n uIn V0) Ωb rb (u,b0VGamma n u) = 0 ∧
          φb (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
          partialV (b0P n uIn V0) rb (u,b0VGamma n u) /
            (2*(n : ℝ)*|b0VGamma n u|^(2*(n : ℝ)-1)) = 1/2) →
      (∀ p ∈ regionExt uIn V0,
        κ/4*|p.1|^(b0c n^2+2) ≤ partialV (regionExt uIn V0) rb p ∧
        0 < κ/4*|p.1|^(b0c n^2+2)) →
      HasCenterData (b0D uIn) (fun t => -b0c n*Real.log (-t))
        (paperLapse n Ωb) (fun p => rb (toUV n p)) (fun p => φb (toUV n p)) →
      HasCurveCData (b0c n) Λ uIn (regionI (b0c n) Λ uIn) A (paperLapse n Ωb)
        (fun p => rb (toUV n p)) (fun p => φb (toUV n p)) →
      ∀ eps ∈ Ioo (0 : ℝ) (min epsB (eps1 uIn)),
        let c := b0c n
        let T := uEps eps
        let v := epsilonSeam c Λ eps
        let V := epsilonVSeam n c Λ eps
        let b := (cEps c eps)^2
        let m := (2*(n : ℝ)-1)*(1-eps)^2
        let S := strip2 uIn T V
        ∃ (I : NonCollapsingInteriorData T eps Λ)
          (E : NonCollapsingExteriorData I v V V0) (Ω r φ : ℝ × ℝ → ℝ),
          I.domain = b0D uIn ∧ I.OmegaSq = paperLapse n Ωb ∧
          I.radius = (fun p => rb (toUV n p)) ∧ I.phi = (fun p => φb (toUV n p)) ∧
          E.domain = b0P n uIn V0 ∧ E.OmegaSq = Ωb ∧ E.radius = rb ∧ E.phi = φb ∧
          (∀ w ∈ Icc V 0, Ω (T,w) = E.OmegaEpsSq (T,w) ∧
            r (T,w) = E.radiusEps (T,w) ∧ φ (T,w) = E.phiEps (T,w)) ∧
          IsDoubleNullSolution 3 Λ S Ω r φ ∧
          let gEnd := fun w => E.OmegaEpsSq (T,w)/partialV E.domainEps E.radiusEps (T,w)
          let rVEnd := fun w => partialV E.domain E.radius (T,w)
          let ψ := stripPsi T V φ
          ∀ p ∈ S, let γ := Ω p/partialV S r p
            0 < r p ∧ 0 < γ ∧ 0 < partialV S r p ∧
            ((∫ t in V..p.2, (partialV S ψ (p.1,t))^2) +
              (∫ s in p.1..T, ∫ t in V..p.2, |s|⁻¹*(partialV S ψ (s,t))^2) ≤
              C*|p.1|^(2+(4*(n : ℝ)-1)/(8*(n : ℝ)^2)-2*η)) ∧
            ((∫ s in p.1..T, |s|^(c^2)*(partialU S ψ (s,p.2))^2) ≤
              C*|p.1|^((5*(n : ℝ)-1)/(4*(n : ℝ)^2)-2*η)) ∧
            abs (|p.1|^b/γ-stripInvGammaWeight Λ b T gEnd p) ≤
              C*|p.1|^(2-alphaC c-η)*(|p.2|^m+|p.1|^(b+2)) ∧
            |partialV S r p-stripDvRA Λ b T gEnd rVEnd p| ≤
              C*|p.1|^(2-alphaC c-η)*(|p.2|^m+|p.1|^(b+2)) := by
  obtain ⟨U₁,hU₁,Cγ,hCγ,Cr,hCr,Cu,hCu,Cφ,hCφ,e₁,he₁,H₁⟩ := strip2_incomingRowsOnPacketRange n hn Λ hΛ
  let B := 1+Cγ+Cr+Cu+Cφ
  have hB : 1 ≤ B := by dsimp [B]; linarith
  obtain ⟨U₂,hU₂,e,he,he16,C,hC,H₂⟩ := strip2B_sourceDispersion hn hΛ hη hη1 hA hB
  obtain ⟨_,_,K₀,hK₀,hCoeff⟩ := rrP_uniformCurveCoefficient hn hΛ
  let U := min U₁ (min U₂ (min 1 (1/(2*K₀))))
  have hU : 0 < U := lt_min hU₁ (lt_min hU₂ (lt_min one_pos (by positivity)))
  refine ⟨U/2,by positivity,C,hC,min e₁ e,lt_min he₁ he,?_⟩
  intro uIn huHalf V0 hV0
  have huIn : uIn ∈ Ioo (-U) 0 := ⟨by linarith only [huHalf.1,hU],huHalf.2⟩
  have hu₁ : uIn ∈ Ioo (-U₁) 0 := ⟨(neg_le_neg (min_le_left _ _)).trans_lt huIn.1,huIn.2⟩
  have hu₂ : uIn ∈ Ico (-U₂) 0 :=
    ⟨(neg_le_neg ((min_le_right _ _).trans (min_le_left _ _))).trans huIn.1.le,huIn.2⟩
  have huAbs : |uIn| ≤ U := by rw [abs_of_neg huIn.2]; linarith only [huIn.1]
  have huOne : |uIn| ≤ 1 :=
    huAbs.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have huK : |uIn| ≤ 1/(2*K₀) :=
    huAbs.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  intro κ Ωb rb φb hBg hBgPos hCenter hCurve eps hε c T v V b m S
  have hε₁ : eps ∈ Ioo (0:ℝ) (min e₁ (eps1 uIn)) :=
    ⟨hε.1,hε.2.trans_le (min_le_min (min_le_left _ _) le_rfl)⟩
  have hε₂ : eps ≤ e := hε.2.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε16 := hε₂.trans he16
  have hn1 : 1 ≤ n := by omega
  have hc : c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) := b0c_sq_eq n hn
  have hcε : cEps c eps ≠ 0 := mul_ne_zero (by linarith) (b0Par_c_pos n hn).ne'
  obtain ⟨vStar,hvStar,O,R,P,G,hO,hRP,hG,τ,_,Ωc,rc,φc,hMix,d,hMax,
    _,_,_,_,hQ,hS₁,hRows,_⟩ := H₁ uIn hu₁ V0 hV0 κ Ωb rb φb hBg hBgPos hCenter eps hε₁
  have hu : uIn < T := hMix.u_lt
  have hT := uEps_neg hε.1
  have hSmall : curveCoeffEps c Λ eps*|uIn|^(b+1) < 1 := by
    have hp : |uIn|^(b+1) ≤ |uIn| := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr huIn.2.ne) huOne
        (show (1 : ℝ) ≤ b + 1 from le_add_of_nonneg_left (sq_nonneg (cEps c eps)))
    calc
      _ ≤ K₀*|uIn| := mul_le_mul ((hCoeff c eps hc hε.1.le hε16).2) hp (by positivity) hK₀.le
      _ ≤ K₀*(1/(2*K₀)) := mul_le_mul_of_nonneg_left huK hK₀.le
      _ = 1/2 := by field_simp
      _ < 1 := by norm_num
  have htv : T < v := (r63b3_mixedData_le_regionIEps hu.le hT hΛ hcε hSmall).1
  have hv0 := hvStar.1.trans hvStar.2
  have hV : V < 0 := b0Vchart_neg hv0
  have hq (w : ℝ) (hw : w < 0) : b0Vchart n (inverseOutgoingChart n w) = w := by
    rw [inverseOutgoingChart_eq_b0vOfV,b0Vchart_b0vOfV hn1 hw]
  have hVInv : inverseOutgoingChart n V = v := bnc01_power_inverse hn1 hv0
  have hRv := (EpsChainA.nonCollapsingData_backgroundTraces_of_fullInputs hn hΛ huIn.2 hV0.1
    hBg hBgPos ⟨hu.le,hT⟩ hV (hVInv.symm ▸ htv)).2.2.2.2.2.1
  obtain ⟨I,E,hID,hIΩ,hIR,hIP,hED,hEΩ,hER,hEP,hInt,hOut⟩ :=
    strip2B_prescribedConeFields hn hΛ.le hu htv hvStar.1 hvStar.2 hV0.1 hBg.1
      hCenter _ O G R P hO hG hRP hRv d
  obtain ⟨hSub,hIS,hIΩS,hIRS,hIPS,hKnown,hIn⟩ := strip2B_prescribedSeam hn1 hΛ hε.1
    hcε hu hSmall htv hvStar.1 hvStar.2 hV0.1.le d hQ hS₁ I hInt
  have hThese : ∀ p ∈ firstStrip c Λ uIn eps,
      |I.radiusEps p-|p.1|/2| ≤ B*|p.1|^(b+2) ∧
      |partialU (firstStrip c Λ uIn eps) I.radiusEps p+1/2| ≤ B*|p.1|^2 ∧
      abs (partialU (firstStrip c Λ uIn eps) I.phiEps p-cEps c eps/|p.1|) ≤
        B*|p.1|^(1-alphaEps c eps) ∧
      |(I.OmegaEpsSq p/partialV (firstStrip c Λ uIn eps) I.radiusEps p)/gammaA (cEps c eps) Λ p-1| ≤
        B*|p.1|^(2-alphaEps c eps) := by
    intro p hp
    rw [hIRS hp,partialU_congr hIRS hp,partialU_congr hIPS hp,hIΩS hp,partialV_congr hIRS hp]
    obtain ⟨hr,hru,hφ,hγ⟩ := hRows p hp
    have hCrB : Cr ≤ B := by dsimp [B]; linarith
    have hCuB : Cu ≤ B := by dsimp [B]; linarith
    have hCφB : Cφ ≤ B := by dsimp [B]; linarith
    have hCγB : Cγ ≤ B := by dsimp [B]; linarith
    exact ⟨hr.trans (mul_le_mul_of_nonneg_right hCrB (by positivity)),
      hru.trans (mul_le_mul_of_nonneg_right hCuB (by positivity)),
      hφ.trans (mul_le_mul_of_nonneg_right hCφB (by positivity)),
      hγ.trans (mul_le_mul_of_nonneg_right hCγB (by positivity))⟩
  have hW (w : ℝ) (hw : w < 0) :
      Eiib299.chartW n (T,w) = (T,inverseOutgoingChart n w) := by
    change (T,-|w|^(2*n)) = (T,-(-w)^(2*n))
    rw [abs_of_neg hw]
  have hr w (_ : w ∈ Icc V 0) (hw : w < 0) :
      E.radius (T,w) = I.radius (Eiib299.chartW n (T,w)) := by
    rw [hW w hw,hIR,hER]
    change rb (T,w) = rb (T,b0Vchart n (inverseOutgoingChart n w))
    rw [hq w hw]
  have hφ w (_ : w ∈ Icc V 0) (hw : w < 0) :
      E.phi (T,w) = I.phi (Eiib299.chartW n (T,w)) := by
    rw [hW w hw,hIP,hEP]
    change φb (T,w) = φb (T,b0Vchart n (inverseOutgoingChart n w))
    rw [hq w hw]
  have hΩ w (_ : w ∈ Icc V 0) (hw : w < 0) :
      E.OmegaSq (T,w) = (2*(n : ℝ)*|w|^(2*(n : ℝ)-1))*I.OmegaSq (Eiib299.chartW n (T,w)) := by
    rw [hW w hw,hIΩ,hEΩ]
    change Ωb (T,w) = (2*(n : ℝ)*|w|^(2*(n : ℝ)-1)) *
      (Ωb (T,b0Vchart n (inverseOutgoingChart n w))/
        (2*(n : ℝ)*|b0Vchart n (inverseOutgoingChart n w)|^(2*(n : ℝ)-1)))
    rw [hq w hw]
    have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hJ : (2*(n : ℝ)*|w|^(2*(n : ℝ)-1)) ≠ 0 :=
      (mul_pos (by positivity) (Real.rpow_pos_of_pos (abs_pos.mpr hw.ne) _)).ne'
    simpa only [mul_div_assoc] using (mul_div_cancel_left₀ (Ωb (T,w)) hJ).symm
  have hBgSol : IsDoubleNullSolution 2 Λ (b0D uIn) I.OmegaSq I.radius I.phi := by
    rw [← hID]
    exact gtContU_solution_two I.solution
  have hBgCentre : HasCenterData (b0D uIn) (phiCenterLog c) I.OmegaSq I.radius I.phi := by
    rw [hIΩ,hIR,hIP]
    exact hCenter
  have hBgCurve : HasCurveCData c Λ uIn (regionI c Λ uIn) A I.OmegaSq I.radius I.phi := by
    rw [hIΩ,hIR,hIP]
    exact hCurve
  let H := bnc01CommonCoordinate n vStar
  let K := fun p : ℝ × ℝ => (p.1,H p.2)
  let Ω := fun p => d.lapse (K p)*derivWithin H (Icc V 0) p.2
  let r := d.radius ∘ K
  let φ := d.scalar ∘ K
  have hSeam : T < H V := (show H V = v from bnc01_common_centre hn1 hvStar.2 hvStar.1.le).symm ▸ htv
  have hTop : H 0 ≤ H V0 := (bnc01_common_smooth hn1 hvStar.2).2.1.monotone hV0.1.le
  have hChart := (bnc01_common_compact_charts hn1 hvStar.2 hV).1
  have hOutgoing w (hw : w ∈ Icc V 0) : Ω (T,w) = E.OmegaEpsSq (T,w) ∧
      r (T,w) = E.radiusEps (T,w) ∧ φ (T,w) = E.phiEps (T,w) :=
    ⟨(hOut w hw).1.symm,(hOut w hw).2.1.symm,(hOut w hw).2.2.symm⟩
  have hFinal := H₂ hc hε.1 hε₂ hu₂ hu.le hV0.1.le I E hBgSol hBgCentre hBgCurve hr hΩ hφ
    hSub hIS hThese hMix d hMax hSeam hTop hChart hKnown hOutgoing hIn
  exact ⟨I,E,Ω,r,φ,hID,hIΩ,hIR,hIP,hED,hEΩ,hER,hEP,hOutgoing,hFinal.2.1,hFinal.2.2⟩

/-- Graph node P:region-ii-epsilon-part-2-proposition#bootstrap-dispersion, L.2672–2679. The full parameter range follows from STRIP2-B. -/
theorem bootstrapDispersionOnPacketRange (n : ℕ) (hn : 4 ≤ n) (Λ η A : ℝ)
    (hΛ : Λ < 0) (hη : 0 < η) (hη1 : η ≤ 1/(4*(n : ℝ))) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∃ epsB > 0, ∀ uIn ∈ Ico (-U) (0 : ℝ), ∀ V0 ∈ Ioc (0 : ℝ) 1,
      ∀ (κ : ℝ) (Ωb rb φb : ℝ × ℝ → ℝ),
      (IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ωb rb φb ∧
        (∀ k : ℕ,
          ContDiffOn ℝ k (paperLapse n Ωb) (b0D uIn) ∧
          ContDiffOn ℝ k (fun p => rb (toUV n p)) (b0D uIn) ∧
          ContDiffOn ℝ k (fun p => φb (toUV n p)) (b0D uIn)) ∧
        ∀ u ∈ Ico uIn 0,
          rb (u,b0VGamma n u) = 0 ∧
          hawkingMass Λ (b0P n uIn V0) Ωb rb (u,b0VGamma n u) = 0 ∧
          φb (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
          partialV (b0P n uIn V0) rb (u,b0VGamma n u) /
            (2*(n : ℝ)*|b0VGamma n u|^(2*(n : ℝ)-1)) = 1/2) →
      (∀ p ∈ regionExt uIn V0,
        κ/4*|p.1|^(b0c n^2+2) ≤ partialV (regionExt uIn V0) rb p ∧
        0 < κ/4*|p.1|^(b0c n^2+2)) →
      HasCenterData (b0D uIn) (fun t => -b0c n*Real.log (-t))
        (paperLapse n Ωb) (fun p => rb (toUV n p)) (fun p => φb (toUV n p)) →
      HasCurveCData (b0c n) Λ uIn (regionI (b0c n) Λ uIn) A (paperLapse n Ωb)
        (fun p => rb (toUV n p)) (fun p => φb (toUV n p)) →
      ∀ eps ∈ Ioo (0 : ℝ) (min epsB (eps1 uIn)),
        let c := b0c n
        let T := uEps eps
        let v := epsilonSeam c Λ eps
        let V := epsilonVSeam n c Λ eps
        let b := (cEps c eps)^2
        let m := (2*(n : ℝ)-1)*(1-eps)^2
        let S := strip2 uIn T V
        ∃ (I : NonCollapsingInteriorData T eps Λ)
          (E : NonCollapsingExteriorData I v V V0) (Ω r φ : ℝ × ℝ → ℝ),
          I.domain = b0D uIn ∧ I.OmegaSq = paperLapse n Ωb ∧
          I.radius = (fun p => rb (toUV n p)) ∧ I.phi = (fun p => φb (toUV n p)) ∧
          E.domain = b0P n uIn V0 ∧ E.OmegaSq = Ωb ∧ E.radius = rb ∧ E.phi = φb ∧
          (∀ w ∈ Icc V 0, Ω (T,w) = E.OmegaEpsSq (T,w) ∧
            r (T,w) = E.radiusEps (T,w) ∧ φ (T,w) = E.phiEps (T,w)) ∧
          IsDoubleNullSolution 3 Λ S Ω r φ ∧
          let gEnd := fun w => E.OmegaEpsSq (T,w)/partialV E.domainEps E.radiusEps (T,w)
          let rVEnd := fun w => partialV E.domain E.radius (T,w)
          let ψ := stripPsi T V φ
          ∀ p ∈ S, let γ := Ω p/partialV S r p
            0 < r p ∧ 0 < γ ∧ 0 < partialV S r p ∧
            ((∫ t in V..p.2, (partialV S ψ (p.1,t))^2) +
              (∫ s in p.1..T, ∫ t in V..p.2, |s|⁻¹*(partialV S ψ (s,t))^2) ≤
              C*|p.1|^(2+(4*(n : ℝ)-1)/(8*(n : ℝ)^2)-2*η)) ∧
            ((∫ s in p.1..T, |s|^(c^2)*(partialU S ψ (s,p.2))^2) ≤
              C*|p.1|^((5*(n : ℝ)-1)/(4*(n : ℝ)^2)-2*η)) ∧
            abs (|p.1|^b/γ-stripInvGammaWeight Λ b T gEnd p) ≤
              C*|p.1|^(2-alphaC c-η)*(|p.2|^m+|p.1|^(b+2)) ∧
            |partialV S r p-stripDvRA Λ b T gEnd rVEnd p| ≤
              C*|p.1|^(2-alphaC c-η)*(|p.2|^m+|p.1|^(b+2)) := by
  exact strip2B_dispersionOnPacketRange n hn Λ η A hΛ hη hη1 hA

end CriticalCollapse.RrChainC

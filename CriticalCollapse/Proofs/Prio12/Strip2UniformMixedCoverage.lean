module

public import CriticalCollapse.Proofs.Prio12.Strip2UniformCone
public import CriticalCollapse.Proofs.BnChainA.ActualCommonCone
public import CriticalCollapse.Proofs.B0ChainB.PaperChart
public import CriticalCollapse.Proofs.Rm267.RootM
public import CriticalCollapse.Proofs.RrChainD.SourceRegionICoverage
public import CriticalCollapse.Proofs.RrChainD.OutgoingTraceUniqueness
public import CriticalCollapse.Proofs.RrChainC.FirstStripPrescribedIncomingRows

@[expose] public section

namespace CriticalCollapse.Prio12

open Set B0 B0x287 Elem GammaCe BnChainA Geom Gcc258 LocRi191 Rrx294 RrChainD RrChainC NCData
open scoped ContDiff

/-- A source application of the mixed continuation datum at the perturbed
cone. The same physical radius, scalar and lapse witnesses supply the
mixed datum and determine the maximal mixed backward development. The
negative cutoff may be chosen above any admissible first-strip edge. -/
theorem strip2B_commonMixedDevelopmentAtEps1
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
        ContDiffOn ℝ 4 R (Icc L V0) ∧ ContDiffOn ℝ 3 P (Icc L V0) ∧
        ContDiffOn ℝ 3 G (Icc L V0) ∧ (∀ V ∈ Icc L V0, 0 < G V) ∧
        (∀ V ∈ Icc L V0, 0 < derivWithin R (Icc L V0) V) ∧
        (∀ V ∈ Icc L V0,
          derivWithin (fun v => Real.log (G v)) (Icc L V0) V * derivWithin R (Icc L V0) V =
            derivWithin (derivWithin R (Icc L V0)) (Icc L V0) V +
            R V*(derivWithin P (Icc L V0) V)^2) ∧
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
  obtain ⟨U,hU,H⟩ := strip2B_sourceConeRayAtEps1 n hn Λ hΛ
  refine ⟨U,hU,?_⟩
  intro uIn huIn V0 hV0
  have Hcap := H uIn huIn V0 hV0
  intro κ Ω2 radius scalar hB0SOL hB0EXTPOS hc eps heps vEnd hvEnd a L
  obtain ⟨haIn,_,O,R,P,G,hdata,hO,hGneg,hR,hP,hG,hGp,hRv,hRay⟩ :=
    Hcap κ Ω2 radius scalar hB0SOL hB0EXTPOS eps heps
  obtain ⟨vStar,hvI⟩ := exists_between hvEnd.2
  refine ⟨vStar,hvI,O,R,P,G,hO,hdata,hGneg,hR,hP,hG,hGp,hRv,hRay,?_⟩
  have ha : a < vStar := hvEnd.1.trans hvI.1
  have hs := (B0ChainB.paperChart_solutionAndPartialV hn huIn.2 hV0.1 hB0SOL.1).1
  obtain ⟨δ,hδ,Ωc,rc,φc,hM,_⟩ := bndO1_mixed_data_from_source_cone
    hn hΛ haIn ha hvI.2 ⟨hV0.1.le,le_rfl⟩ hs hc hdata hO hGneg hR hP hG hGp hRv hRay
  obtain ⟨d,hmax,_,_⟩ := Rm267.gtContM_of_data hΛ hM
  exact ⟨δ,hδ,Ωc,rc,φc,hM,d,hmax⟩

/-- STRIP2-B, GT-CONT §2.9, P₁: the prescribed mixed backward development
covers the perturbed Region I and realizes the negative outgoing radius
and scalar traces through the first-strip edge in the original chart. -/
theorem strip2B_sourceRegionIUniform
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ E > 0, ∀ uIn ∈ Ioo (-U) (0 : ℝ), ∀ V0 ∈ Ioc (0 : ℝ) 1,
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
    ∀ eps ∈ Ioo (0 : ℝ) (min E (eps1 uIn)),
      let a := uEps eps
      let L := b0VGamma n a
      let vEnd := Rrx294.epsilonSeam (b0c n) Λ eps
      ∃ vStar ∈ Ioo vEnd (0 : ℝ), ∃ O R P G : ℝ → ℝ,
        O a = 1 ∧
        (∀ V ∈ Icc L V0, R V = radius (a,V) ∧ P V = (1-eps)*scalar (a,V)) ∧
        (∀ V ∈ Ico L 0,
          G V = 2*(n : ℝ)*|V|^((2*n-1 : ℕ) : ℝ)*O (inverseOutgoingChart n V)) ∧
        ContDiffOn ℝ 4 R (Icc L V0) ∧ ContDiffOn ℝ 3 P (Icc L V0) ∧
        ContDiffOn ℝ 3 G (Icc L V0) ∧ (∀ V ∈ Icc L V0, 0 < G V) ∧
        (∀ V ∈ Icc L V0, 0 < derivWithin R (Icc L V0) V) ∧
        (∀ V ∈ Icc L V0,
          derivWithin (fun v => Real.log (G v)) (Icc L V0) V * derivWithin R (Icc L V0) V =
            derivWithin (derivWithin R (Icc L V0)) (Icc L V0) V +
            R V*(derivWithin P (Icc L V0) V)^2) ∧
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
  obtain ⟨UM,hUM,HM⟩ := strip2B_commonMixedDevelopmentAtEps1 n hn Λ hΛ
  obtain ⟨UR,hUR,_,eR,heR,_,HR⟩ := strip2G_sourceRegionICoverage hn hΛ
  obtain ⟨US,hUS,eS,heS,heS16,HS⟩ := strip2G_sourceSeamBetween n hn hΛ
  let U := min UM (min UR (min US (1/2)))
  have hU1 : U ≤ 1/2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨U,lt_min hUM (lt_min hUR (lt_min hUS (by norm_num))),min eR eS,lt_min heR heS,?_⟩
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
  have HM' := HM uIn hUM' V0 hV0
  intro κ Ω r φ hB hExt hCentre eps he a L vEnd
  have he1 := he.2.trans_le (min_le_right _ _)
  have heR' : eps ∈ Ioo (0:ℝ) (min eR (eps1 uIn)) :=
    ⟨he.1,he.2.trans_le (le_min ((min_le_left _ _).trans (min_le_left _ _))
      (min_le_right _ _))⟩
  have heS' : eps ≤ eS :=
    he.2.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hut := ((bn01_between_iff hu.2 hu1 he.1).mpr
    (heR'.2.trans_le (min_le_right _ _))).1
  obtain ⟨hav,hvb,hb0,_,_⟩ := HS uIn hu.2 huS eps he.1 heS' hut
  have hv0 := hvb.trans hb0
  obtain ⟨vStar,hvStar,O,R,P,G,hO,hFields,hG,hRcone,hPcone,hGc,hGpos,hRv,hRay,δ,hδ,Ωc,rc,φc,hMix,d,hMax⟩ :=
    HM' κ Ω r φ hB hExt hCentre eps ⟨he.1,he1⟩ vEnd ⟨hav,hv0⟩
  refine ⟨vStar,hvStar,O,R,P,G,hO,hFields,hG,hRcone,hPcone,hGc,hGpos,hRv,hRay,δ,hδ,Ωc,rc,φc,hMix,d,hMax,?_⟩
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

/-- RR-64-B1, GT-CONT §2.9, P₁. The mixed development constructed from
the prescribed background data covers the entire closed negative
triangle with the classical regularity of order three. The same
development realizes the outgoing trace through the first-strip edge, together with the permitted incoming rows. -/
theorem strip2B_uniformCoveredNegativeTriangle
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ E > 0, E ≤ 1/16 ∧ ∃ A ≥ (1 : ℝ), ∀ uIn ∈ Ioo (-U) (0 : ℝ), ∀ V0 ∈ Ioc (0 : ℝ) 1,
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
    ∀ eps ∈ Ioo (0 : ℝ) (min E (eps1 uIn)),
      let a := uEps eps
      let L := b0VGamma n a
      let vEnd := Rrx294.epsilonSeam (b0c n) Λ eps
      ∃ vStar ∈ Ioo vEnd (0 : ℝ), ∃ O R P G : ℝ → ℝ,
        O a = 1 ∧
        (∀ V ∈ Icc L V0, R V = radius (a,V) ∧ P V = (1-eps)*scalar (a,V)) ∧
        (∀ V ∈ Ico L 0,
          G V = 2*(n : ℝ)*|V|^((2*n-1 : ℕ) : ℝ)*O (inverseOutgoingChart n V)) ∧
        ContDiffOn ℝ 4 R (Icc L V0) ∧ ContDiffOn ℝ 3 P (Icc L V0) ∧
        ContDiffOn ℝ 3 G (Icc L V0) ∧ (∀ V ∈ Icc L V0, 0 < G V) ∧
        (∀ V ∈ Icc L V0, 0 < derivWithin R (Icc L V0) V) ∧
        (∀ V ∈ Icc L V0,
          derivWithin (fun v => Real.log (G v)) (Icc L V0) V * derivWithin R (Icc L V0) V =
            derivWithin (derivWithin R (Icc L V0)) (Icc L V0) V +
            R V*(derivWithin P (Icc L V0) V)^2) ∧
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
          P₀ ⊆ d.domain ∧ ContDiffOn ℝ 3 d.lapse P₀ ∧
          ContDiffOn ℝ 4 d.radius P₀ ∧ ContDiffOn ℝ 3 d.scalar P₀ ∧
          let S := firstStrip (b0c n) Λ uIn eps
          IsDoubleNullSolution 3 Λ S d.lapse d.radius d.scalar ∧
          (∀ p ∈ S,
            let c := b0c n
            let ce := cEps c eps
            |d.radius p-|p.1|/2| ≤ A*|p.1|^(ce^2+2) ∧
            |partialU S d.radius p+1/2| ≤ A*|p.1|^2 ∧
            abs (partialU S d.scalar p-ce/|p.1|) ≤ A*|p.1|^(1-alphaEps c eps) ∧
            |(d.lapse p/partialV S d.radius p)/gammaA ce Λ p-1| ≤ A*|p.1|^(2-alphaEps c eps)) ∧
          (∀ v ∈ Icc a vEnd, H (b0Vchart n v) = v ∧
            d.radius (a,v) = radius (a,b0Vchart n v) ∧
            d.scalar (a,v) = (1-eps)*scalar (a,b0Vchart n v)) := by
  obtain ⟨UR,hUR,eR,heR,HR⟩ := strip2B_sourceRegionIUniform n hn Λ hΛ
  obtain ⟨US,hUS,eS,heS,heS16,Cγ,hCγ,Cr,hCr,Cu,hCu,Cφ,hCφ,HS⟩ :=
    rr64b1_prescribedIncomingRows hn hΛ
  let A := 1+Cγ+Cr+Cu+Cφ
  refine ⟨min UR (min US 1),lt_min hUR (lt_min hUS one_pos),min eR eS,lt_min heR heS,
    (min_le_right _ _).trans heS16,A,by dsimp [A]; linarith,?_⟩
  intro uIn hu V0 hV0
  have huR : uIn ∈ Ioo (-UR) 0 :=
    ⟨(neg_le_neg (min_le_left _ _)).trans_lt hu.1,hu.2⟩
  have huS : uIn ∈ Ico (-US) 0 :=
    ⟨(neg_le_neg ((min_le_right _ _).trans (min_le_left _ _))).trans hu.1.le,hu.2⟩
  have HR' := HR uIn huR V0 hV0
  intro κ Ωb rb φb hB hExt hCentre eps he t L vEnd
  have heR' : eps ∈ Ioo (0:ℝ) (min eR (eps1 uIn)) :=
    ⟨he.1,he.2.trans_le (le_min ((min_le_left _ _).trans (min_le_left _ _))
      (min_le_right _ _))⟩
  have heS' : eps ∈ Ioo (0:ℝ) (min eS (eps1 uIn)) :=
    ⟨he.1,he.2.trans_le (le_min ((min_le_left _ _).trans (min_le_right _ _))
      (min_le_right _ _))⟩
  obtain ⟨vStar,hvStar,O,R,P,G,hO,hFields,hG,hRcone,hPcone,hGc,hGpos,hRv,hRay,δ,hδ,Ωc,rc,φc,hMix,d,hMax,hRI,hSol,hCI,hBounds,hTrace⟩ :=
    HR' κ Ωb rb φb hB hExt hCentre eps heR'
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
  obtain ⟨hP,hSolS,hRows⟩ := HS uIn huS V0 hV0.1 Ωb rb φb hB.1 hCentre eps heS' (H V0) δ
    hMix.u_lt hTop a₀ XL Ωc rc φc hMix d hMax hSolI.2.1 hRI hCI hTraceI
  refine ⟨vStar,hvStar,O,R,P,G,hO,hFields,hG,hRcone,hPcone,hGc,hGpos,hRv,hRay,
    δ,hδ,Ωc,rc,φc,hMix,d,hMax,hRI,hSol,hCI,hBounds,hP,?_,?_,?_,hSolS,?_,hTrace⟩
  · exact d.solution.2.2.1.mono hP
  · exact d.solution.2.2.2.1.mono hP
  · exact d.solution.2.2.2.2.1.mono hP
  · intro p hp
    obtain ⟨hr,hu,hphi,hgamma⟩ := hRows p hp
    refine ⟨hr.trans ?_,hu.trans ?_,hphi.trans ?_,hgamma.trans ?_⟩ <;>
      apply mul_le_mul_of_nonneg_right
    · dsimp [A]; linarith
    · positivity
    · dsimp [A]; linarith
    · positivity
    · dsimp [A]; linarith
    · positivity
    · dsimp [A]; linarith
    · positivity

end CriticalCollapse.Prio12

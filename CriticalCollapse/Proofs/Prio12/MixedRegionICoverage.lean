module

public import CriticalCollapse.Proofs.Prio12.MixedSourceDevelopment
public import CriticalCollapse.Proofs.RrChainD.SourceRegionICoverage
public import CriticalCollapse.Proofs.RrChainD.OutgoingTraceUniqueness

@[expose] public section

namespace CriticalCollapse.Prio12

open Set B0 B0x287 Elem GammaCe BnChainA Geom Gcc258 LocRi191 Rrx294 RrChainD NCData
open scoped ContDiff

/-- STRIP2-B, GT-CONT §2.9, P₁: the prescribed mixed backward development
covers the perturbed Region I and realizes the negative outgoing radius
and scalar traces through the first-strip edge in the original chart. -/
theorem strip2B_sourceRegionIInMixedDevelopment
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∀ uIn ∈ Ioo (-U) (0 : ℝ), ∀ V0 ∈ Ioc (0 : ℝ) 1,
      ∃ epsCap > 0, ∀ (κ : ℝ) (Ω2 radius scalar : ℝ × ℝ → ℝ),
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
    ∀ eps ∈ Ioo (0 : ℝ) epsCap,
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
  obtain ⟨UM,hUM,HM⟩ := gtContDm6_sourceCommonMixedDevelopment n hn Λ hΛ
  obtain ⟨UR,hUR,_,eR,heR,_,HR⟩ := strip2G_sourceRegionICoverage hn hΛ
  obtain ⟨US,hUS,eS,heS,heS16,HS⟩ := strip2G_sourceSeamBetween n hn hΛ
  let U := min UM (min UR (min US (1/2)))
  have hU1 : U ≤ 1/2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨U,lt_min hUM (lt_min hUR (lt_min hUS (by norm_num))),?_⟩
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
  obtain ⟨eM,heM,HM'⟩ := HM uIn hUM' V0 hV0
  let e := min eM (min eR (min eS (eps1 uIn)))
  have he1 : 0 < eps1 uIn := by
    unfold eps1
    apply one_div_pos.mpr
    apply Real.logb_pos (by norm_num)
    rw [lt_div_iff₀ (abs_pos.mpr hu.2.ne),one_mul,abs_of_neg hu.2]
    linarith only [hu1]
  refine ⟨e,lt_min heM (lt_min heR (lt_min heS he1)),?_⟩
  intro κ Ω r φ hB hExt hCentre eps he a L vEnd
  have heM' : eps ∈ Ioo (0:ℝ) eM := ⟨he.1,he.2.trans_le (min_le_left _ _)⟩
  have heR' : eps ∈ Ioo (0:ℝ) (min eR (eps1 uIn)) :=
    ⟨he.1,he.2.trans_le (le_min ((min_le_right _ _).trans (min_le_left _ _))
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))⟩
  have heS' : eps ≤ eS :=
    he.2.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hut := ((bn01_between_iff hu.2 hu1 he.1).mpr
    (heR'.2.trans_le (min_le_right _ _))).1
  obtain ⟨hav,hvb,hb0,_,_⟩ := HS uIn hu.2 huS eps he.1 heS' hut
  have hv0 := hvb.trans hb0
  obtain ⟨vStar,hvStar,O,R,P,G,hO,hFields,hG,δ,hδ,Ωc,rc,φc,hMix,d,hMax⟩ :=
    HM' κ Ω r φ hB hExt hCentre eps heM' vEnd ⟨hav,hv0⟩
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

/-- RR-64-A, identification on the part of the perturbed Region I
below the prescribed outgoing cone (RR-63A-CLOSE §3). The centre
solution is unique on each closed centre triangle, so its radius jet
and gamma agree there for any realization of the same centre datum. -/
theorem rr64A_regionIBelowConeUniqueness {uIn t c Λ eps : ℝ}
    {F : ℝ → ℝ} {Ω r φ Ω' r' φ' : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (ht : t < 0) :
    let RI := regionIEps uIn t c Λ eps
    IsDoubleNullSolution 3 Λ RI Ω r φ →
    IsDoubleNullSolution 3 Λ RI Ω' r' φ' →
    HasCenterData RI F Ω r φ → HasCenterData RI F Ω' r' φ' →
    ∀ p ∈ RI, p.2 ≤ t →
      Ω p = Ω' p ∧ r p = r' p ∧ φ p = φ' p ∧ partialV RI r p = partialV RI r' p := by
  intro RI hSol hSol' hCentre hCentre' p hp hpTop
  obtain ⟨_,hPast⟩ := RrChainB.rr63Dc2I2_regionCompactPast (uIn := uIn) (c := c)
    (eps := eps) (L := Λ) ht (le_rfl : vCurveEps c Λ eps t ≤ vCurveEps c Λ eps t)
  rcases hp.2.2.1.lt_or_eq with hOff | hAxis
  · let T := CentreExt.centreTriangle p.1 p.2
    have hT : T ⊆ RI := by
      intro q hq
      refine hPast.2 p hp q ⟨hp.1.trans hq.1,hq.2.1.trans (hq.2.2.trans hpTop),
        hq.2.1,hq.2.2.trans (hPast.1 hp).2.2.2⟩ ⟨hq.1,hq.2.2⟩
    have hUD := CentreExt.uniqueDiffOn_centreTriangle hOff
    have tri {O R P : ℝ × ℝ → ℝ}
        (hs : IsDoubleNullSolution 3 Λ RI O R P) (hc : HasCenterData RI F O R P) :
        P52gData.TriangleClass Λ p.1 p.2 F O R P := by
      have hS := Model2.isDoubleNullSolution_mono (gtContU_solution_two hs) hT hUD
      have hLine (s : ℝ) (hs : s ∈ Icc p.1 p.2) : (s,s) ∈ T := ⟨hs.1,le_rfl,hs.2⟩
      refine ⟨hS.2.2.1,hS.2.2.2.1.of_le (by norm_num),hS.2.2.2.2.1,
        hS.2.2.2.2.2.1,hS.2.2.2.2.2.2,?_,?_,?_,?_⟩
      · intro s hs
        exact (hc.1 _ (hT (hLine s hs))).2.mpr rfl
      · intro s hsI
        rw [Model2.partialV_subset hT hUD (hLine s hsI)
          (hs.2.2.2.1.differentiableOn (by norm_num) _ (hT (hLine s hsI)))]
        exact (hc.2 _ (hT (hLine s hsI)) rfl).1
      · intro s hs
        exact (hc.2 _ (hT (hLine s hs)) rfl).2.2.2.2.1
      · intro s hs
        exact (hc.2 _ (hT (hLine s hs)) rfl).2.1
    obtain ⟨hO,hR,hP⟩ := P52gData.stripUniq_triangle hΛ hOff (tri hSol hCentre) (tri hSol' hCentre')
    have hpT : p ∈ T := ⟨le_rfl,hOff.le,le_rfl⟩
    refine ⟨hO hpT,hR hpT,hP hpT,?_⟩
    rw [← Model2.partialV_subset hT hUD hpT (hSol.2.2.2.1.differentiableOn (by norm_num) _ hp),
        ← Model2.partialV_subset hT hUD hpT (hSol'.2.2.2.1.differentiableOn (by norm_num) _ hp)]
    exact DoubleNull.partialV_congr hR hpT
  · have hC := hCentre.2 p hp hAxis
    have hC' := hCentre'.2 p hp hAxis
    exact ⟨hC.2.2.2.2.1.trans hC'.2.2.2.2.1.symm,
      ((hCentre.1 p hp).2.mpr hAxis).trans (((hCentre'.1 p hp).2.mpr hAxis).symm),
      hC.2.1.trans hC'.2.1.symm,hC.1.trans hC'.1.symm⟩

/-- RR-64-A, identification on the complete compact perturbed Region I
(RR-63A-CLOSE §3). The two prescribed cone traces and the common
centre normalization determine the cone lapse by Raychaudhuri.
Mixed uniqueness on compact pasts then identifies the solution also
above the outgoing cone level. -/
theorem rr64A_regionIPrescribedUniqueness {uIn t c Λ eps : ℝ}
    {F : ℝ → ℝ} {Ω r φ Ω' r' φ' : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (ht : t < 0) (hut : uIn ≤ t)
    (hTop : t < vCurveEps c Λ eps t) :
    let b := vCurveEps c Λ eps t
    let RI := regionIEps uIn t c Λ eps
    IsDoubleNullSolution 3 Λ RI Ω r φ →
    IsDoubleNullSolution 3 Λ RI Ω' r' φ' →
    HasCenterData RI F Ω r φ → HasCenterData RI F Ω' r' φ' →
    (∀ v ∈ Icc t b, r (t,v) = r' (t,v)) →
    (∀ v ∈ Icc t b, φ (t,v) = φ' (t,v)) →
    (∀ v ∈ Icc t b, 0 < partialV RI r' (t,v)) →
    ∀ p ∈ RI, Ω p = Ω' p ∧ r p = r' p ∧ φ p = φ' p := by
  intro b RI hSol hSol' hCentre hCentre' hR hP hV p hp
  by_cases hpLow : p.2 ≤ t
  · obtain ⟨hO,hR',hP',_⟩ := rr64A_regionIBelowConeUniqueness hΛ ht hSol hSol' hCentre hCentre' p hp hpLow
    exact ⟨hO,hR',hP'⟩
  have htp := lt_of_not_ge hpLow
  obtain ⟨_,hPast⟩ := RrChainB.rr63Dc2I2_regionCompactPast (uIn := uIn) (c := c)
    (eps := eps) (L := Λ) ht (le_rfl : vCurveEps c Λ eps t ≤ vCurveEps c Λ eps t)
  have hCone (v : ℝ) (hv : v ∈ Icc t b) : (t,v) ∈ RI :=
    ⟨hut,le_rfl,hv.1,hv.2⟩
  have hAxis := hCone t ⟨le_rfl,hTop.le⟩
  have hΩ0 : Ω (t,t) = Ω' (t,t) :=
    (hCentre.2 (t,t) hAxis rfl).2.2.2.2.1.trans
      (hCentre'.2 (t,t) hAxis rfl).2.2.2.2.1.symm
  have hO := strip2G_outgoingLapse_unique hTop hSol hSol' hCone hCone hR hP hV hΩ0
  have hpTop : p.2 ≤ b := (hPast.1 hp).2.2.2
  rcases hp.2.1.lt_or_eq with hpu | hpu
  · let Q := kM p.1 t p.2
    have hQ := gtContU_uniqueDiff_kM hpu htp
    have hSub : Q ⊆ RI := fun q hq =>
      hPast.2 p hp q ⟨hp.1.trans hq.1,hq.2.1,hq.2.2.1,hq.2.2.2.trans hpTop⟩
        ⟨hq.1,hq.2.2.2⟩
    have cData {O R P : ℝ × ℝ → ℝ}
        (hs : IsDoubleNullSolution 3 Λ RI O R P) (hc : HasCenterData RI F O R P)
        (s : ℝ) (hsI : s ∈ Icc p.1 t) :
        R (s,s) = 0 ∧ partialV Q R (s,s) = 1/2 ∧ O (s,s) = 1 ∧ P (s,s) = F s := by
      have hsQ : (s,s) ∈ Q := ⟨hsI.1,hsI.2,le_rfl,hsI.2.trans htp.le⟩
      have hsRI := hSub hsQ
      have hd := hc.2 (s,s) hsRI rfl
      refine ⟨(hc.1 (s,s) hsRI).2.mpr rfl,?_,hd.2.2.2.2.1,hd.2.1⟩
      rw [Model2.partialV_subset hSub hQ hsQ (hs.2.2.2.1.differentiableOn (by norm_num) _ hsRI)]
      exact hd.1
    have pos {O R P : ℝ × ℝ → ℝ} (hc : HasCenterData RI F O R P)
        (q : ℝ × ℝ) (hq : q ∈ Q) (hOff : q ∉ centerLine) : 0 < R q :=
      lt_of_le_of_ne (hc.1 q (hSub hq)).1
        (fun hz => hOff ((hc.1 q (hSub hq)).2.mp hz.symm))
    have hh := Bnc181.bnc04p_core hΛ hpu htp
      (gtContU_solution_two (Model2.isDoubleNullSolution_mono hSol hSub hQ))
      (gtContU_solution_two (Model2.isDoubleNullSolution_mono hSol' hSub hQ))
      (pos hCentre) (pos hCentre')
      (fun s hs => (cData hSol hCentre s hs).1) (fun s hs => (cData hSol' hCentre' s hs).1)
      (fun s hs => (cData hSol hCentre s hs).2.1) (fun s hs => (cData hSol' hCentre' s hs).2.1)
      (fun s hs => (cData hSol hCentre s hs).2.2.1) (fun s hs => (cData hSol' hCentre' s hs).2.2.1)
      (fun s hs => (cData hSol hCentre s hs).2.2.2) (fun s hs => (cData hSol' hCentre' s hs).2.2.2)
      (fun v hv =>
        have hvb : v ∈ Icc t b := ⟨hv.1,hv.2.trans hpTop⟩
        ⟨hO v hvb,hR v hvb,hP v hvb⟩)
    have hpQ : p ∈ Q := ⟨le_rfl,hp.2.1,hp.2.2.1,le_rfl⟩
    exact ⟨hh.1 hpQ,hh.2.1 hpQ,hh.2.2 hpQ⟩
  · have hv : p.2 ∈ Icc t b := ⟨htp.le,hpTop⟩
    have hpEq : p = (t,p.2) := Prod.ext hpu rfl
    exact hpEq.symm ▸ ⟨hO p.2 hv,hR p.2 hv,hP p.2 hv⟩

end CriticalCollapse.Prio12

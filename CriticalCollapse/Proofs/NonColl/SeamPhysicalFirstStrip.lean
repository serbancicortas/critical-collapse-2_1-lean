module

public import CriticalCollapse.Proofs.NonColl.SeamClosedIncoming
public import CriticalCollapse.Proofs.NonColl.SeamLowerCrossing
public import CriticalCollapse.Proofs.NonColl.SeamSweptPatch
public import CriticalCollapse.Proofs.NonColl.SeamOutgoingCurve
public import CriticalCollapse.Proofs.NonColl.SeamFirstStripSlices
public import CriticalCollapse.Proofs.NonColl.SeamContainedTransport
public import CriticalCollapse.Proofs.NonColl.SeamCommonLapseForcing
public import CriticalCollapse.Proofs.NonColl.SeamFirstStripPasting
public import Mathlib.Topology.ExtendFrom

@[expose] public section

namespace CriticalCollapse.NonColl

open Set Filter MeasureTheory NCData Elem Rrx294 RrChainC
open scoped Topology Interval

private theorem extendSideJets {D S T : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (hD : D ⊆ closure (S ∪ T)) (hdisjoint : Disjoint S T)
    (hlim : ∀ p ∈ D, ∃ x : ℝ, Tendsto f (𝓝[S] p) (𝓝 x) ∧ Tendsto g (𝓝[T] p) (𝓝 x)) :
    ∃ F : ℝ × ℝ → ℝ, ContinuousOn F D ∧ EqOn f F (D ∩ S) ∧ EqOn g F (D ∩ T) := by
  classical
  let G := S.piecewise f g
  have hG₁ : EqOn G f S := piecewise_eqOn _ _ _
  have hG₂ : EqOn G g T := by
    intro p hp
    exact piecewise_eq_of_notMem _ _ _ (fun hx => Set.disjoint_left.mp hdisjoint hx hp)
  have hGlim : ∀ p ∈ D, ∃ x : ℝ, Tendsto G (𝓝[S ∪ T] p) (𝓝 x) := by
    intro p hp
    obtain ⟨x,h₁,h₂⟩ := hlim p hp
    refine ⟨x, ?_⟩
    rw [nhdsWithin_union, tendsto_sup]
    exact ⟨h₁.congr' (hG₁.symm.eventuallyEq_of_mem self_mem_nhdsWithin),
      h₂.congr' (hG₂.symm.eventuallyEq_of_mem self_mem_nhdsWithin)⟩
  let F := extendFrom (S ∪ T) G
  refine ⟨F, continuousOn_extendFrom hD hGlim, ?_, ?_⟩
  · intro p hp
    have hmem : p ∈ S ∪ T := Or.inl hp.2
    have ht := (tendsto_extendFrom (hGlim p hp.1)).mono_left (pure_le_nhdsWithin hmem)
    exact (hG₁ hp.2).symm.trans (tendsto_nhds_unique (tendsto_pure_nhds _ _) ht)
  · intro p hp
    have hmem : p ∈ S ∪ T := Or.inr hp.2
    have ht := (tendsto_extendFrom (hGlim p hp.1)).mono_left (pure_le_nhdsWithin hmem)
    exact (hG₂ hp.2).symm.trans (tendsto_nhds_unique (tendsto_pure_nhds _ _) ht)

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, incoming strip representatives).
The actual incoming cubics of the scalar and log lapse have continuous
representatives across a first-strip band, including at the initial cone
and at the crossing of the matching curve. -/
theorem seamC3S1_incomingRepresentativesOnFirstStrip
    {c Λ uIn ε l l' h' h : ℝ} {D R : Set (ℝ × ℝ)} {K : Set ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hc : cEps c ε ≠ 0) (hε : 0 < ε) (hIn : uIn ≤ uEps ε)
    (hlo : vCurveEps c Λ ε uIn < l) (hll : l < l') (hlv : l' < uEps ε)
    (hvh : uEps ε < h') (hhh : h' < h) (hhi : h < epsilonSeam c Λ ε)
    (hK : IsOpen K) (hKr : K ⊆ Ioo uIn (uEps ε))
    (hKp : inverseEpsilonCurve c Λ ε (uEps ε) ∈ K)
    (hcurveR : MapsTo (fun u => (u,vCurveEps c Λ ε u)) K R)
    (hRD : R ⊆ D) (hRc : R ⊆ closure (interior R))
    (hcommon : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hI : IsDoubleNullSolution 3 Λ R Ω r φ) (hr : ∀ q ∈ D, 0 < r q) :
    let B := firstStrip c Λ uIn ε
    let v := uEps ε
    let S := B ∩ Prod.snd ⁻¹' Ioo l v
    let T := B ∩ Prod.snd ⁻¹' Ioo v h
    let E := B ∩ Prod.snd ⁻¹' Icc l' h'
    let L := fun q => Real.log (Ω q)
    B ∩ Prod.snd ⁻¹' Icc l h ⊆ D →
    IsDoubleNullSolution 3 Λ S Ω r φ → IsDoubleNullSolution 3 Λ T Ω r φ →
    ∀ f ∈ ({φ,L} : Set ((ℝ × ℝ) → ℝ)),
      ∃ P : ℝ × ℝ → ℝ, ContinuousOn P E ∧
        EqOn ((partialU S)^[3] f) P (E ∩ S) ∧
        EqOn ((partialU T)^[3] f) P (E ∩ T) := by
  intro B v S T E L hwide hS hT f hf
  have hl : l < v := hll.trans hlv
  have hh : v < h := hvh.trans hhh
  have hSD : S ⊆ D := fun _ hq => hwide ⟨hq.1,hq.2.1.le,(hq.2.2.trans hh).le⟩
  have hTD : T ⊆ D := fun _ hq => hwide ⟨hq.1,(hl.trans hq.2.1).le,hq.2.2.le⟩
  have hcalc (J : Set ℝ) (hJ : IsOpen J) (hJsub : J ⊆ Icc l h) :=
    seamC3S1_firstStripBandCalculus hΛ hc hε hIn hlo hhi hJsub hJ.uniqueDiffOn
      (by rw [hJ.interior_eq]; exact subset_closure)
  have hSc : S ⊆ closure (interior S) :=
    (hcalc (Ioo l v) isOpen_Ioo (fun _ hq => ⟨hq.1.le,(hq.2.trans hh).le⟩)).2
  have hTc : T ⊆ closure (interior T) :=
    (hcalc (Ioo v h) isOpen_Ioo (fun _ hq => ⟨(hl.trans hq.1).le,hq.2.le⟩)).2
  have hside (A : Set (ℝ × ℝ)) (hA : A = S ∨ A = T) :
      A ⊆ D ∧ A ⊆ closure (interior A) ∧ IsDoubleNullSolution 3 Λ A Ω r φ := by
    rcases hA with rfl | rfl
    · exact ⟨hSD,hSc,hS⟩
    · exact ⟨hTD,hTc,hT⟩
  have hCont (A : Set (ℝ × ℝ)) (hA : A = S ∨ A = T) :
      ContinuousOn ((partialU A)^[3] f) A := by
    have hsol := (hside A hA).2.2
    apply (GGGou2.contDiffOn_iterate_partialU hsol.2.1 3 0 _).continuousOn
    rcases (by simpa only [mem_insert_iff, mem_singleton_iff] using hf : f = φ ∨ f = L) with rfl | rfl
    · exact hsol.2.2.2.2.1
    · exact hsol.2.2.1.log (fun q hq => (hsol.2.2.2.2.2.1 q hq).ne')
  have hseam (p : ℝ × ℝ) (hp : p ∈ E) (hpv : p.2 = v) :
      p.1 ∈ Icc uIn (inverseEpsilonCurve c Λ ε v) := by
    have hB := (seamC3S1_firstStripCurveCrossing hΛ hc hε (hlo.trans hl)
      (hh.trans hhi) hIn).2.2.1
    have hm : p ∈ B ∩ Prod.snd ⁻¹' {v} := ⟨hp.1,hpv⟩
    rw [hB] at hm
    exact hm.1
  have hClosure : E ⊆ closure (S ∪ T) := by
    intro p hp
    rcases lt_trichotomy p.2 v with hlt | heq | hgt
    · exact subset_closure (Or.inl ⟨hp.1,hll.trans_le hp.2.1,hlt⟩)
    · have hvcl : v ∈ closure (Ioo v h) := by rw [closure_Ioo hh.ne]; exact ⟨le_rfl,hh.le⟩
      have : NeBot (𝓝[Ioo v h] v) := mem_closure_iff_nhdsWithin_neBot.mp hvcl
      have hlim : Tendsto (fun t : ℝ => (p.1,t)) (𝓝[Ioo v h] v) (𝓝 p) := by
        have hcont : Continuous (fun t : ℝ => (p.1,t)) := continuous_const.prodMk continuous_id
        simpa only [← heq, Prod.mk.eta] using
          (hcont.continuousAt (x := v)).tendsto.mono_left nhdsWithin_le_nhds
      apply mem_closure_of_tendsto hlim
      filter_upwards [self_mem_nhdsWithin (a := v) (s := Ioo v h)] with t ht
      have htTop := ht.2.trans hhi
      have htNeg := htTop.trans (vCurveEps_neg c Λ ε v hΛ hc (uEps_neg hε))
      exact Or.inr ⟨⟨⟨hp.1.1.1,hp.1.1.2.1,hp.1.1.2.2.1.trans
        (heq.symm ▸ ht.1.le),htNeg.le⟩,htTop.le⟩,ht⟩
    · exact subset_closure (Or.inr ⟨hp.1,hgt,hp.2.2.trans_lt hhh⟩)
  apply extendSideJets hClosure (Set.disjoint_left.mpr (fun p hs ht => hs.2.2.not_ge ht.2.1.le))
  intro p hp
  rcases lt_trichotomy p.2 v with hlt | heq | hgt
  · have hpS : p ∈ S := ⟨hp.1,hll.trans_le hp.2.1,hlt⟩
    have hpT : p ∉ closure T := by
      intro h
      have hh' := closure_minimal (s := T) (t := Prod.snd ⁻¹' Ici v)
        (fun _ hq => hq.2.1.le) (isClosed_Ici.preimage continuous_snd) h
      exact hlt.not_ge hh'
    exact ⟨_, hCont S (Or.inl rfl) _ hpS, by
      rw [notMem_closure_iff_nhdsWithin_eq_bot.mp hpT]; exact tendsto_bot⟩
  · have hpu := hseam p hp heq
    rcases eq_or_lt_of_le hpu.2 with he | hu
    · have hp' : p = (inverseEpsilonCurve c Λ ε v,v) := Prod.ext he heq
      subst p
      exact ⟨_, seamC3S1_incomingThirdJetsAtCrossing hΛ hc hε (hlo.trans hl) hl hh hhi.le
        hIn hK hKr hKp hcurveR hRD hRc hcommon hI hr hSD hTD hS hT f hf⟩
    · let b := (p.1 + inverseEpsilonCurve c Λ ε v) / 2
      have hpb : p.1 < b := by dsimp only [b]; linarith
      have hb : b < inverseEpsilonCurve c Λ ε v := by dsimp only [b]; linarith
      have hab := hpu.1.trans_lt hpb
      obtain ⟨hneg,hcv⟩ := rr64bW_inverseCurve hΛ hc (uEps_neg hε)
      have hbneg := hb.trans hneg
      have hmono := rr64bW_curveStrictMono hΛ hc
      have hbc : vCurveEps c Λ ε b < v :=
        (hmono hbneg.le hneg.le hb).trans_eq hcv
      let x := max l (vCurveEps c Λ ε b)
      have hx : x < v := max_lt_iff.mpr ⟨hl,hbc⟩
      have hbox : Icc uIn b ×ˢ Icc x h ⊆ B ∩ Prod.snd ⁻¹' Icc l h := by
        intro q hq
        have hu₀ := hq.1.2.trans_lt hbneg
        have hcurve := (hmono.monotoneOn hu₀.le hbneg.le hq.1.2).trans
          ((le_max_right _ _).trans hq.2.1)
        have htop := hq.2.2.trans hhi.le
        have hneg' := htop.trans (vCurveEps_neg c Λ ε v hΛ hc (uEps_neg hε)).le
        have hbEnd := (seamC3S1_firstStripCurveCrossing hΛ hc hε (hlo.trans hl)
          (hh.trans hhi) hIn).1.2
        exact ⟨⟨⟨hq.1.1,hq.1.2.trans (hb.trans hbEnd).le,hcurve,hneg'⟩,htop⟩,
          (le_max_left _ _).trans hq.2.1,hq.2.2⟩
      have hboxS : Icc uIn b ×ˢ Ioo x v ⊆ S := fun q hq =>
        ⟨(hbox ⟨hq.1,hq.2.1.le,(hq.2.2.trans hh).le⟩).1,
          (le_max_left _ _).trans_lt hq.2.1,hq.2.2⟩
      have hboxT : Icc uIn b ×ˢ Ioo v h ⊆ T := fun q hq =>
        ⟨(hbox ⟨hq.1,(hx.trans hq.2.1).le,hq.2.2.le⟩).1,hq.2⟩
      obtain ⟨G,_,hG⟩ := seamC3S1_scalarLapseIncomingOnClosedSegment hab hx hh
        hcommon hr hside (hbox.trans hwide) hboxS hboxT f hf
      have hp₁ : p.1 ∈ Icc uIn b := ⟨hpu.1,hpb.le⟩
      have hfst : Continuous (Prod.fst : ℝ × ℝ → ℝ) := continuous_fst
      have hsnd : Continuous (Prod.snd : ℝ × ℝ → ℝ) := continuous_snd
      have hIntoS : 𝓝[S] p ≤ 𝓝[Icc uIn b ×ˢ Ioo x v] p := by
        apply le_inf nhdsWithin_le_nhds
        apply le_principal_iff.mpr
        filter_upwards [self_mem_nhdsWithin (a := p) (s := S),
          nhdsWithin_le_nhds (hfst.continuousAt.tendsto (Iio_mem_nhds hpb)),
          nhdsWithin_le_nhds (hsnd.continuousAt.tendsto (Ioi_mem_nhds (heq.symm ▸ hx)))]
          with q hq hqb hqx
        exact ⟨⟨hq.1.1.1,hqb.le⟩,hqx,hq.2.2⟩
      have hIntoT : 𝓝[T] p ≤ 𝓝[Icc uIn b ×ˢ Ioo v h] p := by
        apply le_inf nhdsWithin_le_nhds
        apply le_principal_iff.mpr
        filter_upwards [self_mem_nhdsWithin (a := p) (s := T),
          nhdsWithin_le_nhds (hfst.continuousAt.tendsto (Iio_mem_nhds hpb))] with q hq hqb
        exact ⟨⟨hq.1.1.1,hqb.le⟩,hq.2⟩
      exact ⟨G p.1, ((hG _ hp₁).1.mono_left (by simpa only [← heq, Prod.mk.eta] using hIntoS)),
        ((hG _ hp₁).2.mono_left (by simpa only [← heq, Prod.mk.eta] using hIntoT))⟩
  · have hpT : p ∈ T := ⟨hp.1,hgt,hp.2.2.trans_lt hhh⟩
    have hpS : p ∉ closure S := by
      intro h
      have hh' := closure_minimal (s := S) (t := Prod.snd ⁻¹' Iic v)
        (fun _ hq => hq.2.2.le) (isClosed_Iic.preimage continuous_snd) h
      exact hgt.not_ge hh'
    exact ⟨_, by rw [notMem_closure_iff_nhdsWithin_eq_bot.mp hpS]; exact tendsto_bot,
      hCont T (Or.inr rfl) _ hpT⟩

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, outgoing curve transport).
The matching curve can extend past both ends of the transport band.
Extend the curve terms continuously by endpoint values, and integrate
the commuted equations on the actual contained first-strip slices. -/
theorem seamC3S1_outgoingTracesOnContainedBand
    {c Λ uIn ε a b : ℝ} {R D : Set (ℝ × ℝ)} {K : Set ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hc : cEps c ε ≠ 0) (hε : 0 < ε)
    (hab : a ≤ b) (hb : b < epsilonSeam c Λ ε)
    (hK : IsOpen K) (hKr : K ⊆ Ioo uIn (uEps ε))
    (hcurveR : MapsTo (fun u => (u,vCurveEps c Λ ε u)) K R)
    (hKrange : MapsTo (inverseEpsilonCurve c Λ ε) (Icc a b) K)
    (hRD : R ⊆ D) (hRc : R ⊆ closure (interior R))
    (hcommon : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hI : IsDoubleNullSolution 3 Λ R Ω r φ)
    (hD : IsClosed D) (hr : ∀ q ∈ D, 0 < r q) :
    let L := fun q => Real.log (Ω q)
    ∃ Q W F : ℝ × ℝ → ℝ,
      ContinuousOn Q D ∧ ContinuousOn W D ∧ ContinuousOn F D ∧
      ∀ J : Set ℝ, IsOpen J →
        let S := firstStrip c Λ uIn ε ∩ Prod.snd ⁻¹' J
        S ⊆ D → MapsTo Prod.snd S (Icc a b) → S ⊆ closure (interior S) →
        IsDoubleNullSolution 3 Λ S Ω r φ →
        EqOn ((partialV S)^[3] φ) Q S ∧
          EqOn ((partialV S)^[3] L) W S ∧ EqOn ((partialV S)^[4] r) F S := by
  intro L
  let E := inverseEpsilonCurve c Λ ε
  let P (w : ℝ) := (E w,w)
  let C (w : ℝ) := min (max a w) b
  have hC (w : ℝ) : C w ∈ Icc a b := ⟨le_min (le_max_left _ _) hab,min_le_right _ _⟩
  have hCeq {w : ℝ} (hw : w ∈ Icc a b) : C w = w := by
    dsimp only [C]
    rw [max_eq_right hw.1, min_eq_left hw.2]
  have hCcont : Continuous C := (continuous_const.max continuous_id).min continuous_const
  have hb₀ := hb.trans (vCurveEps_neg c Λ ε _ hΛ hc (uEps_neg hε))
  have hP : MapsTo P (Icc a b) R := by
    intro w hw
    have hmem := hcurveR (hKrange hw)
    change (E w, vCurveEps c Λ ε (E w)) ∈ R at hmem
    rwa [(rr64bW_inverseCurve hΛ hc (hw.2.trans_lt hb₀)).2] at hmem
  have hE : Continuous E := by
    unfold E inverseEpsilonCurve
    exact ((Real.continuous_rpow_const (by positivity)).comp
      (continuous_id.neg.div_const _)).neg
  have hPcomp : MapsTo (fun p : ℝ × ℝ => P (C p.2)) D R := fun p _ => hP (hC p.2)
  have hPC : Continuous (fun p : ℝ × ℝ => P (C p.2)) :=
    (hE.prodMk continuous_id).comp (hCcont.comp continuous_snd)
  let Cφ (w : ℝ) := Real.sqrt (r (P (C w))) * (partialV R)^[3] φ (P (C w))
  let CL (w : ℝ) := (partialV R)^[3] L (P (C w))
  have hφ₃ : ContinuousOn ((partialV R)^[3] φ) R :=
    (Calc.contDiffOn_iterate_partialV hI.2.1 3 0 (by simpa using hI.2.2.2.2.1)).continuousOn
  have hL : ContDiffOn ℝ 3 L R := hI.2.2.1.log (fun p hp => (hI.2.2.2.2.2.1 p hp).ne')
  have hL₃ : ContinuousOn ((partialV R)^[3] L) R :=
    (Calc.contDiffOn_iterate_partialV hI.2.1 3 0 (by simpa using hL)).continuousOn
  have hCL : ContinuousOn (fun p : ℝ × ℝ => CL p.2) D := hL₃.comp hPC.continuousOn hPcomp
  have hCφ : ContinuousOn (fun p : ℝ × ℝ => Cφ p.2) D :=
    (hI.2.2.2.1.continuousOn.sqrt.mul hφ₃).comp hPC.continuousOn hPcomp
  obtain ⟨Q, W, F, hQ, hW, hF, hrep⟩ := seamC3S1_commonThirdNormalTraces
    hcommon hD hr (hE.comp continuous_snd).continuousOn hCφ hCL
  refine ⟨Q,W,F,hQ,hW,hF,?_⟩
  intro J hJ S hSD hSb hSc hsol
  have hslice (q : ℝ × ℝ) (hq : q ∈ S) :=
    seamC3S1_firstStripContainedSlice hΛ hc hε hJ hq.1
      ((hSb hq).2.trans_lt hb) hq.2
  have hmaps (q : ℝ × ℝ) (hq : q ∈ S) :
      MapsTo (fun s : ℝ => (s,q.2)) (uIcc (E q.2) q.1) S := by
    rw [uIcc_comm, uIcc_of_le (hslice q hq).1.1]
    exact (hslice q hq).2.1
  have hjet (q : ℝ × ℝ) (hq : q ∈ S) :=
    seamC3S1_outgoingJetsOnMatchingCurve hΛ hc hε hK hKr hcurveR hRD hRc hcommon hI hr
      hJ ((hSb hq).2.trans_lt hb₀) hq.2 (hKrange (hSb hq)) hSD hSc hsol
  have htransport (q : ℝ × ℝ) (hq : q ∈ S) :=
    seamC3S1_scalarLapseRepresentationsOnContainedSlice (μ := volume)
      (hslice q hq).1.1 hsol (fun p hp => hr p (hSD hp)) hSc
      (hslice q hq).2.1 (hslice q hq).2.2
  have hboth := hrep S hSD hsol hSc hmaps
    (by
      intro q hq
      have hφq := hjet q hq φ (by simp)
      simp only [Function.iterate_succ_apply', Function.iterate_zero, Function.id_def] at hφq
      have h := (htransport q hq).2.1
      rw [hφq] at h
      simpa only [Cφ, hCeq (hSb hq), P, Function.iterate_succ_apply', Function.iterate_zero_apply] using h)
    (by
      intro q hq
      have hLq := hjet q hq L (by simp [L])
      simp only [L, Function.iterate_succ_apply', Function.iterate_zero, Function.id_def] at hLq
      have h := (htransport q hq).2.2.2.1
      rw [hLq] at h
      simpa only [CL, hCeq (hSb hq), P, L, Function.iterate_succ_apply', Function.iterate_zero_apply] using h)
  simpa only [Function.iterate_succ_apply', Function.iterate_zero, Function.id_def] using hboth

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, first-strip regularity).
The same solution on the closed first-strip band and the Region I curve
patch has matching incoming and outgoing cubics. The outgoing transport
uses the scalar and then the lapse equations. The mixed equations and
Raychaudhuri supply classical regularity and all stated jet traces. -/
theorem seamC3S1_classicalOnPhysicalFirstStripBand
    {c Λ uIn ε l l' h' h : ℝ} {D R : Set (ℝ × ℝ)} {K : Set ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hc : cEps c ε ≠ 0) (hε : 0 < ε) (hIn : uIn ≤ uEps ε)
    (hlo : vCurveEps c Λ ε uIn < l) (hll : l < l') (hlv : l' < uEps ε)
    (hvh : uEps ε < h') (hhh : h' < h) (hhi : h < epsilonSeam c Λ ε)
    (hK : IsOpen K) (hKr : K ⊆ Ioo uIn (uEps ε))
    (hKrange : MapsTo (inverseEpsilonCurve c Λ ε) (Icc l h) K)
    (hcurveR : MapsTo (fun u => (u,vCurveEps c Λ ε u)) K R)
    (hRD : R ⊆ D) (hRc : R ⊆ closure (interior R))
    (hclosed : IsClosed D)
    (hcommon : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hI : IsDoubleNullSolution 3 Λ R Ω r φ) (hr : ∀ q ∈ D, 0 < r q) :
    let B := firstStrip c Λ uIn ε
    let v := uEps ε
    let S := B ∩ Prod.snd ⁻¹' Ioo l v
    let T := B ∩ Prod.snd ⁻¹' Ioo v h
    let E := B ∩ Prod.snd ⁻¹' Icc l' h'
    let L := fun q => Real.log (Ω q)
    B ∩ Prod.snd ⁻¹' Icc l h ⊆ D →
    IsDoubleNullSolution 3 Λ S Ω r φ → IsDoubleNullSolution 3 Λ T Ω r φ →
    IsDoubleNullSolution 3 Λ E Ω r φ ∧
      ∀ A ⊆ E, UniqueDiffOn ℝ A → ∀ p ∈ E,
        (∀ i j : ℕ, i + j ≤ 3 →
          Tendsto ((partialU A)^[i] ((partialV A)^[j] φ)) (𝓝[A] p)
            (𝓝 (((partialU E)^[i] ((partialV E)^[j] φ)) p)) ∧
          Tendsto ((partialU A)^[i] ((partialV A)^[j] L)) (𝓝[A] p)
            (𝓝 (((partialU E)^[i] ((partialV E)^[j] L)) p))) ∧
        (∀ i j : ℕ, i + j ≤ 4 →
          Tendsto ((partialU A)^[i] ((partialV A)^[j] r)) (𝓝[A] p)
            (𝓝 (((partialU E)^[i] ((partialV E)^[j] r)) p))) := by
  intro B v S T E L hwide hS hT
  have hl := hll.trans hlv
  have hh := hvh.trans hhh
  have hED : E ⊆ D := fun _ hp => hwide ⟨hp.1,hll.le.trans hp.2.1,hp.2.2.trans hhh.le⟩
  have hSD : S ⊆ D := fun _ hp => hwide ⟨hp.1,hp.2.1.le,(hp.2.2.trans hh).le⟩
  have hTD : T ⊆ D := fun _ hp => hwide ⟨hp.1,(hl.trans hp.2.1).le,hp.2.2.le⟩
  have hcalc (J : Set ℝ) (hJ : IsOpen J) (hJsub : J ⊆ Icc l h) :=
    seamC3S1_firstStripBandCalculus hΛ hc hε hIn hlo hhi hJsub hJ.uniqueDiffOn
      (by rw [hJ.interior_eq]; exact subset_closure)
  have hSc : S ⊆ closure (interior S) :=
    (hcalc (Ioo l v) isOpen_Ioo (fun _ hp => ⟨hp.1.le,(hp.2.trans hh).le⟩)).2
  have hTc : T ⊆ closure (interior T) :=
    (hcalc (Ioo v h) isOpen_Ioo (fun _ hp => ⟨(hl.trans hp.1).le,hp.2.le⟩)).2
  have hEU : UniqueDiffOn ℝ E :=
    (seamC3S1_firstStripBandCalculus hΛ hc hε hIn (hlo.trans hll) (hhh.trans hhi)
      (W := Icc l' h') Subset.rfl (uniqueDiffOn_Icc (hlv.trans hvh))
      (by rw [interior_Icc, closure_Ioo (hlv.trans hvh).ne])).1
  have hIncoming := seamC3S1_incomingRepresentativesOnFirstStrip hΛ hc hε hIn hlo hll hlv
    hvh hhh hhi hK hKr (hKrange ⟨hl.le,hh.le⟩) hcurveR hRD hRc hcommon hI hr hwide hS hT
  obtain ⟨Vφ, VL, _, hVφ, hVL, _, hV⟩ := seamC3S1_outgoingTracesOnContainedBand
    hΛ hc hε (hl.trans hh).le hhi hK hKr hcurveR hKrange hRD hRc hcommon hI hclosed hr
  obtain ⟨hφS, hLS, _⟩ := hV (Ioo l v) isOpen_Ioo hSD
    (fun _ hp => ⟨hp.2.1.le,(hp.2.2.trans hh).le⟩) hSc hS
  obtain ⟨hφT, hLT, _⟩ := hV (Ioo v h) isOpen_Ioo hTD
    (fun _ hp => ⟨(hl.trans hp.2.1).le,hp.2.2.le⟩) hTc hT
  apply seamC3S1_classicalFirstStripBandOfPureCubicRepresentatives hΛ hc hε hIn
    (hlo.trans hll) hlv hvh (hhh.trans hhi) (Model2.isDoubleNullSolution_mono hcommon hED hEU)
    (fun p hp => hr p (hED hp))
  intro f hf
  obtain ⟨P,hP,hPS,hPT⟩ := hIncoming f hf
  have restrictJets (Q : ℝ × ℝ → ℝ) (A A' : Set (ℝ × ℝ))
      (hAE : A ⊆ E) (hAA' : A ⊆ A') (hA : UniqueDiffOn ℝ A)
      (hs : IsDoubleNullSolution 3 Λ A' Ω r φ)
      (hP' : EqOn ((partialU A')^[3] f) P (E ∩ A'))
      (hQ' : EqOn ((partialV A')^[3] f) Q A') :
      ContDiffOn ℝ 3 f A ∧ EqOn ((partialU A)^[3] f) P A ∧ EqOn ((partialV A)^[3] f) Q A := by
    have hreg : ContDiffOn ℝ 3 f A' := by
      rcases (by simpa only [mem_insert_iff, mem_singleton_iff] using hf : f = φ ∨ f = L)
        with rfl | rfl
      · exact hs.2.2.2.2.1
      · exact hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')
    refine ⟨hreg.mono hAA', fun p hp => ?_, fun p hp => ?_⟩
    · have hEq : ((partialU A)^[3] f) p = ((partialU A')^[3] f) p := by
        simpa using mainNoncollapsing_mixedJetRestrict hAA' hA hs.2.1 3 0
          (by simpa using hreg) hp
      exact hEq.trans (hP' ⟨hAE hp,hAA' hp⟩)
    · have hEq : ((partialV A)^[3] f) p = ((partialV A')^[3] f) p := by
        simpa using mainNoncollapsing_mixedJetRestrict hAA' hA hs.2.1 0 3
          (by simpa using hreg) hp
      exact hEq.trans (hQ' (hAA' hp))
  have assemble (Q : ℝ × ℝ → ℝ)
      (hQS : EqOn ((partialV S)^[3] f) Q S) (hQT : EqOn ((partialV T)^[3] f) Q T) :
      ∀ A : Set (ℝ × ℝ), A = B ∩ Prod.snd ⁻¹' Ioo l' v ∨ A = B ∩ Prod.snd ⁻¹' Ioo v h' →
        ContDiffOn ℝ 3 f A ∧ EqOn ((partialU A)^[3] f) P A ∧ EqOn ((partialV A)^[3] f) Q A := by
    intro A hA
    rcases hA with rfl | rfl
    · exact restrictJets Q _ S (fun _ hp => ⟨hp.1,hp.2.1.le,(hp.2.2.trans hvh).le⟩)
        (fun _ hp => ⟨hp.1,hll.trans hp.2.1,hp.2.2⟩)
        (hcalc (Ioo l' v) isOpen_Ioo (fun _ hp => ⟨(hll.trans hp.1).le,(hp.2.trans hh).le⟩)).1
        hS hPS hQS
    · exact restrictJets Q _ T (fun _ hp => ⟨hp.1,(hlv.trans hp.2.1).le,hp.2.2.le⟩)
        (fun _ hp => ⟨hp.1,hp.2.1,hp.2.2.trans hhh⟩)
        (hcalc (Ioo v h') isOpen_Ioo (fun _ hp => ⟨(hl.trans hp.1).le,(hp.2.trans hhh).le⟩)).1
        hT hPT hQT
  rcases (by simpa only [mem_insert_iff, mem_singleton_iff] using hf : f = φ ∨ f = L) with rfl | rfl
  · exact ⟨P,Vφ,hP,hVφ.mono hED,assemble Vφ hφS hφT⟩
  · exact ⟨P,VL,hP,hVL.mono hED,assemble VL hLS hLT⟩

end CriticalCollapse.NonColl

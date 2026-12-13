module

public import CriticalCollapse.Proofs.NonColl.SeamCubicTracesWithC23
public import CriticalCollapse.Proofs.NonColl.SeamPhysicalFirstStrip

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

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, local pasting).
The cubic scalar and lapse traces obtained with the C23 majorant
supply continuous representatives on the closed physical band.
Together with the incoming and mixed equations these yield the
classical solution and its within-domain traces at both endpoints. -/
theorem seamC3S1_classicalBandWithC23Majorant
    {c Λ uIn ε l l' h' h : ℝ} {D R : Set (ℝ × ℝ)} {K : Set ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} {bound : ℝ → ℝ}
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
    IntervalIntegrable bound volume uIn (uEps ε) →
    let B := firstStrip c Λ uIn ε
    let v := uEps ε
    let S := B ∩ Prod.snd ⁻¹' Ioo l v
    let T := B ∩ Prod.snd ⁻¹' Ioo v h
    let E := B ∩ Prod.snd ⁻¹' Icc l' h'
    let L := fun q => Real.log (Ω q)
    B ∩ Prod.snd ⁻¹' Icc l h ⊆ D →
    IsDoubleNullSolution 3 Λ S Ω r φ → IsDoubleNullSolution 3 Λ T Ω r φ →
    (∀ A ∈ ({S,T} : Set (Set (ℝ × ℝ))), ∀ q ∈ A, ∀ s,
      let U := partialU A
      let V := partialV A
      let M := U (V φ)
      let H := U (V r)
      let G₃ := fun p => (-5 * V r p * V M p - 4 * V (V r) p * M p -
        2 * H p * V (V φ) p - V H p * V φ p - V (V (V r)) p * U φ p) /
          (2 * Real.sqrt (r p))
      let N₃ := fun p => -(U φ p * V (V (V φ)) p + 2 * M p * V (V φ) p +
        V M p * V φ p) + Λ / 2 * V (V Ω) p
      let edge := inverseEpsilonCurve c Λ ε q.2
      ‖(Ioc q.1 edge).indicator (fun t => G₃ (t,q.2)) s‖ ≤ bound s ∧
      ‖(Ioc q.1 edge).indicator (fun t => N₃ (t,q.2)) s‖ ≤ bound s) →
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
  intro hBoundInt B v S T E L hwide hS hT hBound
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
  obtain ⟨VφTrace, VLTrace, _, hV⟩ := seamC3S1_cubicAndFourthTracesWithC23Majorant
    hΛ hc hε hhi hK hKr hcurveR hKrange hclosed hRD hRc hcommon hI hr hBoundInt
  have traces (p : ℝ × ℝ) (hp : p ∈ E) := by
    have hpI : p.2 ∈ Icc l h := ⟨hll.le.trans hp.2.1,hp.2.2.trans hhh.le⟩
    have hslice := seamC3S1_firstStripContainedSlice hΛ hc hε isOpen_univ hp.1
      (hpI.2.trans_lt hhi) (mem_univ p.2)
    have hMaps : MapsTo (fun s : ℝ => (s,p.2))
        (Icc p.1 (inverseEpsilonCurve c Λ ε p.2)) D :=
      fun _ hs => hwide ⟨(hslice.2.1 hs).1,hpI⟩
    have hAt := hV p (hED hp) hp.1 hpI hMaps
    exact And.intro
      (hAt (Ioo l v) isOpen_Ioo (fun _ hx => ⟨hx.1.le,(hx.2.trans hh).le⟩)
        hSD hSc hS (hBound S (by simp)))
      (hAt (Ioo v h) isOpen_Ioo (fun _ hx => ⟨(hl.trans hx.1).le,hx.2.le⟩)
        hTD hTc hT (hBound T (by simp)))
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
  have hDisj : Disjoint S T :=
    Set.disjoint_left.mpr (fun p hs ht => hs.2.2.not_ge ht.2.1.le)
  obtain ⟨Vφ,hVφ,hφS,hφT⟩ := extendSideJets hClosure hDisj
    (f := ((partialV S)^[3] φ)) (g := ((partialV T)^[3] φ))
    (fun p hp => ⟨VφTrace p,(traces p hp).1.1,(traces p hp).2.1⟩)
  obtain ⟨VL,hVL,hLS,hLT⟩ := extendSideJets hClosure hDisj
    (f := ((partialV S)^[3] L)) (g := ((partialV T)^[3] L))
    (fun p hp => ⟨VLTrace p,(traces p hp).1.2.1,(traces p hp).2.2.1⟩)
  apply seamC3S1_classicalFirstStripBandOfPureCubicRepresentatives hΛ hc hε hIn
    (hlo.trans hll) hlv hvh (hhh.trans hhi) (Model2.isDoubleNullSolution_mono hcommon hED hEU)
    (fun p hp => hr p (hED hp))
  intro f hf
  obtain ⟨P,hP,hPS,hPT⟩ := hIncoming f hf
  have restrictJets (Q : ℝ × ℝ → ℝ) (A A' : Set (ℝ × ℝ))
      (hAE : A ⊆ E) (hAA' : A ⊆ A') (hA : UniqueDiffOn ℝ A)
      (hs : IsDoubleNullSolution 3 Λ A' Ω r φ)
      (hP' : EqOn ((partialU A')^[3] f) P (E ∩ A'))
      (hQ' : EqOn ((partialV A')^[3] f) Q (E ∩ A')) :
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
      exact hEq.trans (hQ' ⟨hAE hp,hAA' hp⟩)
  have assemble (Q : ℝ × ℝ → ℝ)
      (hQS : EqOn ((partialV S)^[3] f) Q (E ∩ S)) (hQT : EqOn ((partialV T)^[3] f) Q (E ∩ T)) :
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
  · exact ⟨P,Vφ,hP,hVφ,assemble Vφ hφS hφT⟩
  · exact ⟨P,VL,hP,hVL,assemble VL hLS hLT⟩

end CriticalCollapse.NonColl

module

public import CriticalCollapse.Proofs.CondP_main_noncollapsing_proposition.RegionalJets
public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition.BondiRadius
public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition.ChartFields
public import CriticalCollapse.Proofs.GarfProv.Bridge
public import CriticalCollapse.Proofs.Bnc181.RpLoc

@[expose] public section

namespace CriticalCollapse.Cond

open Set DoubleNull B0 Filter
open scoped Topology

set_option autoImplicit false

/-- The Bondi radius chart on the entire negative background cone has a
smooth inverse on its image, including at the centre. The upper endpoint
of the cone is excluded by localizing to compact subsets of the cone. -/
theorem mainNoncollapsing_paperBondiChart {a : ℝ} {r : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ (b0D a)) (hr : ContDiffOn ℝ 3 r (b0D a))
    (hv : ∀ p ∈ b0D a, 0 < partialV (b0D a) r p) :
    let D := b0D a
    let A := Gt36.bondiMap r
    InjOn A D ∧ ContDiffOn ℝ 3 (Function.invFunOn A D) (A '' D) := by
  classical
  intro D A
  let inv := Function.invFunOn A D
  have hSections (u : ℝ) : ({v : ℝ | (u,v) ∈ D}).OrdConnected := by
    by_cases hu : a ≤ u
    · have he : {v : ℝ | (u,v) ∈ D} = Ico u 0 := by
        ext v
        simp [D, b0D, hu]
      rw [he]
      exact ordConnected_Ico
    · have he : {v : ℝ | (u,v) ∈ D} = ∅ := by
        ext v
        simp [D, b0D, hu]
      rw [he]
      exact ordConnected_empty
  have hdr := hr.differentiableOn (by norm_num)
  have hi : InjOn A D := Gt36.gt36_injOn hSections hdr hv
  have hA : ContDiffOn ℝ 3 A D := contDiffOn_fst.prodMk hr
  let e : (ℝ × ℝ) → (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := fun p =>
    if h : partialV D r p ≠ 0 then Gt36.bondiDifferentialEquiv (partialU D r p) (partialV D r p) h
    else ContinuousLinearEquiv.refl ℝ _
  have he (p : ℝ × ℝ) (hp : p ∈ D) : HasFDerivWithinAt A (e p : _ →L[ℝ] _) D p := by
    dsimp only [e]
    rw [dite_eq_left (hv p hp).ne']
    have hd := (hasFDerivWithinAt_fst (𝕜 := ℝ) (p := p) (s := D)).prodMk
      (hdr p hp).hasFDerivWithinAt
    change HasFDerivWithinAt A ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (fderivWithin ℝ r D p)) D p at hd
    rw [Calc.fderivWithin_eq_partials] at hd
    exact hd
  refine ⟨hi, Gt36.gt36_inverse_contDiffOn hD hA e he ?_
    (surjOn_image A D).mapsTo_invFunOn (surjOn_image A D).rightInvOn_invFunOn⟩
  rintro q ⟨p, hp, rfl⟩
  have hp' : a ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0 := hp
  let t := p.2 / 2
  have hpt : p.2 < t := by dsimp [t]; linarith only [hp'.2.2]
  have ht : t < 0 := by dsimp [t]; linarith only [hp'.2.2]
  let E := {z : ℝ × ℝ | a ≤ z.1 ∧ z.1 ≤ z.2 ∧ z.2 ≤ t}
  have hED : E ⊆ D := fun _ hz => ⟨hz.1, hz.2.1, hz.2.2.trans_lt ht⟩
  have hPE : p ∈ E := ⟨hp'.1, hp'.2.1, hpt.le⟩
  have hClosed : IsClosed E :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_snd).inter (isClosed_le continuous_snd continuous_const))
  have hCompact : IsCompact E :=
    (isCompact_Icc (a := (a,a)) (b := (t,t))).of_isClosed_subset hClosed
      (fun _ hz => ⟨⟨hz.1, hz.1.trans hz.2.1⟩, ⟨hz.2.1.trans hz.2.2,hz.2.2⟩⟩)
  let z : ℝ × ℝ := (p.1, t)
  have hz : z ∈ D := ⟨hp'.1, hp'.2.1.trans hpt.le, ht⟩
  have hGap : r p < r z := by
    have hMap : MapsTo (fun v : ℝ => (p.1, v)) (Icc p.2 t) D :=
      fun _ h => ⟨hp'.1, hp'.2.1.trans h.1, h.2.trans_lt ht⟩
    have hDer (v : ℝ) (h : v ∈ Icc p.2 t) :=
      Bnc181.hasDerivWithinAt_slice_v (hdr _ (hMap h)) hMap
    have hMono := strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc p.2 t)
      (fun v h => (hDer v h).continuousWithinAt)
      (fun v h => (hDer v (interior_subset h)).mono interior_subset)
      (fun v h => hv _ (hMap (interior_subset h)))
    exact hMono ⟨le_rfl,hpt.le⟩ ⟨hpt.le,le_rfl⟩ hpt
  let W := {u : ℝ | a ≤ u ∧ u < t}
  have hMapW : MapsTo (fun u : ℝ => (u,t)) W D := fun _ h => ⟨h.1,h.2.le,ht⟩
  have hCut : ContinuousOn (fun u : ℝ => r (u,t)) W :=
    hr.continuousOn.comp (by fun_prop) hMapW
  have hpW : p.1 ∈ W := ⟨hp'.1, hp'.2.1.trans_lt hpt⟩
  have hNear : ∀ᶠ y in 𝓝[A '' D] (A p), y.1 ∈ W := by
    have hOp : {y : ℝ × ℝ | y.1 < t} ∈ 𝓝 (A p) :=
      (isOpen_lt continuous_fst continuous_const).mem_nhds hpW.2
    filter_upwards [mem_nhdsWithin_of_mem_nhds hOp, self_mem_nhdsWithin] with y hy hyD
    obtain ⟨x,hx,rfl⟩ := hyD
    exact ⟨hx.1,hy⟩
  have hFst : Tendsto Prod.fst (𝓝[A '' D] (A p)) (𝓝[W] p.1) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuous_fst.continuousAt (x := A p)).mono_left nhdsWithin_le_nhds, hNear⟩
  have hCutAt : Tendsto (fun u : ℝ => r (u,t)) (𝓝[W] p.1) (𝓝 (r z)) := hCut _ hpW
  have hGapNear : ∀ᶠ y in 𝓝[A '' D] (A p), y.2 < r (y.1, t) :=
    Filter.Tendsto.eventually_lt
      ((continuous_snd.continuousAt (x := A p)).mono_left nhdsWithin_le_nhds) (hCutAt.comp hFst) hGap
  have hLocal : A '' E ∈ 𝓝[A '' D] (A p) := by
    filter_upwards [hNear, hGapNear, self_mem_nhdsWithin] with y hyW hyGap hyD
    obtain ⟨x,hx,rfl⟩ := hyD
    have hxE : x ∈ E := by
      refine ⟨hx.1, hx.2.1, le_of_not_gt ?_⟩
      intro hxt
      have hMap : MapsTo (fun v : ℝ => (x.1,v)) (Icc t x.2) D :=
        fun _ h => ⟨hx.1, hyW.2.le.trans h.1, h.2.trans_lt hx.2.2⟩
      have hDer (v : ℝ) (h : v ∈ Icc t x.2) :=
        Bnc181.hasDerivWithinAt_slice_v (hdr _ (hMap h)) hMap
      have hMono := strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc t x.2)
        (fun v h => (hDer v h).continuousWithinAt)
        (fun v h => (hDer v (interior_subset h)).mono interior_subset)
        (fun v h => hv _ (hMap (interior_subset h)))
      exact (hMono ⟨le_rfl,hxt.le⟩ ⟨hxt.le,le_rfl⟩ hxt).asymm hyGap
    exact mem_image_of_mem A hxE
  have hj := Gt36.gt36_continuousOn_invFunOn hCompact (hA.continuousOn.mono hED) (hi.mono hED)
  have hEq : EqOn inv (Function.invFunOn A E) (A '' E) := by
    rintro q ⟨x,hx,rfl⟩
    exact (hi.leftInvOn_invFunOn (hED hx)).trans ((hi.mono hED).leftInvOn_invFunOn hx).symm
  exact ((hj _ (mem_image_of_mem A hPE)).congr_of_mem hEq
    (mem_image_of_mem A hPE)).mono_of_mem_nhdsWithin hLocal

/-- The pure outgoing derivatives and the incoming derivative of the
Garfinkle error agree across closed Region I restrictions. -/
theorem mainNoncollapsing_regionINullJets
    {Λ c : ℝ} {S D : Set (ℝ × ℝ)} {Ω r φ Ω' r' φ' : ℝ × ℝ → ℝ}
    (hSub : S ⊆ D) (hNeg : D ⊆ GarfExact.D0)
    (hSol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hReg : IsDoubleNullSolution 3 Λ S Ω' r' φ')
    (hΩ : EqOn Ω' Ω S) (hr : EqOn r' r S) (hφ : EqOn φ' φ S) :
    let E := fun p => φ p - garfinklePhi c p
    let E' := fun p => φ' p - garfinklePhi c p
    EqOn (partialU S E') (partialU D E) S ∧
    (∀ j ≤ 3, EqOn ((partialV S)^[j] E') ((partialV D)^[j] E) S) ∧
    (∀ j ≤ 3, EqOn ((partialV S)^[j] (fun p => Real.log (garfinkleOmega2 c p)))
      ((partialV D)^[j] (fun p => Real.log (garfinkleOmega2 c p))) S) ∧
    (∀ j ≤ 3, EqOn ((partialV S)^[j] (fun p => Real.log (Ω' p)))
      ((partialV D)^[j] (fun p => Real.log (Ω p))) S) ∧
    ∀ j ≤ 4, EqOn ((partialV S)^[j] r') ((partialV D)^[j] r) S := by
  intro E E'
  have hG : ContDiffOn ℝ 3 (garfinklePhi c) D := by
    have hs : ContDiffOn ℝ 3 (GarfExact.phi c) GarfExact.D0 :=
      (GarfExact.garfExact_smooth c).2.of_le (by simp)
    exact (hs.congr (GarfProv.phi_eq c)).mono hNeg
  have hL : ContDiffOn ℝ 3 (fun p => Real.log (garfinkleOmega2 c p)) D := by
    have hs : ContDiffOn ℝ 3 (GarfExact.lapse c) GarfExact.D0 :=
      (GarfExact.garfExact_lapse_smooth c).2.1.of_le (by simp)
    have hlog := hs.log (fun p _ => (GarfExact.garfExact_lapse_pos c p).1.ne')
    exact (hlog.congr (fun p hp => congrArg Real.log (GarfProv.lapse_eq c hp))).mono hNeg
  have hE : ContDiffOn ℝ 3 E D := hSol.2.2.2.2.1.sub hG
  have hEq : EqOn E' E S := fun p hp => congrArg (· - garfinklePhi c p) (hφ hp)
  have hEreg : ContDiffOn ℝ 1 E D := hE.of_le (by norm_num)
  have hU : EqOn (partialU S E') (partialU D E) S := by
    intro p hp
    rw [partialU_congr hEq hp, Model2.partialU_subset hSub hReg.2.1 hp
      (hEreg.differentiableOn (by norm_num) _ (hSub hp))]
  have hJet {f f' : ℝ × ℝ → ℝ} (h : EqOn f' f S) (j : ℕ) (hf : ContDiffOn ℝ j f D) :
      EqOn ((partialV S)^[j] f') ((partialV D)^[j] f) S :=
    (mainNoncollapsing_outgoingJetCongr h j).trans (by
      simpa using NonColl.mainNoncollapsing_mixedJetRestrict hSub hReg.2.1 hSol.2.1 0 j
        (by simpa using hf))
  exact ⟨hU, fun j hj => hJet hEq j (hE.of_le (by exact_mod_cast hj)),
    fun j hj => hJet (fun _ _ => rfl) j (hL.of_le (by exact_mod_cast hj)),
    mainNoncollapsing_regionalOutgoingJets hSub hSol hReg hΩ hr⟩

end CriticalCollapse.Cond

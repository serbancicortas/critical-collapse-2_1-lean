module

public import CriticalCollapse.Proofs.NonColl.SeamThirdScalarWithC23

@[expose] public section

namespace CriticalCollapse.NonColl

open Set Filter MeasureTheory NCData Elem Rrx294 RrChainC
open scoped Topology Interval

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, cubic transports and Ray v).
On a positive-radius first-strip patch, the cubic scalar trace obtained
from the moving representation is the input to the cubic lapse forcing.
Both integral limits use the supplied physical majorant. Ray v then
gives the fourth radius limit from these two common cubic limits. -/
theorem seamC3S1_cubicAndFourthTracesWithC23Majorant
    {c Λ uIn ε l h : ℝ} {bound : ℝ → ℝ}
    {D G : Set (ℝ × ℝ)} {K : Set ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hc : cEps c ε ≠ 0) (hε : 0 < ε)
    (hh : h < epsilonSeam c Λ ε)
    (hK : IsOpen K) (hKr : K ⊆ Ioo uIn (uEps ε))
    (hKG : MapsTo (fun u => (u,vCurveEps c Λ ε u)) K G)
    (hRange : MapsTo (inverseEpsilonCurve c Λ ε) (Icc l h) K)
    (hD : IsClosed D) (hGD : G ⊆ D) (hGc : G ⊆ closure (interior G))
    (hCommon : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hRegion : IsDoubleNullSolution 3 Λ G Ω r φ)
    (hr : ∀ q ∈ D, 0 < r q)
    (hBoundInt : IntervalIntegrable bound volume uIn (uEps ε)) :
    let E := inverseEpsilonCurve c Λ ε
    let B := firstStrip c Λ uIn ε
    let L := fun q => Real.log (Ω q)
    ∃ Q W R : ℝ × ℝ → ℝ,
      ∀ p ∈ D, p ∈ B → p.2 ∈ Icc l h →
      MapsTo (fun s : ℝ => (s,p.2)) (Icc p.1 (E p.2)) D →
      ∀ (J : Set ℝ), IsOpen J → J ⊆ Icc l h →
        let S := B ∩ Prod.snd ⁻¹' J
        S ⊆ D → S ⊆ closure (interior S) → IsDoubleNullSolution 3 Λ S Ω r φ →
        let U := partialU S
        let V := partialV S
        let M := U (V φ)
        let H := U (V r)
        let g₃ := fun p => (-5 * V r p * V M p - 4 * V (V r) p * M p -
          2 * H p * V (V φ) p - V H p * V φ p - V (V (V r)) p * U φ p) /
            (2 * Real.sqrt (r p))
        let n₃ := fun p => -(U φ p * V (V (V φ)) p + 2 * M p * V (V φ) p +
          V M p * V φ p) + Λ / 2 * V (V Ω) p
        (∀ q ∈ S, ∀ s,
          ‖(Ioc q.1 (E q.2)).indicator (fun t => g₃ (t,q.2)) s‖ ≤ bound s ∧
          ‖(Ioc q.1 (E q.2)).indicator (fun t => n₃ (t,q.2)) s‖ ≤ bound s) →
        Tendsto ((partialV S)^[3] φ) (𝓝[S] p) (𝓝 (Q p)) ∧
        Tendsto ((partialV S)^[3] L) (𝓝[S] p) (𝓝 (W p)) ∧
        Tendsto ((partialV S)^[4] r) (𝓝[S] p) (𝓝 (R p)) := by
  intro E B L
  obtain ⟨g,_,hScalar⟩ := seamC3S1_cubicScalarTraceWithC23Majorant hΛ hc hε hh hK hKr
    hKG hRange hD hGD hGc hCommon hRegion hr hBoundInt
  let star (p : ℝ × ℝ) := (E p.2,p.2)
  let Q (p : ℝ × ℝ) := (Real.sqrt (r (star p)) * ((partialV G)^[3] φ) (star p) +
    (∫ s in E p.2..p.1, g (s,p.2))) / Real.sqrt (r p)
  let U₀ := partialU D
  let V₀ := partialV D
  let M₀ := fun p => -(U₀ r p * V₀ φ p + V₀ r p * U₀ φ p) / (2 * r p)
  let H₀ := fun p => Λ / 2 * (Ω p * r p)
  let R₂ := fun p => V₀ L p * V₀ r p - r p * (V₀ φ p) ^ 2
  let M₁ := fun p => (-U₀ r p * V₀ (V₀ φ) p - 3 * V₀ r p * M₀ p -
    H₀ p * V₀ φ p - R₂ p * U₀ φ p) / (2 * r p)
  let n := fun p => -(U₀ φ p * Q p + 2 * M₀ p * V₀ (V₀ φ) p + M₁ p * V₀ φ p) +
    Λ / 2 * V₀ (V₀ Ω) p
  let W (p : ℝ × ℝ) := ((partialV G)^[3] L) (star p) +
    ∫ s in E p.2..p.1, n (s,p.2)
  let R (p : ℝ × ℝ) := W p * V₀ r p + 2 * V₀ (V₀ L) p * V₀ (V₀ r) p +
    V₀ L p * V₀ (V₀ (V₀ r)) p - V₀ (V₀ r) p * (V₀ φ p) ^ 2 -
    4 * V₀ r p * V₀ φ p * V₀ (V₀ φ) p - 2 * r p * (V₀ (V₀ φ) p) ^ 2 -
    2 * r p * V₀ φ p * Q p
  refine ⟨Q,W,R,?_⟩
  intro p hpD hpB hpv hSeam J hJ hJsub S hSD hSc hSol U V M H g₃ n₃ hBound
  have hneg : h < 0 := hh.trans (vCurveEps_neg c Λ ε _ hΛ hc (uEps_neg hε))
  have hE : Continuous E := by
    unfold E inverseEpsilonCurve
    exact ((Real.continuous_rpow_const (by positivity)).comp
      (continuous_id.neg.div_const _)).neg
  let P (w : ℝ) := (E w,w)
  have hP : MapsTo P (Icc l h) G := by
    intro w hw
    have h := hKG (hRange hw)
    change (E w, vCurveEps c Λ ε (E w)) ∈ G at h
    rwa [(rr64bW_inverseCurve hΛ hc (hw.2.trans_lt hneg)).2] at h
  let term (w : ℝ) := ((partialV G)^[3] L) (P w)
  have hL : ContDiffOn ℝ 3 L G :=
    hRegion.2.2.1.log (fun q hq => (hRegion.2.2.2.2.2.1 q hq).ne')
  have hTerm : ContinuousOn term (Icc l h) :=
    (Calc.contDiffOn_iterate_partialV hRegion.2.1 3 0 (by simpa using hL)).continuousOn.comp
      (hE.prodMk continuous_id).continuousOn hP
  have hSlices (q : ℝ × ℝ) (hq : q ∈ S) :=
    seamC3S1_firstStripContainedSlice hΛ hc hε hJ hq.1 ((hJsub hq.2).2.trans_lt hh) hq.2
  have hSeamB := seamC3S1_firstStripContainedSlice hΛ hc hε isOpen_univ hpB
    (hpv.2.trans_lt hh) (mem_univ p.2)
  have h₀ : uIn ≤ p.1 ∧ p.1 ≤ E p.2 ∧ E p.2 ≤ uEps ε := ⟨hpB.1.1,hSeamB.1⟩
  have hNear : ∀ᶠ q in 𝓝[S] p, q ∈ S := self_mem_nhdsWithin
  have hEnds : ∀ᶠ q in 𝓝[S] p, uIn ≤ q.1 ∧ q.1 ≤ E q.2 ∧ E q.2 ≤ uEps ε :=
    hNear.mono fun q hq => ⟨hq.1.1.1,(hSlices q hq).1⟩
  have hEnd : Tendsto (fun q : ℝ × ℝ => E q.2) (𝓝[S] p) (𝓝 (E p.2)) :=
    (hE.comp continuous_snd).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hG₃ : ∀ q ∈ S, ∀ s,
      ‖(Ioc q.1 (E q.2)).indicator (fun t => g₃ (t,q.2)) s‖ ≤ bound s :=
    fun q hq s => (hBound q hq s).1
  have hQ : Tendsto ((partialV S)^[3] φ) (𝓝[S] p) (𝓝 (Q p)) := hScalar p hpD hpB hpv hSeam J hJ hJsub hSD hSc hSol hG₃
  have hlim : ∀ᵐ s ∂volume, s ∈ Ioo p.1 (E p.2) →
      Tendsto (fun q : ℝ × ℝ => n₃ (s,q.2)) (𝓝[S] p) (𝓝 (n (s,p.2))) := by
    apply Eventually.of_forall
    intro s hs
    have hsI := Ioo_subset_Icc_self hs
    have hsD := hSeam hsI
    have hsB := (hSeamB.2.1 hsI).1
    have hsSeam : MapsTo (fun x : ℝ => (x,p.2)) (Icc s (E p.2)) D :=
      fun _ hx => hSeam ⟨hs.1.le.trans hx.1,hx.2⟩
    have hQs := hScalar (s,p.2) hsD hsB hpv hsSeam J hJ hJsub hSD hSc hSol hG₃
    have hKernel := seamC3S1_thirdLapseForcingOfCommonSolution hCommon hSol hSD hsD hSc hr
      (by simpa only [Function.iterate_succ_apply',Function.iterate_zero,Function.id_def] using hQs)
    have hSlice := seamC3S1_firstStripMovingSlice (J := J) hΛ hc hε hpB (hpv.2.trans_lt hh) hs
    have hLine : Tendsto (fun q : ℝ × ℝ => (s,q.2)) (𝓝[S] p) (𝓝[S] (s,p.2)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨(continuous_const.prodMk continuous_snd).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
          hSlice⟩
    exact hKernel.comp hLine
  have hReps (q : ℝ × ℝ) (hq : q ∈ S) :=
    seamC3S1_scalarLapseRepresentationsOnContainedSlice
      (μ := volume.restrict (Ι uIn (uEps ε))) (hSlices q hq).1.1 hSol
      (fun x hx => hr x (hSD hx)) hSc (hSlices q hq).2.1 (hSlices q hq).2.2
  have hMeas : ∀ᶠ q in 𝓝[S] p, AEStronglyMeasurable
      ((Ioc q.1 (E q.2)).indicator (fun s => n₃ (s,q.2))) (volume.restrict (Ι uIn (uEps ε))) :=
    hNear.mono (fun q hq => (hReps q hq).2.2.2.2.2.2.2)
  have hMaj : ∀ᶠ q in 𝓝[S] p, ∀ᵐ s ∂volume,
      s ∈ Ι uIn (uEps ε) → ‖(Ioc q.1 (E q.2)).indicator (fun t => n₃ (t,q.2)) s‖ ≤ bound s :=
    hNear.mono fun q hq => Eventually.of_forall fun s _ => (hBound q hq s).2
  have hInt := seamC3S1_integralWithMovingSlice h₀
    (continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hEnd hEnds
    hMeas hMaj hBoundInt hlim
  have hProj : Tendsto Prod.snd (𝓝[S] p) (𝓝[Icc l h] p.2) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      hNear.mono (fun q hq => hJsub (show q ∈ S from hq).2)⟩
  have hW : Tendsto ((partialV S)^[3] L) (𝓝[S] p) (𝓝 (W p)) := by
    apply (((hTerm p.2 hpv).tendsto.comp hProj).add hInt).congr'
    filter_upwards [hNear] with q hq
    have hCurve := seamC3S1_outgoingJetsOnMatchingCurve hΛ hc hε hK hKr hKG hGD hGc
      hCommon hRegion hr hJ ((hJsub hq.2).2.trans_lt hneg) hq.2 (hRange (hJsub hq.2))
      hSD hSc hSol L (by simp [L])
    have hRep := (hReps q hq).2.2.2.1
    simp only [Function.iterate_succ_apply',Function.iterate_zero,Function.id_def] at hCurve
    rw [hCurve] at hRep
    exact hRep.symm
  refine ⟨hQ,hW,?_⟩
  simpa only [Function.iterate_succ_apply',Function.iterate_zero,Function.id_def] using
    seamC3S1_fourthRadiusTraceOfCommonSolution hCommon hSol hSD hpD
      (by simpa only [Function.iterate_succ_apply',Function.iterate_zero,Function.id_def] using hQ)
      (by simpa only [Function.iterate_succ_apply',Function.iterate_zero,Function.id_def] using hW)

end CriticalCollapse.NonColl

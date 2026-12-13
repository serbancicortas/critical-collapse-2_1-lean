module

public import CriticalCollapse.Proofs.NonColl.SeamMovingMajorant
public import CriticalCollapse.Proofs.NonColl.SeamCommonScalarForcing
public import CriticalCollapse.Proofs.NonColl.SeamOutgoingTransport

@[expose] public section

namespace CriticalCollapse.NonColl

open Set Filter MeasureTheory NCData Elem Rrx294 RrChainC
open scoped Topology Interval

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, cubic scalar transport with C23 domination).
On either open side of a compact physical first-strip patch, integrate
the commuted scalar equation from the actual inverse matching curve.
A supplied physical C23 majorant controls every active slice.
The Region I curve term and dominated integral limit determine the
joint cubic trace on both sides, including the moving curve endpoint. -/
theorem seamC3S1_cubicScalarTraceWithC23Majorant
    {c Λ uIn ε l h : ℝ} {bound : ℝ → ℝ} {D G : Set (ℝ × ℝ)} {K : Set ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hc : cEps c ε ≠ 0) (hε : 0 < ε)
    (hh : h < epsilonSeam c Λ ε)
    (hK : IsOpen K) (hKr : K ⊆ Ioo uIn (uEps ε))
    (hKG : MapsTo (fun u => (u,vCurveEps c Λ ε u)) K G)
    (hRange : MapsTo (inverseEpsilonCurve c Λ ε) (Icc l h) K)
    (hD : IsClosed D) (hGD : G ⊆ D) (hGc : G ⊆ closure (interior G))
    (hCommon : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hRegion : IsDoubleNullSolution 3 Λ G Ω r φ)
    (hr : ∀ q ∈ D, 0 < r q) :
    IntervalIntegrable bound volume uIn (uEps ε) →
    let E := inverseEpsilonCurve c Λ ε
    ∃ g : ℝ × ℝ → ℝ, ContinuousOn g D ∧
      ∀ p ∈ D, p ∈ firstStrip c Λ uIn ε → p.2 ∈ Icc l h →
      MapsTo (fun s : ℝ => (s,p.2)) (Icc p.1 (E p.2)) D →
      let star := (E p.2,p.2)
      ∀ (J : Set ℝ), IsOpen J → J ⊆ Icc l h →
        let S := firstStrip c Λ uIn ε ∩ Prod.snd ⁻¹' J
        S ⊆ D → S ⊆ closure (interior S) → IsDoubleNullSolution 3 Λ S Ω r φ →
        let U := partialU S
        let V := partialV S
        let M := U (V φ)
        let H := U (V r)
        let source := fun x =>
          (-5 * V r x * V M x - 4 * V (V r) x * M x -
            2 * H x * V (V φ) x - V H x * V φ x - V (V (V r)) x * U φ x) /
              (2 * Real.sqrt (r x))
        (∀ q ∈ S, ∀ s,
          ‖(Ioc q.1 (E q.2)).indicator (fun t => source (t,q.2)) s‖ ≤ bound s) →
        Tendsto ((partialV S)^[3] φ) (𝓝[S] p)
          (𝓝 ((Real.sqrt (r star) * ((partialV G)^[3] φ) star +
            (∫ s in E p.2..p.1, g (s,p.2))) / Real.sqrt (r p))) := by
  intro hBoundInt E
  have hEnd := uEps_neg hε
  have hneg : h < 0 := hh.trans (vCurveEps_neg c Λ ε _ hΛ hc hEnd)
  let P (w : ℝ) := (E w,w)
  have hE : Continuous E := by
    unfold E inverseEpsilonCurve
    exact ((Real.continuous_rpow_const (by positivity)).comp
      (continuous_id.neg.div_const _)).neg
  have hP : MapsTo P (Icc l h) G := by
    intro w hw
    have h := hKG (hRange hw)
    change (E w, vCurveEps c Λ ε (E w)) ∈ G at h
    rwa [(rr64bW_inverseCurve hΛ hc (hw.2.trans_lt hneg)).2] at h
  let term (w : ℝ) := Real.sqrt (r (P w)) * ((partialV G)^[3] φ) (P w)
  have hφ₃ : ContinuousOn ((partialV G)^[3] φ) G :=
    (Calc.contDiffOn_iterate_partialV hRegion.2.1 3 0
      (by simpa using hRegion.2.2.2.2.1)).continuousOn
  have hTerm : ContinuousOn term (Icc l h) :=
    (hRegion.2.2.2.1.continuousOn.sqrt.mul hφ₃).comp
      (hE.prodMk continuous_id).continuousOn hP
  obtain ⟨g,hg,hForcing⟩ := seamC3S1_commonContinuousScalarIntegrand hCommon hr
  refine ⟨g,hg,?_⟩
  intro p hpD hpB hpv hSeam star J hJ hJsub S hSD hSc hSol U V M H source hBound
  let F (q : ℝ × ℝ) (s : ℝ) := source (s,q.2)
  have hSlices (q : ℝ × ℝ) (hq : q ∈ S) :=
    seamC3S1_firstStripContainedSlice hΛ hc hε hJ hq.1 ((hJsub hq.2).2.trans_lt hh) hq.2
  have hpE :=
    (seamC3S1_firstStripContainedSlice hΛ hc hε isOpen_univ hpB
      (hpv.2.trans_lt hh) (mem_univ p.2)).1
  have h₀ : uIn ≤ p.1 ∧ p.1 ≤ E p.2 ∧ E p.2 ≤ uEps ε := ⟨hpB.1.1,hpE⟩
  have hNear : ∀ᶠ q in 𝓝[S] p, q ∈ S := self_mem_nhdsWithin
  have hEnds : ∀ᶠ q in 𝓝[S] p, uIn ≤ q.1 ∧ q.1 ≤ E q.2 ∧ E q.2 ≤ uEps ε :=
    hNear.mono fun q hq => ⟨hq.1.1.1,(hSlices q hq).1⟩
  have hC : Tendsto (fun q : ℝ × ℝ => E q.2) (𝓝[S] p) (𝓝 (E p.2)) :=
    (hE.comp continuous_snd).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hInt := seamC3S1_movingTransportWithMajorant (F := F) hD hg h₀ hC hEnds
    (hNear.mono (fun q hq s hs =>
      let hx := (hSlices q hq).2.1 hs
      ⟨hSD hx,hForcing S hSD hSol hSc hx⟩))
    (hNear.mono hBound) hBoundInt hSeam
  have hProj : Tendsto Prod.snd (𝓝[S] p) (𝓝[Icc l h] p.2) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      hNear.mono (fun q hq => hJsub (show q ∈ S from hq).2)⟩
  have hR := ((hCommon.2.2.2.1.continuousOn p hpD).mono hSD).sqrt
  have hlim := ((hTerm p.2 hpv).tendsto.comp hProj).add hInt
  apply (hlim.div hR (Real.sqrt_pos.mpr (hr _ hpD)).ne').congr'
  filter_upwards [self_mem_nhdsWithin (a := p) (s := S)] with q hq
  obtain ⟨hqe,hSeg,hInterior⟩ := hSlices q hq
  have hCurve := seamC3S1_outgoingJetsOnMatchingCurve hΛ hc hε hK hKr hKG hGD hGc
    hCommon hRegion hr hJ ((hJsub hq.2).2.trans_lt hneg) hq.2 (hRange (hJsub hq.2))
    hSD hSc hSol φ (by simp)
  have hRep := (seamC3S1_scalarLapseRepresentationsOnContainedSlice (μ := volume)
    hqe.1 hSol (fun x hx => hr x (hSD hx)) hSc hSeg hInterior).2.1
  have hEq : Real.sqrt (r q) * ((partialV S)^[3] φ) q =
      term q.2 + (∫ s in E q.2..q.1, F q s) := by
    unfold term P
    rw [← hCurve]
    simpa only [Function.iterate_succ_apply', Function.iterate_zero, Function.id_def, Prod.eta] using hRep
  apply (div_eq_iff (Real.sqrt_pos.mpr (hr q (hSD hq))).ne').2
  change term q.2 + (∫ s in E q.2..q.1, F q s) = ((partialV S)^[3] φ) q * Real.sqrt (r q)
  rw [← hEq,mul_comm]

end CriticalCollapse.NonColl

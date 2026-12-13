module

public import CriticalCollapse.Proofs.NonColl.SeamOutgoingCurve
public import CriticalCollapse.Proofs.NonColl.SeamFirstStripSlices
public import CriticalCollapse.Proofs.NonColl.SeamContainedTransport
public import CriticalCollapse.Proofs.NonColl.SeamCommonLapseForcing

@[expose] public section

namespace CriticalCollapse.NonColl

open Set Filter MeasureTheory NCData Elem Rrx294 RrChainC
open scoped Topology Interval

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, outgoing transports).
On a closed positive-radius patch of the common solution, if the
matching curve runs through the Region I patch over the whole outgoing
interval, the first-strip sides have common continuous representatives
of the two outgoing cubic jets and the outgoing fourth radius jet.
The representations are obtained by integrating the equations on the
actual contained first-strip slices. -/
theorem seamC3S1_outgoingTracesFromCommonFirstStrip
    {c Λ uIn ε a b : ℝ} {T D : Set (ℝ × ℝ)} {K : Set ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hc : cEps c ε ≠ 0) (hε : 0 < ε)
    (hb : b < epsilonSeam c Λ ε)
    (hK : IsOpen K) (hKr : K ⊆ Ioo uIn (uEps ε))
    (hcurveT : MapsTo (fun u => (u,vCurveEps c Λ ε u)) K T)
    (hKrange : MapsTo (inverseEpsilonCurve c Λ ε) (Icc a b) K)
    (hDrange : MapsTo Prod.snd D (Icc a b))
    (hTD : T ⊆ D) (hTc : T ⊆ closure (interior T))
    (hcommon : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hI : IsDoubleNullSolution 3 Λ T Ω r φ)
    (hD : IsClosed D) (hr : ∀ q ∈ D, 0 < r q) :
    let L := fun q => Real.log (Ω q)
    ∃ Q W R : ℝ × ℝ → ℝ,
      ContinuousOn Q D ∧ ContinuousOn W D ∧ ContinuousOn R D ∧
      ∀ J : Set ℝ, IsOpen J →
        let S := firstStrip c Λ uIn ε ∩ Prod.snd ⁻¹' J
        S ⊆ D → S ⊆ closure (interior S) → IsDoubleNullSolution 3 Λ S Ω r φ →
        EqOn ((partialV S)^[3] φ) Q S ∧
          EqOn ((partialV S)^[3] L) W S ∧ EqOn ((partialV S)^[4] r) R S := by
  intro L
  let E := inverseEpsilonCurve c Λ ε
  let P (w : ℝ) := (E w,w)
  have hb0 := hb.trans (vCurveEps_neg c Λ ε _ hΛ hc (uEps_neg hε))
  have hP : MapsTo P (Icc a b) T := by
    intro w hw
    have hneg : w < 0 := hw.2.trans_lt hb0
    have hmem := hcurveT (hKrange hw)
    change (E w, vCurveEps c Λ ε (E w)) ∈ T at hmem
    rwa [(rr64bW_inverseCurve hΛ hc hneg).2] at hmem
  have hE : Continuous E := by
    unfold E inverseEpsilonCurve
    exact ((Real.continuous_rpow_const (by positivity)).comp
      (continuous_id.neg.div_const _)).neg
  have hPcont : Continuous P := hE.prodMk continuous_id
  have hPcomp : MapsTo (P ∘ Prod.snd) D T := hP.comp hDrange
  let Cφ (w : ℝ) := Real.sqrt (r (P w)) * (partialV T)^[3] φ (P w)
  let CL (w : ℝ) := (partialV T)^[3] L (P w)
  have hφ₃ : ContinuousOn ((partialV T)^[3] φ) T :=
    (Calc.contDiffOn_iterate_partialV hI.2.1 3 0 (by simpa using hI.2.2.2.2.1)).continuousOn
  have hL : ContDiffOn ℝ 3 L T := hI.2.2.1.log (fun p hp => (hI.2.2.2.2.2.1 p hp).ne')
  have hL₃ : ContinuousOn ((partialV T)^[3] L) T :=
    (Calc.contDiffOn_iterate_partialV hI.2.1 3 0 (by simpa using hL)).continuousOn
  have hCL : ContinuousOn (fun p : ℝ × ℝ => CL p.2) D :=
    hL₃.comp (hPcont.comp continuous_snd).continuousOn hPcomp
  have hCφ : ContinuousOn (fun p : ℝ × ℝ => Cφ p.2) D :=
    (hI.2.2.2.1.continuousOn.sqrt.mul hφ₃).comp
      (hPcont.comp continuous_snd).continuousOn hPcomp
  obtain ⟨Q, W, R, hQ, hW, hR, hrep⟩ := seamC3S1_commonThirdNormalTraces
    hcommon hD hr (hE.comp continuous_snd).continuousOn hCφ hCL
  refine ⟨Q, W, R, hQ, hW, hR, ?_⟩
  intro J hJ S hSD hSc hsol
  have hslice (q : ℝ × ℝ) (hq : q ∈ S) :=
    seamC3S1_firstStripContainedSlice hΛ hc hε hJ hq.1
      ((hDrange (hSD hq)).2.trans_lt hb) hq.2
  have hmaps (q : ℝ × ℝ) (hq : q ∈ S) :
      MapsTo (fun s : ℝ => (s,q.2)) (uIcc (E q.2) q.1) S := by
    rw [uIcc_comm, uIcc_of_le (hslice q hq).1.1]
    exact (hslice q hq).2.1
  have hjet (q : ℝ × ℝ) (hq : q ∈ S) :=
    seamC3S1_outgoingJetsOnMatchingCurve hΛ hc hε hK hKr hcurveT hTD hTc hcommon hI hr
      hJ ((hDrange (hSD hq)).2.trans_lt hb0) hq.2 (hKrange (hDrange (hSD hq)))
      hSD hSc hsol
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
      exact h)
    (by
      intro q hq
      have hLq := hjet q hq L (by simp [L])
      simp only [L, Function.iterate_succ_apply', Function.iterate_zero, Function.id_def] at hLq
      have h := (htransport q hq).2.2.2.1
      rw [hLq] at h
      exact h)
  simpa only [Function.iterate_succ_apply', Function.iterate_zero, Function.id_def] using hboth

end CriticalCollapse.NonColl

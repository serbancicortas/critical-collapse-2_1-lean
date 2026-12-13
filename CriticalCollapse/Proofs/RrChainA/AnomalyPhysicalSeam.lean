module

public import CriticalCollapse.Proofs.RrChainA.AnomalySeam

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set Filter Topology NCData Elem Rrx294 Ri211 DoubleNull

/-- Graph nodes RR-F1-H/RR-F1-L1, H-Gamma and correction R4
(RR-F1-DOWNSTREAM L24–26,L50–58): the physical second tilde-lapse jet
is continuous across the seam on the actual epsilon region. Its continuity
is derived from the frozen source solution and exact region geometry;
there is no hypothesis asserting continuity of a physical jet. This is
conditional on the displayed source solution, not its existence proof. -/
theorem rrF1H_physicalSecondJetContinuous {Λ c eps uIn a u : ℝ}
    (hΛ : Λ < 0) (hc : cEps c eps ≠ 0) (ha : a < 0)
    (huIn : uIn ≤ u) (hu : u < a) (hcurve : a < vCurveEps c Λ eps u)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ (regionIEps uIn a c Λ eps) Ω r φ) :
    let R := regionIEps uIn a c Λ eps
    ContinuousAt (fun v => partialV R (partialV R
      (fun q => Real.log (Ω q)-Real.log (garfinkleGamma (cEps c eps) q/2))) (u,v)) a := by
  intro R
  have hsub : R ⊆ GarfExact.D0 := by
    intro q hq
    exact ⟨hq.2.2.1,hq.2.2.2.trans_lt
      (vCurveEps_neg c Λ eps q.1 hΛ hc (hq.2.1.trans_lt ha))⟩
  have hG : ContDiffOn ℝ 3 (fun q => Real.log (garfinkleGamma (cEps c eps) q/2)) R := by
    apply (((GarfExact.garfExact_lapse_smooth (cEps c eps)).1.mono hsub).of_le (by simp)).congr
    intro q hq
    rw [LocexRi184.garfinkleGamma_eq _ (show q ∈ garfinkleDomain from hsub hq)]
    simp [GarfExact.gamma,GarfExact.lapse]
  have hlog : ContDiffOn ℝ 3 (fun q => Real.log (Ω q)-Real.log (garfinkleGamma (cEps c eps) q/2)) R :=
    (hs.2.2.1.log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')).sub hG
  have hv1 : ContDiffOn ℝ 2 (partialV R
      (fun q => Real.log (Ω q)-Real.log (garfinkleGamma (cEps c eps) q/2))) R :=
    contDiffOn_partialV hlog hs.2.1
  have hv2 : ContDiffOn ℝ 1 (partialV R (partialV R
      (fun q => Real.log (Ω q)-Real.log (garfinkleGamma (cEps c eps) q/2)))) R :=
    contDiffOn_partialV hv1 hs.2.1
  have hmap : MapsTo (fun v : ℝ => (u,v)) (Icc u (vCurveEps c Λ eps u)) R :=
    fun v hv => ⟨huIn,hu.le,hv.1,hv.2⟩
  have hpath : ContinuousOn (fun v : ℝ => (u,v)) (Icc u (vCurveEps c Λ eps u)) := by fun_prop
  exact ((hv2.continuousOn.comp hpath hmap) a ⟨hu.le,hcurve.le⟩).continuousAt (Icc_mem_nhds hu hcurve)

/-- Graph node RR-F1-L1, correction R4 (live graph NOTE and
RR-F1-DOWNSTREAM L24–26,L50–58): on the actual epsilon domain, subtracting
the actual background h2 creates the exact nonzero negative jump. The
physical jet remains continuous by the source solution. All anomaly
limits follow from the background equations and full centre data.
This is an analytic solution-level intermediate, not a full L1 export. -/
theorem rrF1L1_actualSecondJetJump {Λ c K uIn a u eps : ℝ}
    (hΛ : Λ < 0) (hK : 0 < K) (huIn : uIn < 0)
    (hP1 : K*|uIn|^(c^2+1) < 1) (hc : cEps c eps ≠ 0) (ha : a < 0)
    (he0 : 0 < eps) (he1 : eps ≤ 1)
    (huStart : uIn ≤ u) (hu : u < a) (hcurve : a < vCurveEps c Λ eps u)
    {Ω r φ ΩE rE φE : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hd : HasCenterData (regionK (c^2) K uIn) (phiCenterLog c) Ω r φ)
    (ht : (a,a) ∈ regionK (c^2) K uIn)
    (hsE : IsDoubleNullSolution 3 Λ (regionIEps uIn a c Λ eps) ΩE rE φE) :
    let D := regionK (c^2) K uIn
    let R := regionIEps uIn a c Λ eps
    let f := fun v => partialV R (partialV R
      (fun q => Real.log (ΩE q)-Real.log (garfinkleGamma (cEps c eps) q/2))) (u,v)
    let h2 := fun v => eps*(2-eps)*
      (partialV D (partialV D (partialV D r)) (a,v)/partialV D r (a,v)-
        (partialV D (partialV D r) (a,v)/partialV D r (a,v))^2)
    let E2 := fun v => f v - if a < v then h2 v else 0
    Tendsto E2 (𝓝[<] a) (𝓝 (f a)) ∧
    Tendsto E2 (𝓝[>] a) (𝓝 (f a-eps*(2-eps)*|Λ|/2)) ∧
    ¬ ContinuousAt E2 a := by
  intro D R f h2 E2
  have hf := rrF1H_physicalSecondJetContinuous hΛ hc ha huStart hu hcurve hsE
  have hh := (rrF1H_centerRightLimits hΛ hK huIn hP1 hs hd ht eps).2
  have hdelta : eps*(2-eps)*|Λ|/2 ≠ 0 := ne_of_gt (by
    have hΛabs : 0 < |Λ| := abs_pos.mpr hΛ.ne
    have htwo : 0 < 2-eps := by linarith only [he1]
    exact div_pos (mul_pos (mul_pos he0 htwo) hΛabs) (by norm_num))
  exact ⟨(rrF1L1_secondJetJump hf hh).1,(rrF1L1_secondJetJump hf hh).2,
    rrF1L1_secondJetNotContinuous hf hh hdelta⟩

end CriticalCollapse.RrChainA

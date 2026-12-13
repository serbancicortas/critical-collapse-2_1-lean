module

public import CriticalCollapse.Proofs.Riasm275.MetricRadialDivideJet
public import CriticalCollapse.Proofs.Riasm275.MetricCartesianRegular

@[expose] public section
namespace CriticalCollapse.Riasm275.MetricBridge
open Set Filter Topology

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810): radius is
smooth at every noncentral Cartesian point. -/
theorem cartesianRadius_contDiffAt_off {p : Fin 3 → ℝ} (h0 : cartesianRadius p ≠ 0) :
    ContDiffAt ℝ 2 cartesianRadius p := by
  have hsq : ContDiffAt ℝ 2 (fun q : Fin 3 → ℝ => q 1^2+q 2^2) p := by fun_prop
  exact hsq.sqrt (by intro h; exact h0 (by simp [cartesianRadius,h]))

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810): the actual
normalized Cartesian radius is C² within the original full chart at each
off-axis point, with no regularity assumption outside the source domain. -/
theorem radiusRatio_contDiffWithinAt_off {D : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ 2 r D) {p : Fin 3 → ℝ} (hp : p ∈ cartesianDomain D)
    (h0 : cartesianRadius p ≠ 0) :
    ContDiffWithinAt ℝ 2 (cartesianRadiusRatio r) (cartesianDomain D) p := by
  have H := (orbitLift_contDiffWithinAt_off hr hp h0).div
    (cartesianRadius_contDiffAt_off h0).contDiffWithinAt h0
  have hρ : Continuous cartesianRadius := by unfold cartesianRadius; fun_prop
  apply H.congr_of_eventuallyEq
  · have hn0 : ∀ᶠ q in 𝓝[cartesianDomain D] p, cartesianRadius q ≠ 0 :=
      mem_nhdsWithin_of_mem_nhds ((isOpen_ne_fun hρ continuous_const).mem_nhds h0)
    filter_upwards [hn0] with q hq
    simp [cartesianRadiusRatio,hq]
  · simp [cartesianRadiusRatio,h0]

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810): the C²
off-axis metric is C² within its original full chart at each off-axis
point, so its actual full-domain second partials are continuous there. -/
theorem cartesianMetric_contDiffWithinAt_off {D : Set (ℝ × ℝ)} {Ω r : ℝ × ℝ → ℝ}
    (hΩ : ContDiffOn ℝ 2 Ω D) (hr : ContDiffOn ℝ 2 r D)
    {p : Fin 3 → ℝ} (hp : p ∈ cartesianDomain D) (h0 : cartesianRadius p ≠ 0)
    (X Y : Fin 3 → ℝ) :
    ContDiffWithinAt ℝ 2 (fun q => cartesianMetric Ω r q X Y) (cartesianDomain D) p := by
  have hρ : Continuous cartesianRadius := by unfold cartesianRadius; fun_prop
  have hn : {q | q ∈ cartesianDomain D ∧ cartesianRadius q ≠ 0} ∈ 𝓝[cartesianDomain D] p :=
    inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds ((isOpen_ne_fun hρ continuous_const).mem_nhds h0))
  exact ((cartesianMetric_contDiff_offCentre hΩ hr X Y) p ⟨hp,h0⟩).mono_of_mem_nhdsWithin hn

end CriticalCollapse.Riasm275.MetricBridge

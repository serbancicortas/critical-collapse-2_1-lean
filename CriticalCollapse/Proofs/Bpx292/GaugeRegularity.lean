module

public import CriticalCollapse.Proofs.Bpx292.Gauge

@[expose] public section
namespace CriticalCollapse.Bpx292
open Set Filter Topology

/-- Graph node BP-GAUGE, incoming coordinate regularity: f is classically C4 on its half-open source interval and its
within derivative is exactly -2 partialU r, which is strictly positive.
No global extension of the background is assumed. -/
theorem bpGauge_regularity {Λ R vStar : ℝ} (hΛ : Λ < 0)
    (hv : 0 < vStar) (hvr : vStar < 2 * R) {φ₀ : ℝ → ℝ}
    {D₀ : Set (ℝ × ℝ)} {Ω0 r0 φ0Dev : ℝ × ℝ → ℝ}
    (hd0 : IsDevelopment 3 Λ R φ₀ D₀ Ω0 r0 φ0Dev)
    (hD₀Dom : D₀ = {p ∈ domainOfDependence R | p.1 < vStar}) :
    ContDiffOn ℝ 4 (incomingGauge r0 vStar) (Ico 0 vStar) ∧
    (∀ u ∈ Ico 0 vStar,
      HasDerivWithinAt (incomingGauge r0 vStar) (-2 * partialU D₀ r0 (u, vStar)) (Ico 0 vStar) u ∧
      derivWithin (incomingGauge r0 vStar) (Ico 0 vStar) u = -2 * partialU D₀ r0 (u, vStar) ∧
      0 < derivWithin (incomingGauge r0 vStar) (Ico 0 vStar) u) ∧
    incomingGauge r0 vStar 0 = -vStar ∧
    Tendsto (incomingGauge r0 vStar) (𝓝[<] vStar) (𝓝 0) := by
  have hline : ∀ u ∈ Ico 0 vStar, (u, vStar) ∈ D₀ := by
    intro u hu
    rw [hD₀Dom]
    exact ⟨⟨hu.1, hu.2.le, hvr.le⟩, hu.2⟩
  have hreg : ContDiffOn ℝ 4 r0 D₀ := by
    simpa using hd0.2.2.2.2.2.1.2.2.2.1
  have hf : ContDiffOn ℝ 4 (incomingGauge r0 vStar) (Ico 0 vStar) := by
    exact contDiffOn_const.mul (hreg.comp (contDiffOn_id.prodMk contDiffOn_const) hline)
  refine ⟨hf, ?_, ?_, ?_⟩
  · intro u hu
    have hdr : HasDerivWithinAt (incomingGauge r0 vStar)
        (-2 * partialU D₀ r0 (u, vStar)) (Ico 0 vStar) u := by
      exact (BpTsc.traceU_derivative
        (hreg.differentiableOn (by norm_num) (u, vStar) (hline u hu)) hline).const_mul (-2)
    have hder := hdr.derivWithin ((uniqueDiffOn_Ico 0 vStar) u hu)
    refine ⟨hdr, hder, ?_⟩
    rw [hder]
    have hneg := BpMon4.gt08_duRadiusNegative hd0 hΛ (hline u hu)
    linarith
  · have hh := (hd0.2.2.2.2.2.2.2.2 (0, vStar) ⟨rfl, hv.le, hvr.le⟩).1
    dsimp only [incomingGauge]
    linarith
  · have hrlim : Tendsto (fun u => r0 (u, vStar)) (𝓝[<] vStar) (𝓝 0) := by
      apply squeeze_zero' (g := fun u : ℝ => (vStar - u) / 2)
      · filter_upwards [Ioo_mem_nhdsLT hv] with u hu
        exact (BpMon4.gt08_radiusFlatBound hd0 hΛ (hline u ⟨hu.1.le, hu.2⟩)).1
      · filter_upwards [Ioo_mem_nhdsLT hv] with u hu
        exact (BpMon4.gt08_radiusFlatBound hd0 hΛ (hline u ⟨hu.1.le, hu.2⟩)).2
      · have hc : ContinuousAt (fun u : ℝ => (vStar - u) / 2) vStar := by fun_prop
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    change Tendsto (fun u => -2 * r0 (u, vStar)) (𝓝[<] vStar) (𝓝 0)
    simpa only [mul_zero] using hrlim.const_mul (-2)

end CriticalCollapse.Bpx292

module

public import CriticalCollapse.Proofs.BpChainA.BsAssembly
public import CriticalCollapse.Proofs.BpChainA.BackgroundAlgebra
public import CriticalCollapse.Proofs.BpChainA.Bootstrap

public import CriticalCollapse.Proofs.BpChainA.LocalRegion

@[expose] public section
namespace CriticalCollapse.BpChainA
open Set Filter Topology MeasureTheory Model2

/-- Graph node BP-BG#initial-values-delta, localized intrinsic normalized-strip proof: choose the source constants,
prove both cone initial values, and integrate A1 to obtain every delta bound.
All blueshift estimates are derived from the equations by bs_normalized_strip;
the source A2 hypothesis is retained although this step uses only A1. -/
theorem bg_local_initial_delta {Λ u0 v1 : ℝ} (hΛ : Λ < 0) (hu0 : u0 < 0) (hv1 : 0 < v1)
    {Ω2 r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ (Ico u0 0 ×ˢ Icc 0 v1) Ω2 r φ)
    (hreg : ∀ p ∈ Ico u0 0 ×ˢ Icc 0 v1, 0 < partialV (Ico u0 0 ×ˢ Icc 0 v1) r p)
    (hin : ∀ u ∈ Ico u0 0, r (u, 0) = -u / 2)
    (hout : ∀ v ∈ Icc 0 v1, r (u0, v) = (v - u0) / 2)
    (hm0 : ∀ u ∈ Ico u0 0, 1 ≤ hawkingMass Λ (Ico u0 0 ×ˢ Icc 0 v1) Ω2 r (u, 0))
    (vGamma : ℝ) (hvGamma : 0 < vGamma)
    (hgammaEdge : ∀ v ∈ Icc 0 (min vGamma v1),
      renormLapse (Ico u0 0 ×ˢ Icc 0 v1) Ω2 r (u0, v) ≤
        2 * renormLapse (Ico u0 0 ×ˢ Icc 0 v1) Ω2 r (u0, 0))
    (U V : ℝ)
    (A1 : ∀ q ∈ localBackgroundRegion u0 (bgWidth (-Λ) (Ω2 (u0, 0)) u0 v1 vGamma)
      (bgEpsilon (-Λ) (Ω2 (u0, 0))) (stripS (-Λ) u0 (Ico u0 0 ×ˢ Icc 0 v1) Ω2 r) U V,
      partialV (Ico u0 0 ×ˢ Icc 0 v1) r q ≤
        100 * Real.exp (-stripB (-Λ) u0 (Ico u0 0 ×ˢ Icc 0 v1) Ω2 r (q.1, 0)))
    (A2 : ∀ q ∈ localBackgroundRegion u0 (bgWidth (-Λ) (Ω2 (u0, 0)) u0 v1 vGamma)
      (bgEpsilon (-Λ) (Ω2 (u0, 0))) (stripS (-Λ) u0 (Ico u0 0 ×ˢ Icc 0 v1) Ω2 r) U V,
      renormLapse (Ico u0 0 ×ˢ Icc 0 v1) Ω2 r q ≤
        100 * renormLapse (Ico u0 0 ×ˢ Icc 0 v1) Ω2 r (q.1, 0)) :
    let D := Ico u0 0 ×ˢ Icc 0 v1
    let gamma := renormLapse D Ω2 r
    let b := stripB (-Λ) u0 D Ω2 r
    let s := stripS (-Λ) u0 D Ω2 r
    let eps5 := bgEpsilon (-Λ) (Ω2 (u0, 0))
    let v0 := bgWidth (-Λ) (Ω2 (u0, 0)) u0 v1 vGamma
    let P := localBackgroundRegion u0 v0 eps5 s U V
    0 < eps5 ∧ 0 < v0 ∧
    (∀ u ∈ Ico u0 0, partialV D r (u, 0) ≤ Real.exp (-b (u, 0))) ∧
    (∀ v ∈ Icc 0 v0, partialV D r (u0, v) = 1 / 2 ∧ gamma (u0, v) ≤ 2 * gamma (u0, 0)) ∧
    (∀ q ∈ P, bgDelta r q ≤ 200 * Real.exp (-b (q.1, 0)) * q.2 / |q.1| ∧
      200 * Real.exp (-b (q.1, 0)) * q.2 / |q.1| ≤ 200 * q.2 * |q.1| / u0 ^ 2 ∧
      200 * q.2 * |q.1| / u0 ^ 2 ≤ 1 / 10) := by
  let D := Ico u0 0 ×ˢ Icc 0 v1
  let gamma := renormLapse D Ω2 r
  let b := stripB (-Λ) u0 D Ω2 r
  let s := stripS (-Λ) u0 D Ω2 r
  let eps5 := bgEpsilon (-Λ) (Ω2 (u0, 0))
  let v0 := bgWidth (-Λ) (Ω2 (u0, 0)) u0 v1 vGamma
  let P := localBackgroundRegion u0 v0 eps5 s U V
  have hcorner : (u0, (0 : ℝ)) ∈ D := ⟨⟨le_rfl, hu0⟩, le_rfl, hv1.le⟩
  have ha0 := hs.2.2.2.2.2.1 _ hcorner
  have hwidth := bgWidth_bounds (neg_pos.mpr hΛ) ha0 hu0 hv1 hvGamma
  have hBS := bs_normalized_strip hΛ hu0 hv1 hs hreg hin hout hm0
  have hsmono : MonotoneOn s (Ico u0 0) := hBS.2.2.2.2.2.2.1
  have hs0 : ∀ u ∈ Ico u0 0, 0 ≤ s u := by
    intro u hu
    have hz : s u0 = 0 := by simp [s, stripS]
    rw [← hz]
    exact hsmono ⟨le_rfl, hu0⟩ hu hu.1
  have hsub : P ⊆ D := fun q hq => ⟨hq.1, hq.2.1.1, hq.2.1.2.trans hwidth.2.2.1⟩
  refine ⟨bgEpsilon_pos (neg_pos.mpr hΛ) ha0, hwidth.1, ?_, ?_, ?_⟩
  · intro u hu
    have hc := hBS.2.2.1 (u, 0) ⟨hu, le_rfl, hv1.le⟩
    linarith [Real.exp_pos (-b (u, 0))]
  · intro v hv
    exact ⟨normalized_outgoing_dv hu0 hv1 hs hout ⟨hv.1, hv.2.trans hwidth.2.2.1⟩,
      hgammaEdge v ⟨hv.1, le_min (hv.2.trans hwidth.2.2.2.2.2) (hv.2.trans hwidth.2.2.1)⟩⟩
  · intro q hq
    have hsegP : ∀ v ∈ Icc 0 q.2, (q.1, v) ∈ P := by
      intro v hv
      exact bg_local_region_past hsmono hs0 hq
        ⟨hq.1, hv.1, hv.2.trans hq.2.1.2⟩ ⟨le_rfl, hv.2⟩
    have hseg : ∀ v ∈ Icc 0 q.2, (q.1, v) ∈ D := fun v hv => hsub (hsegP v hv)
    have hr1 : ContDiffOn ℝ 1 r D := hs.2.2.2.1.of_le (by norm_num)
    have hdvc := (DoubleNull.contDiffOn_partialV (n := 0) hr1 hs.2.1).continuousOn
    have hvc : ContinuousOn (fun v => partialV D r (q.1, v)) (Icc 0 q.2) :=
      hdvc.comp (continuous_const.prodMk continuous_id).continuousOn hseg
    have hFTC := Energy2.integral_partialV_segment hs.2.1 hr1 (a := 0) (b := q.2) (u := q.1)
      (by simpa only [uIcc_of_le hq.2.1.1] using hseg)
    have hi := intervalIntegral.integral_mono_on hq.2.1.1
      (hvc.intervalIntegrable_of_Icc (μ := volume) hq.2.1.1)
      ((continuousOn_const (c := 100 * Real.exp (-b (q.1, 0)))).intervalIntegrable_of_Icc
        (μ := volume) hq.2.1.1) (fun v hv => A1 (q.1, v) (hsegP v hv))
    have hnormal : r (q.1, 0) = |q.1| / 2 := by rw [hin q.1 hq.1, abs_of_neg hq.1.2]
    have hinc : r q - |q.1| / 2 ≤ 100 * Real.exp (-b (q.1, 0)) * q.2 := by
      rw [hFTC, hnormal] at hi
      simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] using hi
    have hchain := bg_delta_chain hq.1 hq.2.1.1
      (hq.2.1.2.trans hwidth.2.2.2.1) hinc (hBS.2.2.2.2.1.2.2 q.1 hq.1)
    simpa only [bgDelta, hnormal] using hchain

end CriticalCollapse.BpChainA

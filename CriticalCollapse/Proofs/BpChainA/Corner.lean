module

public import CriticalCollapse.Proofs.BpChainA.BsAssembly
public import CriticalCollapse.Proofs.BpChainA.BackgroundRegion

@[expose] public section
namespace CriticalCollapse.BpChainA
open Set Filter Topology Model2

/-- Graph node BP-BG, corner choice:
continuity and positivity at the fixed background corner give a positive
outgoing width on which the renormalized lapse is at most twice its corner
value. The width is chosen before the region and contains no family parameter. -/
theorem bg_corner_width {Λ u0 v1 : ℝ} (hu0 : u0 < 0) (hv1 : 0 < v1)
    {Ω2 r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ (Ico u0 0 ×ˢ Icc 0 v1) Ω2 r φ)
    (hreg : ∀ p ∈ Ico u0 0 ×ˢ Icc 0 v1,
      0 < partialV (Ico u0 0 ×ˢ Icc 0 v1) r p) :
    ∃ vGamma : ℝ, 0 < vGamma ∧
      ∀ v ∈ Icc 0 (min vGamma v1),
        renormLapse (Ico u0 0 ×ˢ Icc 0 v1) Ω2 r (u0, v) ≤
          2 * renormLapse (Ico u0 0 ×ˢ Icc 0 v1) Ω2 r (u0, 0) := by
  let D := Ico u0 0 ×ˢ Icc 0 v1
  let g := fun v => renormLapse D Ω2 r (u0, v)
  have hcorner : (u0, (0 : ℝ)) ∈ D := ⟨⟨le_rfl, hu0⟩, le_rfl, hv1.le⟩
  have hg0 : 0 < g 0 := div_pos (hs.2.2.2.2.2.1 _ hcorner) (hreg _ hcorner)
  have hr1 : ContDiffOn ℝ 1 r D := hs.2.2.2.1.of_le (by norm_num)
  have hdvc := (DoubleNull.contDiffOn_partialV (n := 0) hr1 hs.2.1).continuousOn
  have hgc : ContinuousOn g (Icc 0 v1) :=
    (hs.2.2.1.continuousOn.div hdvc (fun p hp => (hreg p hp).ne')).comp
      (continuous_const.prodMk continuous_id).continuousOn
      (fun v hv => ⟨⟨le_rfl, hu0⟩, hv⟩)
  have he : ∀ᶠ v in 𝓝[Icc 0 v1] 0, g v < 2 * g 0 :=
    (hgc 0 ⟨le_rfl, hv1.le⟩).eventually (Iio_mem_nhds (by linarith))
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp he
  refine ⟨δ / 2, by positivity, ?_⟩
  intro v hv
  apply le_of_lt
  apply hsub
  refine ⟨?_, hv.1, hv.2.trans (min_le_right _ _)⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hv.1]
  exact (hv.2.trans (min_le_left _ _)).trans_lt (by linarith)

end CriticalCollapse.BpChainA

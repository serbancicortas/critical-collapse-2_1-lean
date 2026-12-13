module

public import CriticalCollapse.Proofs.Mgp282.WeakZero
public import Mathlib.Analysis.Normed.Group.Bounded

@[expose] public section
namespace CriticalCollapse.Mgp282
open Set MeasureTheory ContinuousLinearMap Filter
open scoped Convolution Topology Pointwise

/-- MASS-GAP L631: the standard normalized smooth convolution used to
approximate a C¹ compactly supported test. -/
noncomputable def smoothTest (φ : ContDiffBump (0 : ℝ × ℝ)) (θ : ℝ × ℝ → ℝ) :
    ℝ × ℝ → ℝ := φ.normed volume ⋆[lsmul ℝ ℝ, volume] θ

/-- Graph node MG-PSI-REG#stepE (MASS-GAP L631): convolution gives
smooth compactly supported approximating tests. -/
lemma smoothTest_regular (φ : ContDiffBump (0 : ℝ × ℝ)) {θ : ℝ × ℝ → ℝ}
    (hθ : Continuous θ) (hs : HasCompactSupport θ) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothTest φ θ) ∧ HasCompactSupport (smoothTest φ θ) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  exact ⟨φ.hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
    φ.contDiff_normed hθ.locallyIntegrable,
    HasCompactSupport.convolution (lsmul ℝ ℝ) φ.hasCompactSupport_normed hs⟩

/-- Graph node MG-PSI-REG#stepE (MASS-GAP L631): differentiation of a
mollified C¹ test is mollification of its continuous first derivative. -/
lemma smoothTest_direction (φ : ContDiffBump (0 : ℝ × ℝ)) {θ : ℝ × ℝ → ℝ}
    (hθ : ContDiff ℝ 1 θ) (hs : HasCompactSupport θ) (p v : ℝ × ℝ) :
    fderiv ℝ (smoothTest φ θ) p v =
      smoothTest φ (fun q => fderiv ℝ θ q v) p := by
  let : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hκ : Continuous (φ.normed (volume : Measure (ℝ × ℝ))) := φ.continuous_normed
  have hd := hs.hasFDerivAt_convolution_right (f := φ.normed volume) (μ := volume) (lsmul ℝ ℝ)
    hκ.locallyIntegrable hθ p
  change fderiv ℝ (φ.normed volume ⋆[lsmul ℝ ℝ, volume] θ) p v = _
  rw [hd.fderiv, convolution_precompR_apply _ hκ.locallyIntegrable
    (hs.fderiv ℝ) (hθ.continuous_fderiv (by norm_num))]
  rfl

/-- Graph node MG-PSI-REG#stepE (MASS-GAP L631): the approximating
tests and each of their first directional derivatives converge pointwise. -/
lemma smoothTest_tendsto {φ : ℕ → ContDiffBump (0 : ℝ × ℝ)}
    (hφ : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0))
    {θ : ℝ × ℝ → ℝ} (hθ : ContDiff ℝ 1 θ) (hs : HasCompactSupport θ) (p v : ℝ × ℝ) :
    Tendsto (fun n => smoothTest (φ n) θ p) atTop (𝓝 (θ p)) ∧
      Tendsto (fun n => fderiv ℝ (smoothTest (φ n) θ) p v) atTop (𝓝 (fderiv ℝ θ p v)) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  refine ⟨ContDiffBump.convolution_tendsto_right_of_continuous hφ hθ.continuous p, ?_⟩
  simp_rw [smoothTest_direction _ hθ hs]
  exact ContDiffBump.convolution_tendsto_right_of_continuous hφ
    ((hθ.continuous_fderiv (by norm_num)).clm_apply continuous_const) p

/-- Graph node MG-PSI-REG#stepE (MASS-GAP L631): the support of every
approximating test stays in a fixed compact thickening when the kernel
radii are bounded. -/
lemma smoothTest_support (φ : ContDiffBump (0 : ℝ × ℝ)) {θ : ℝ × ℝ → ℝ}
    (hs : HasCompactSupport θ) {δ : ℝ} (hδ : φ.rOut ≤ δ) :
    tsupport (smoothTest φ θ) ⊆ Metric.cthickening δ (tsupport θ) := by
  have hclosed : IsClosed (tsupport θ + Metric.closedBall (0 : ℝ × ℝ) δ) :=
    (hs.isCompact.add (isCompact_closedBall _ _)).isClosed
  have hsub : tsupport (smoothTest φ θ) ⊆ tsupport θ + Metric.closedBall (0 : ℝ × ℝ) δ := by
    apply closure_minimal _ hclosed
    apply (support_convolution_subset_swap (lsmul ℝ ℝ)).trans
    apply add_subset_add subset_closure
    rw [φ.support_normed_eq]
    exact Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hδ)
  intro p hp
  obtain ⟨q,hq,z,hz,rfl⟩ := hsub hp
  apply Metric.closedBall_subset_cthickening hq δ
  simpa [Metric.mem_closedBall, dist_eq_norm] using hz

/-- Graph node MG-PSI-REG#stepE (MASS-GAP L631): normalized positive
mollification preserves a global bound, providing domination for passage
to the C¹-test limit. -/
lemma smoothTest_bound (φ : ContDiffBump (0 : ℝ × ℝ)) {θ : ℝ × ℝ → ℝ}
    (hθ : Continuous θ) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ q, ‖θ q‖ ≤ C) (p : ℝ × ℝ) :
    ‖smoothTest φ θ p‖ ≤ C := by
  let : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have he := dist_convolution_le (μ := volume) (x₀ := p) (z₀ := (0 : ℝ)) hC
    φ.support_normed_eq.subset φ.nonneg_normed φ.integral_normed
    hθ.aestronglyMeasurable (fun q _ => by simpa only [dist_zero_right] using hb q)
  simpa [smoothTest, dist_zero_right] using he

end CriticalCollapse.Mgp282

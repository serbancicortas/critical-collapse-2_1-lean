module

public import CriticalCollapse.Proofs.Riasm275.MetricCartesianFirst

@[expose] public section
namespace CriticalCollapse.Riasm275.MetricBridge
open Set Filter Topology

/-- Graph node RIA-SG, regular-centre bridge (arXiv v1 L.810,L807-L823):
two mean-value estimates remove a quadratic radial zero uniformly along
the segment from the moving centre. This is a within-domain calculus helper. -/
theorem radial_quadratic_bound {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {M : ℝ}
    (hD : UniqueDiffOn ℝ D) (hconv : Convex ℝ D) (hf : ContDiffOn ℝ 2 f D)
    {q : ℝ × ℝ} (hq : q ∈ D) (hproj : centreProjection q ∈ D)
    (hoff : q.1 < q.2) (hf0 : f (centreProjection q) = 0)
    (hdf0 : fderivWithin ℝ f D (centreProjection q) = 0)
    (hbound : ∀ z ∈ segment ℝ (centreProjection q) q,
      ‖fderivWithin ℝ (fderivWithin ℝ f D) D z‖ ≤ M) :
    |f q / radialCoordinate q ^ 2| ≤ M := by
  let S := segment ℝ (centreProjection q) q
  have hSD : S ⊆ D := hconv.segment_subset hproj hq
  have hS : Convex ℝ S := convex_segment _ _
  have hρ : 0 < radialCoordinate q := by unfold radialCoordinate; linarith
  have hM : 0 ≤ M :=
    (norm_nonneg (fderivWithin ℝ (fderivWithin ℝ f D) D (centreProjection q))).trans
      (hbound _ (left_mem_segment ℝ _ _))
  have hSball : S ⊆ Metric.closedBall (centreProjection q) (radialCoordinate q) := by
    apply (convex_closedBall _ _).segment_subset
    · change dist (centreProjection q) (centreProjection q) ≤ radialCoordinate q
      simpa using hρ.le
    · change dist q (centreProjection q) ≤ radialCoordinate q
      rw [dist_eq_norm,dist_centreProjection hoff.le]
  have hdf := (hf.fderivWithin hD (m := 1) (by norm_num)).differentiableOn one_ne_zero
  have hdfbound : ∀ z ∈ S, ‖fderivWithin ℝ f D z‖ ≤ M*radialCoordinate q := by
    intro z hz
    have H := hS.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun w hw => (hdf w (hSD hw)).hasFDerivWithinAt.mono hSD) hbound
      (left_mem_segment ℝ _ _) hz
    rw [hdf0,sub_zero] at H
    have hzbound : ‖z-centreProjection q‖ ≤ radialCoordinate q := by
      have Hz := hSball hz
      change dist z (centreProjection q) ≤ radialCoordinate q at Hz
      simpa only [dist_eq_norm] using Hz
    exact H.trans (mul_le_mul_of_nonneg_left hzbound hM)
  have H := hS.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz => (hf.differentiableOn (by norm_num) z (hSD hz)).hasFDerivWithinAt.mono hSD)
    hdfbound (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  rw [hf0,sub_zero,dist_centreProjection hoff.le,Real.norm_eq_abs] at H
  rw [abs_div,abs_pow,abs_of_pos hρ]
  apply (div_le_iff₀ (sq_pos_of_pos hρ)).mpr
  nlinarith [H]

/-- Graph node RIA-SG, regular-centre bridge (arXiv v1 L.810,L807-L823):
a source C² function with zero centre value and first jet and zero second
jet at the limiting centre is o(rho²), jointly in time and radius. -/
theorem radial_quadratic_tendsto_zero {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {t : ℝ}
    (hD : UniqueDiffOn ℝ D) (hconv : Convex ℝ D) (hf : ContDiffOn ℝ 2 f D)
    (hproj : ∀ q ∈ D, centreProjection q ∈ D)
    (hf0 : ∀ q ∈ D, f (centreProjection q) = 0)
    (hdf0 : ∀ q ∈ D, fderivWithin ℝ f D (centreProjection q) = 0)
    (hp : (t,t) ∈ D)
    (hsecond : fderivWithin ℝ (fderivWithin ℝ f D) D (t,t) = 0) :
    Tendsto (fun q => f q / radialCoordinate q ^ 2)
      (𝓝[{q : ℝ × ℝ | q ∈ D ∧ q.1 < q.2}] (t,t)) (𝓝 0) := by
  have hc := ((hf.fderivWithin hD (m := 1) (by norm_num)).continuousOn_fderivWithin hD le_rfl)
    (t,t) hp
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ,hδ,Hδ⟩ := Metric.continuousWithinAt_iff.mp hc (ε/2) (by positivity)
  refine ⟨δ,hδ,?_⟩
  intro q hq hdist
  have hbase : dist (centreProjection q) (t,t) < δ :=
    (centreProjection_dist_le q t).trans_lt hdist
  have hsegD := hconv.segment_subset (hproj q hq.1) hq.1
  have hsegB : segment ℝ (centreProjection q) q ⊆ Metric.ball (t,t) δ :=
    (convex_ball _ _).segment_subset hbase hdist
  have hb : ∀ z ∈ segment ℝ (centreProjection q) q,
      ‖fderivWithin ℝ (fderivWithin ℝ f D) D z‖ ≤ ε/2 := by
    intro z hz
    have H := Hδ (hsegD hz) (hsegB hz)
    rw [hsecond,dist_zero_right] at H
    exact H.le
  have H := radial_quadratic_bound hD hconv hf hq.1 (hproj q hq.1) hq.2
    (hf0 q hq.1) (hdf0 q hq.1) hb
  rw [Real.dist_eq,sub_zero]
  exact H.trans_lt (by linarith)

end CriticalCollapse.Riasm275.MetricBridge

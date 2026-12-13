module

public import CriticalCollapse.Proofs.Riasm275.MetricRadialDivision

@[expose] public section
namespace CriticalCollapse.Riasm275.MetricBridge
open Set Filter Topology

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810,L807-L823):
a uniform derivative bound on the moving radial segment controls a
divided source remainder, for scalar fields and their tensor derivatives. -/
theorem radial_norm_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → V} {M : ℝ}
    (hconv : Convex ℝ D) (hf : DifferentiableOn ℝ f D)
    {q : ℝ × ℝ} (hq : q ∈ D) (hproj : centreProjection q ∈ D)
    (hoff : q.1 < q.2) (hf0 : f (centreProjection q) = 0)
    (hbound : ∀ z ∈ segment ℝ (centreProjection q) q, ‖fderivWithin ℝ f D z‖ ≤ M) :
    ‖f q‖ / radialCoordinate q ≤ M := by
  have hSD := hconv.segment_subset hproj hq
  have H := (convex_segment (centreProjection q) q).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz => (hf z (hSD hz)).hasFDerivWithinAt.mono hSD) hbound
    (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  rw [hf0,sub_zero,dist_centreProjection hoff.le] at H
  exact (div_le_iff₀ (show 0 < radialCoordinate q by unfold radialCoordinate; linarith)).mpr H

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810,L807-L823):
the radial segment lies in the ball whose radius is the endpoint radius. -/
theorem radial_segment_norm_le {q z : ℝ × ℝ} (hoff : q.1 ≤ q.2)
    (hz : z ∈ segment ℝ (centreProjection q) q) :
    ‖z-centreProjection q‖ ≤ radialCoordinate q := by
  have hρ : 0 ≤ radialCoordinate q := by unfold radialCoordinate; linarith
  have H : segment ℝ (centreProjection q) q ⊆
      Metric.closedBall (centreProjection q) (radialCoordinate q) :=
    (convex_closedBall _ _).segment_subset (by simpa using hρ)
      (by change dist q (centreProjection q) ≤ _; rw [dist_eq_norm,dist_centreProjection hoff])
  exact H hz

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810,L807-L823):
a zero first source jet and a uniformly bounded source Hessian give a
quadratic radial bound for a vector or tensor valued remainder. -/
theorem radial_norm_second_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → V} {M : ℝ}
    (hD : UniqueDiffOn ℝ D) (hconv : Convex ℝ D) (hf : ContDiffOn ℝ 2 f D)
    {q : ℝ × ℝ} (hq : q ∈ D) (hproj : centreProjection q ∈ D)
    (hoff : q.1 < q.2) (hf0 : f (centreProjection q) = 0)
    (hdf0 : fderivWithin ℝ f D (centreProjection q) = 0)
    (hbound : ∀ z ∈ segment ℝ (centreProjection q) q,
      ‖fderivWithin ℝ (fderivWithin ℝ f D) D z‖ ≤ M) :
    ‖f q‖ / radialCoordinate q^2 ≤ M := by
  let S := segment ℝ (centreProjection q) q
  have hSD : S ⊆ D := hconv.segment_subset hproj hq
  have hM : 0 ≤ M := (norm_nonneg
    (fderivWithin ℝ (fderivWithin ℝ f D) D (centreProjection q))).trans
      (hbound _ (left_mem_segment ℝ _ _))
  have hdf := (hf.fderivWithin hD (m := 1) (by norm_num)).differentiableOn one_ne_zero
  have hb : ∀ z ∈ S, ‖fderivWithin ℝ f D z‖ ≤ M*radialCoordinate q := by
    intro z hz
    have H := (convex_segment (centreProjection q) q).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun w hw => (hdf w (hSD hw)).hasFDerivWithinAt.mono hSD) hbound
      (left_mem_segment ℝ _ _) hz
    rw [hdf0,sub_zero] at H
    exact H.trans (mul_le_mul_of_nonneg_left (radial_segment_norm_le hoff.le hz) hM)
  have H := radial_norm_bound hconv (hf.differentiableOn (by norm_num)) hq hproj hoff hf0 hb
  have hρ : 0 < radialCoordinate q := by unfold radialCoordinate; linarith
  apply (div_le_iff₀ (sq_pos_of_pos hρ)).mpr
  have H' := (div_le_iff₀ hρ).mp H
  nlinarith

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810,L807-L823):
continuous first source derivatives and a vanishing limiting derivative
make a first divided radial remainder tend jointly to zero. -/
theorem radial_norm_tendsto_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → V} {t : ℝ}
    (hD : UniqueDiffOn ℝ D) (hconv : Convex ℝ D) (hf : ContDiffOn ℝ 1 f D)
    (hproj : ∀ q ∈ D, centreProjection q ∈ D)
    (hf0 : ∀ q ∈ D, f (centreProjection q) = 0)
    (hp : (t,t) ∈ D) (hfirst : fderivWithin ℝ f D (t,t) = 0) :
    Tendsto (fun q => ‖f q‖ / radialCoordinate q)
      (𝓝[{q : ℝ × ℝ | q ∈ D ∧ q.1 < q.2}] (t,t)) (𝓝 0) := by
  have hc := (hf.continuousOn_fderivWithin hD le_rfl) (t,t) hp
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ,hδ,Hδ⟩ := Metric.continuousWithinAt_iff.mp hc (ε/2) (by positivity)
  refine ⟨δ,hδ,?_⟩
  intro q hq hdist
  have hsegD := hconv.segment_subset (hproj q hq.1) hq.1
  have hsegB : segment ℝ (centreProjection q) q ⊆ Metric.ball (t,t) δ :=
    (convex_ball _ _).segment_subset ((centreProjection_dist_le q t).trans_lt hdist) hdist
  have hb : ∀ z ∈ segment ℝ (centreProjection q) q, ‖fderivWithin ℝ f D z‖ ≤ ε/2 := by
    intro z hz
    have H := Hδ (hsegD hz) (hsegB hz)
    rw [hfirst,dist_zero_right] at H
    exact H.le
  have H := radial_norm_bound hconv (hf.differentiableOn one_ne_zero) hq.1
    (hproj q hq.1) hq.2 (hf0 q hq.1) hb
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (norm_nonneg _) (by
    unfold radialCoordinate; linarith [hq.2]))]
  exact H.trans_lt (by linarith)

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810,L807-L823):
continuous source Hessians give a uniform quadratic divided-remainder
limit for scalar fields and their first derivative tensors. -/
theorem radial_norm_second_tendsto_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → V} {t : ℝ}
    (hD : UniqueDiffOn ℝ D) (hconv : Convex ℝ D) (hf : ContDiffOn ℝ 2 f D)
    (hproj : ∀ q ∈ D, centreProjection q ∈ D)
    (hf0 : ∀ q ∈ D, f (centreProjection q) = 0)
    (hdf0 : ∀ q ∈ D, fderivWithin ℝ f D (centreProjection q) = 0)
    (hp : (t,t) ∈ D)
    (hsecond : fderivWithin ℝ (fderivWithin ℝ f D) D (t,t) = 0) :
    Tendsto (fun q => ‖f q‖ / radialCoordinate q^2)
      (𝓝[{q : ℝ × ℝ | q ∈ D ∧ q.1 < q.2}] (t,t)) (𝓝 0) := by
  have hc := ((hf.fderivWithin hD (m := 1) (by norm_num)).continuousOn_fderivWithin hD le_rfl)
    (t,t) hp
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ,hδ,Hδ⟩ := Metric.continuousWithinAt_iff.mp hc (ε/2) (by positivity)
  refine ⟨δ,hδ,?_⟩
  intro q hq hdist
  have hsegD := hconv.segment_subset (hproj q hq.1) hq.1
  have hsegB : segment ℝ (centreProjection q) q ⊆ Metric.ball (t,t) δ :=
    (convex_ball _ _).segment_subset ((centreProjection_dist_le q t).trans_lt hdist) hdist
  have hb : ∀ z ∈ segment ℝ (centreProjection q) q,
      ‖fderivWithin ℝ (fderivWithin ℝ f D) D z‖ ≤ ε/2 := by
    intro z hz
    have H := Hδ (hsegD hz) (hsegB hz)
    rw [hsecond,dist_zero_right] at H
    exact H.le
  have H := radial_norm_second_bound hD hconv hf hq.1
    (hproj q hq.1) hq.2 (hf0 q hq.1) (hdf0 q hq.1) hb
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (norm_nonneg _) (sq_nonneg _))]
  exact H.trans_lt (by linarith)

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810,L807-L823):
the mean-value bound holds uniformly at every point of the radial segment. -/
theorem radial_norm_segment_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → V} {M : ℝ}
    (hconv : Convex ℝ D) (hf : DifferentiableOn ℝ f D)
    {q : ℝ × ℝ} (hq : q ∈ D) (hproj : centreProjection q ∈ D)
    (hoff : q.1 ≤ q.2) (hf0 : f (centreProjection q) = 0)
    (hbound : ∀ z ∈ segment ℝ (centreProjection q) q, ‖fderivWithin ℝ f D z‖ ≤ M) :
    ∀ z ∈ segment ℝ (centreProjection q) q, ‖f z‖ ≤ M*radialCoordinate q := by
  have hSD := hconv.segment_subset hproj hq
  have hM : 0 ≤ M := (norm_nonneg (fderivWithin ℝ f D (centreProjection q))).trans
    (hbound _ (left_mem_segment ℝ _ _))
  intro z hz
  have H := (convex_segment (centreProjection q) q).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun w hw => (hf w (hSD hw)).hasFDerivWithinAt.mono hSD) hbound
    (left_mem_segment ℝ _ _) hz
  rw [hf0,sub_zero] at H
  exact H.trans (mul_le_mul_of_nonneg_left (radial_segment_norm_le hoff hz) hM)

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810; RI-GAPS-A
L135-L136): a uniform third source derivative bound controls the cubic
divided remainder, entirely within the moving radial segment. -/
noncomputable local instance : Norm ((ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ))) := by
  exact ContinuousLinearMap.hasOpNorm (𝕜 := ℝ) (𝕜₂ := ℝ) (E := ℝ × ℝ)
    (F := (ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ)) (σ₁₂ := RingHom.id ℝ)

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810; RI-GAPS-A
L135-L136): a uniform third source derivative bound controls the cubic
divided remainder, entirely within the moving radial segment. -/
theorem radial_norm_third_bound
    {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {M : ℝ}
    (hD : UniqueDiffOn ℝ D) (hconv : Convex ℝ D) (hf : ContDiffOn ℝ 3 f D)
    {q : ℝ × ℝ} (hq : q ∈ D) (hproj : centreProjection q ∈ D)
    (hoff : q.1 < q.2) (hf0 : f (centreProjection q) = 0)
    (hdf0 : fderivWithin ℝ f D (centreProjection q) = 0)
    (hddf0 : fderivWithin ℝ (fderivWithin ℝ f D) D (centreProjection q) = 0)
    (hbound : ∀ z ∈ segment ℝ (centreProjection q) q,
      ‖fderivWithin ℝ (fderivWithin ℝ (fderivWithin ℝ f D) D) D z‖ ≤ M) :
    ‖f q‖ / radialCoordinate q^3 ≤ M := by
  have hdf := hf.fderivWithin hD (m := 2) (by norm_num)
  have hddf := hdf.fderivWithin hD (m := 1) (by norm_num)
  have H2 := radial_norm_segment_bound hconv (hddf.differentiableOn one_ne_zero)
    hq hproj hoff.le hddf0 hbound
  have H1 := radial_norm_segment_bound hconv (hdf.differentiableOn (by norm_num))
    hq hproj hoff.le hdf0 H2
  have H0 := radial_norm_bound hconv (hf.differentiableOn (by norm_num))
    hq hproj hoff hf0 H1
  have hρ : 0 < radialCoordinate q := by unfold radialCoordinate; linarith
  apply (div_le_iff₀ (pow_pos hρ 3)).mpr
  have H := (div_le_iff₀ hρ).mp H0
  nlinarith

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810; RI-GAPS-A
L135-L136): a continuous third source derivative with zero limiting value
gives the joint cubic divided-remainder limit for the radius residual. -/
theorem radial_norm_third_tendsto_zero
    {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {t : ℝ}
    (hD : UniqueDiffOn ℝ D) (hconv : Convex ℝ D) (hf : ContDiffOn ℝ 3 f D)
    (hproj : ∀ q ∈ D, centreProjection q ∈ D)
    (hf0 : ∀ q ∈ D, f (centreProjection q) = 0)
    (hdf0 : ∀ q ∈ D, fderivWithin ℝ f D (centreProjection q) = 0)
    (hddf0 : ∀ q ∈ D, fderivWithin ℝ (fderivWithin ℝ f D) D (centreProjection q) = 0)
    (hp : (t,t) ∈ D)
    (hthird : fderivWithin ℝ (fderivWithin ℝ (fderivWithin ℝ f D) D) D (t,t) = 0) :
    Tendsto (fun q => ‖f q‖ / radialCoordinate q^3)
      (𝓝[{q : ℝ × ℝ | q ∈ D ∧ q.1 < q.2}] (t,t)) (𝓝 0) := by
  have hc := (((hf.fderivWithin hD (m := 2) (by norm_num)).fderivWithin hD
    (m := 1) (by norm_num)).continuousOn_fderivWithin hD le_rfl) (t,t) hp
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ,hδ,Hδ⟩ := Metric.continuousWithinAt_iff.mp hc (ε/2) (by positivity)
  refine ⟨δ,hδ,?_⟩
  intro q hq hdist
  have hsegD := hconv.segment_subset (hproj q hq.1) hq.1
  have hsegB : segment ℝ (centreProjection q) q ⊆ Metric.ball (t,t) δ :=
    (convex_ball _ _).segment_subset ((centreProjection_dist_le q t).trans_lt hdist) hdist
  have hb : ∀ z ∈ segment ℝ (centreProjection q) q,
      ‖fderivWithin ℝ (fderivWithin ℝ (fderivWithin ℝ f D) D) D z‖ ≤ ε/2 := by
    intro z hz
    have H := Hδ (hsegD hz) (hsegB hz)
    rw [hthird,dist_zero_right] at H
    exact H.le
  have H := radial_norm_third_bound hD hconv hf hq.1
    (hproj q hq.1) hq.2 (hf0 q hq.1) (hdf0 q hq.1) (hddf0 q hq.1) hb
  have hρ : 0 < radialCoordinate q := by unfold radialCoordinate; linarith [hq.2]
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (norm_nonneg _) (pow_pos hρ 3).le)]
  exact H.trans_lt (by linarith)

end CriticalCollapse.Riasm275.MetricBridge

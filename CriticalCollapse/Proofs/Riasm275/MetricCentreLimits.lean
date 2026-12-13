module

public import CriticalCollapse.Proofs.Riasm275.MetricRegion
public import CriticalCollapse.Proofs.Riasm275.MetricCharts

@[expose] public section
namespace CriticalCollapse.Riasm275.MetricBridge
open Set Filter Topology Ri211 Riabc272 CentreExt

/-- Graph node RIA-SG, regular-centre bridge (RI-GAPS-A L19-L20): the
source Region I is convex; the negative power-law outer boundary is concave. -/
theorem convex_region {d K uIn : ℝ} (hd : 0 ≤ d) (hK : 0 ≤ K) :
    Convex ℝ (regionK d K uIn) := by
  intro p hp q hq a b ha hb hab
  have hup : p.1 < 0 := hp.2.1
  have huq : q.1 < 0 := hq.2.1
  have hu : a*p.1+b*q.1 < 0 := by
    simpa [smul_eq_mul] using (convex_Iio (0 : ℝ)) hup huq ha hb hab
  have hlow : uIn ≤ a*p.1+b*q.1 := by
    have H := add_le_add (mul_le_mul_of_nonneg_left hp.1 ha)
      (mul_le_mul_of_nonneg_left hq.1 hb)
    nlinarith [H]
  have hdiag : a*p.1+b*q.1 ≤ a*p.2+b*q.2 :=
    add_le_add (mul_le_mul_of_nonneg_left hp.2.2.1 ha)
      (mul_le_mul_of_nonneg_left hq.2.2.1 hb)
  have habs : |a*p.1+b*q.1| = a*|p.1|+b*|q.1| := by
    rw [abs_of_neg hu, abs_of_neg hup, abs_of_neg huq]
    ring
  have hpow := (convexOn_rpow (p := d+2) (by linarith : 1 ≤ d+2)).2
    (abs_nonneg p.1) (abs_nonneg q.1) ha hb hab
  simp only [smul_eq_mul, ← habs] at hpow
  have hbound := add_le_add (mul_le_mul_of_nonneg_left hp.2.2.2 ha)
    (mul_le_mul_of_nonneg_left hq.2.2.2 hb)
  have hmul := mul_le_mul_of_nonneg_left hpow hK
  change uIn ≤ a*p.1+b*q.1 ∧ a*p.1+b*q.1 < 0 ∧
    a*p.1+b*q.1 ≤ a*p.2+b*q.2 ∧
    a*p.2+b*q.2 ≤ -(K*|a*p.1+b*q.1|^(d+2))
  exact ⟨hlow,hu,hdiag,by nlinarith [hbound,hmul]⟩

/-- Paper L751: the projection to the centre at fixed t=(u+v)/2. -/
noncomputable def centreProjection (p : ℝ × ℝ) : ℝ × ℝ :=
  ((p.1+p.2)/2,(p.1+p.2)/2)

/-- Paper L751: rho=(v-u)/2 is the spatial polar coordinate. -/
noncomputable def radialCoordinate (p : ℝ × ℝ) : ℝ := (p.2-p.1)/2

/-- Graph node RIA-SG, regular-centre bridge (arXiv v1 L.810): centre
projection does not increase distance to a centre point. -/
theorem centreProjection_dist_le (p : ℝ × ℝ) (t : ℝ) :
    dist (centreProjection p) (t,t) ≤ dist p (t,t) := by
  simp only [Prod.dist_eq, Real.dist_eq, centreProjection, max_self]
  have h1 := (abs_le.mp (le_max_left |p.1-t| |p.2-t|)).1
  have h2 := (abs_le.mp (le_max_left |p.1-t| |p.2-t|)).2
  have h3 := (abs_le.mp (le_max_right |p.1-t| |p.2-t|)).1
  have h4 := (abs_le.mp (le_max_right |p.1-t| |p.2-t|)).2
  apply abs_le.mpr
  constructor <;> linarith

/-- Graph node RIA-SG, regular-centre bridge (arXiv v1 L.810): the length
of the segment from the centre projection is exactly rho in the source
product norm. -/
theorem dist_centreProjection {p : ℝ × ℝ} (hp : p.1 ≤ p.2) :
    ‖p-centreProjection p‖ = radialCoordinate p := by
  have hρ : 0 ≤ radialCoordinate p := by unfold radialCoordinate; linarith
  have he : p-centreProjection p = (-radialCoordinate p,radialCoordinate p) := by
    ext <;> dsimp [centreProjection,radialCoordinate] <;> ring
  rw [he]
  simp [Prod.norm_def, abs_of_nonneg hρ]

/-- Graph node RIA-SG, regular-centre bridge (RI-GAPS-A L19-L31): the
centre projection of every Region I point stays in Region I. -/
theorem centreProjection_mem_region {d K uIn : ℝ} (hd : 0 ≤ d) (hK : 0 < K)
    {p : ℝ × ℝ} (hp : p ∈ regionK d K uIn) :
    centreProjection p ∈ regionK d K uIn := by
  apply riaEs_region_triangle hd hK hp
  change p.1 ≤ (p.1+p.2)/2 ∧ (p.1+p.2)/2 ≤ (p.1+p.2)/2 ∧ (p.1+p.2)/2 ≤ p.2
  exact ⟨by linarith [hp.2.2.1],le_rfl,by linarith [hp.2.2.1]⟩

/-- Graph node RIA-SG, regular-centre bridge (arXiv v1 L.810,L807-L823):
a uniform derivative oscillation bound controls r/rho on a convex source
neighbourhood, with the centre value subtracted at the moving time. -/
theorem radius_ratio_bound {D S : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ}
    {t ε : ℝ} (hS : Convex ℝ S) (hSD : S ⊆ D)
    (hr : DifferentiableOn ℝ r D)
    (hu : partialU D r (t,t) = -1/2) (hv : partialV D r (t,t) = 1/2)
    (hbound : ∀ z ∈ S, ‖fderivWithin ℝ r D z - fderivWithin ℝ r D (t,t)‖ ≤ ε)
    {q : ℝ × ℝ} (hq : q ∈ S) (hproj : centreProjection q ∈ S)
    (hzero : r (centreProjection q) = 0) (hoff : q.1 < q.2) :
    |r q / radialCoordinate q - 1| ≤ ε := by
  have hρ : 0 < radialCoordinate q := by unfold radialCoordinate; linarith
  have hL : fderivWithin ℝ r D (t,t) (q-centreProjection q) = radialCoordinate q := by
    rw [Calc.fderivWithin_eq_partials, hu, hv]
    simp [centreProjection,radialCoordinate]
    ring
  have H := hS.norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun z hz => (hr z (hSD hz)).hasFDerivWithinAt.mono hSD) hbound hproj hq
  rw [hzero, sub_zero, hL, dist_centreProjection hoff.le, Real.norm_eq_abs] at H
  have he : r q / radialCoordinate q - 1 = (r q-radialCoordinate q)/radialCoordinate q := by
    field_simp
  rw [he, abs_div, abs_of_pos hρ]
  exact (div_le_iff₀ hρ).mpr H

/-- Graph node RIA-SG, regular-centre bridge (arXiv v1 L.810,L807-L823):
the centre-normalized first jets imply the joint limit r/rho to 1, without
assuming regularity outside the source domain. -/
theorem radius_ratio_tendsto {D : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ} {t : ℝ}
    (hD : UniqueDiffOn ℝ D) (hconv : Convex ℝ D) (hr : ContDiffOn ℝ 1 r D)
    (hproj : ∀ q ∈ D, centreProjection q ∈ D)
    (hzero : ∀ q ∈ D, r (centreProjection q) = 0)
    (hp : (t,t) ∈ D) (hu : partialU D r (t,t) = -1/2)
    (hv : partialV D r (t,t) = 1/2) :
    Tendsto (fun q => r q / radialCoordinate q)
      (𝓝[{q : ℝ × ℝ | q ∈ D ∧ q.1 < q.2}] (t,t)) (𝓝 1) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hc := (hr.continuousOn_fderivWithin hD le_rfl) (t,t) hp
  obtain ⟨δ,hδ,Hδ⟩ := Metric.continuousWithinAt_iff.mp hc (ε/2) (by positivity)
  refine ⟨δ,hδ,?_⟩
  intro q hq hdist
  let S := D ∩ Metric.ball (t,t) δ
  have hqS : q ∈ S := ⟨hq.1,hdist⟩
  have hpS : centreProjection q ∈ S :=
    ⟨hproj q hq.1, (centreProjection_dist_le q t).trans_lt hdist⟩
  have hosc : ∀ z ∈ S,
      ‖fderivWithin ℝ r D z - fderivWithin ℝ r D (t,t)‖ ≤ ε/2 := by
    intro z hz
    have H := Hδ hz.1 hz.2
    rw [dist_eq_norm] at H
    exact H.le
  have Hb := radius_ratio_bound (hconv.inter (convex_ball _ _))
    (fun z hz => hz.1) (hr.differentiableOn one_ne_zero) hu hv hosc hqS hpS
      (hzero q hq.1) hq.2
  rw [Real.dist_eq]
  exact Hb.trans_lt (by linarith)

/-- Graph node RIA-SG, regular-centre bridge (arXiv v1 L.810,L807-L823):
the source radius divided by rho tends jointly to 1 at every centre point
of Region I, derived solely from the source solution and centre gauge. -/
theorem radius_ratio_region {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
    (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hcentre : ∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ φ (t,t) = phiCenterLog c t)
    {t : ℝ} (ht : t ∈ Ico uIn 0) :
    Tendsto (fun q => r q / radialCoordinate q)
      (𝓝[{q : ℝ × ℝ | q ∈ regionK (c^2) K uIn ∧ q.1 < q.2}] (t,t)) (𝓝 1) := by
  have hP1 := riaBc_threshold_p1 hΛ hc hc1 hK huIn hcut
  have hp := riaSg_diagonal_mem (sq_nonneg c) hK huIn hP1 ht
  have hdiag : {z : ℝ | (z,z) ∈ regionK (c^2) K uIn} = Ico uIn 0 := by
    ext z
    exact ⟨fun hz => ⟨hz.1,hz.2.1⟩,
      fun hz => riaSg_diagonal_mem (sq_nonneg c) hK huIn hP1 hz⟩
  have hru : ContDiffOn ℝ 1 r (regionK (c^2) K uIn) :=
    hs.2.2.2.1.of_le (by norm_num)
  have hz (z : ℝ) (hzd : (z,z) ∈ regionK (c^2) K uIn) := (hcentre z hzd).1
  have hu := partialU_eq_neg_half_of_centre
    (hru.differentiableOn one_ne_zero _ hp) hz hp
    (by rw [hdiag]; exact uniqueDiffOn_Ico uIn 0 t ht) (hcentre t hp).2.1
  apply radius_ratio_tendsto hs.2.1 (convex_region (sq_nonneg c) hK.le) hru
    (fun q hq => centreProjection_mem_region (sq_nonneg c) hK hq) ?_ hp hu
    (hcentre t hp).2.1
  intro q hq
  exact (hcentre ((q.1+q.2)/2)
    (centreProjection_mem_region (sq_nonneg c) hK hq)).1

end CriticalCollapse.Riasm275.MetricBridge

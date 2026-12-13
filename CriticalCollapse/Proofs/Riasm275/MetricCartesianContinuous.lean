module

public import CriticalCollapse.Proofs.Riasm275.MetricCentreLimits

@[expose] public section
namespace CriticalCollapse.Riasm275.MetricBridge
open Set Filter Topology Ri211 Riabc272

/-- Paper L751: the regular Cartesian chart domain lying over an
orbit-space source domain D. -/
noncomputable def cartesianDomain (D : Set (ℝ × ℝ)) : Set (Fin 3 → ℝ) :=
  {p | cartesianOrbitPoint p ∈ D}

/-- Paper L751,L807-L823: the normalized radius r/rho, with its source
centre-normalized value 1 on collapsed circular orbits. -/
noncomputable def cartesianRadiusRatio (r : ℝ × ℝ → ℝ) (p : Fin 3 → ℝ) : ℝ :=
  if cartesianRadius p = 0 then 1 else r (cartesianOrbitPoint p) / cartesianRadius p

/-- Paper L751 transformed to Cartesian coordinates: contraction of a
spatial tangent vector with the radial unit vector, totalized by zero on
the axis. -/
noncomputable def radialProjection (p X : Fin 3 → ℝ) : ℝ :=
  p 1 / cartesianRadius p * X 1 + p 2 / cartesianRadius p * X 2

/-- Graph node RIA-SG, regular-centre bridge (arXiv v1 L.810): a Cartesian
coordinate component is bounded by the nonnegative radial coordinate. -/
theorem coordinate_abs_le_radius (p : Fin 3 → ℝ) :
    |p 1| ≤ cartesianRadius p ∧ |p 2| ≤ cartesianRadius p := by
  have h0 : 0 ≤ p 1 ^ 2 + p 2 ^ 2 := by positivity
  have hr0 : 0 ≤ cartesianRadius p := Real.sqrt_nonneg _
  have hrsq : cartesianRadius p ^ 2 = p 1 ^ 2 + p 2 ^ 2 := Real.sq_sqrt h0
  constructor <;> nlinarith [sq_abs (p 1),sq_abs (p 2),sq_nonneg (p 1),sq_nonneg (p 2)]

/-- Graph node RIA-SG, regular-centre bridge (arXiv v1 L.810): radial unit
vector components are uniformly bounded even as the polar axis is approached. -/
theorem coordinate_div_radius_bound (p : Fin 3 → ℝ) :
    |p 1 / cartesianRadius p| ≤ 1 ∧ |p 2 / cartesianRadius p| ≤ 1 := by
  by_cases h0 : cartesianRadius p = 0
  · simp [h0]
  have hr : 0 < cartesianRadius p := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
  obtain ⟨h1,h2⟩ := coordinate_abs_le_radius p
  constructor
  · rw [abs_div,abs_of_pos hr]
    exact (div_le_one hr).mpr h1
  · rw [abs_div,abs_of_pos hr]
    exact (div_le_one hr).mpr h2

/-- Graph node RIA-SG, regular-centre bridge (arXiv v1 L.810): contraction
with the radial direction is bounded by the tangent's fixed spatial components. -/
theorem radialProjection_bound (p X : Fin 3 → ℝ) :
    |radialProjection p X| ≤ |X 1|+|X 2| := by
  obtain ⟨h1,h2⟩ := coordinate_div_radius_bound p
  calc
    _ ≤ |p 1/cartesianRadius p * X 1| + |p 2/cartesianRadius p * X 2| := abs_add_le _ _
    _ = |p 1/cartesianRadius p| * |X 1| + |p 2/cartesianRadius p| * |X 2| := by
      rw [abs_mul,abs_mul]
    _ ≤ 1*|X 1|+1*|X 2| := add_le_add
      (mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
      (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
    _ = _ := by ring

/-- Graph node RIA-SG, regular-centre bridge (arXiv v1 L.810): the Cartesian
metric splits into continuous scalar coefficients and bounded radial projections.
The identity holds on the axis with the source-normalized radius ratio. -/
theorem cartesianMetric_split (Ω r : ℝ × ℝ → ℝ) (p X Y : Fin 3 → ℝ) :
    cartesianMetric Ω r p X Y =
      -Ω (cartesianOrbitPoint p)*X 0*Y 0 +
      cartesianRadiusRatio r p ^ 2 * (X 1*Y 1+X 2*Y 2) +
      (Ω (cartesianOrbitPoint p)-cartesianRadiusRatio r p ^ 2) *
        radialProjection p X * radialProjection p Y := by
  by_cases h0 : cartesianRadius p = 0
  · simp [cartesianMetric,cartesianRadiusRatio,radialProjection,h0]
    ring
  · simp only [cartesianMetric,cartesianRadiusRatio,h0,↓reduceIte]
    unfold cartesianForm radialProjection
    field_simp

/-- Graph node RIA-SG, regular-centre bridge (arXiv v1 L.810): the polar
orbit map in a Cartesian chart is continuous on all of the chart. -/
theorem cartesianOrbitPoint_continuous : Continuous cartesianOrbitPoint := by
  unfold cartesianOrbitPoint cartesianRadius
  fun_prop

/-- Graph node RIA-SG, regular-centre bridge (arXiv v1 L.810,L807-L823):
the normalized radius ratio is continuous in the regular Cartesian chart
at every centre point of Region I. -/
theorem cartesianRadiusRatio_continuous_centre {Λ c K uIn : ℝ}
    (hΛ : Λ < 0) (hc : 3/4 ≤ c^2) (hc1 : c^2 < 1) (hK : 0 < K)
    (huIn : uIn < 0) (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hcentre : ∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ φ (t,t) = phiCenterLog c t)
    {t : ℝ} (ht : t ∈ Ico uIn 0) :
    ContinuousWithinAt (cartesianRadiusRatio r)
      (cartesianDomain (regionK (c^2) K uIn)) ![t,0,0] := by
  have hraw := radius_ratio_region hΛ hc hc1 hK huIn hcut hs hcentre ht
  have hnorm : Tendsto (fun q => if radialCoordinate q = 0 then 1 else r q / radialCoordinate q)
      (𝓝[regionK (c^2) K uIn] (t,t)) (𝓝 1) := by
    rw [Metric.tendsto_nhdsWithin_nhds] at hraw ⊢
    intro ε hε
    obtain ⟨δ,hδ,Hδ⟩ := hraw ε hε
    refine ⟨δ,hδ,?_⟩
    intro q hq hdist
    by_cases h0 : radialCoordinate q = 0
    · simp [h0,hε]
    · have hoff : q.1 < q.2 := by
        have := hq.2.2.1
        unfold radialCoordinate at h0
        by_contra H
        have he : q.1 = q.2 := le_antisymm this (not_lt.mp H)
        simp [he] at h0
      simpa only [h0,↓reduceIte] using Hδ ⟨hq,hoff⟩ hdist
  have horbit : Tendsto cartesianOrbitPoint
      (𝓝[cartesianDomain (regionK (c^2) K uIn)] ![t,0,0])
      (𝓝[regionK (c^2) K uIn] (t,t)) := by
    have H := (cartesianOrbitPoint_continuous.continuousWithinAt (x := ![t,0,0])).tendsto_nhdsWithin
      (show MapsTo cartesianOrbitPoint (cartesianDomain (regionK (c^2) K uIn))
        (regionK (c^2) K uIn) from fun q hq => hq)
    simpa [cartesianOrbitPoint,cartesianRadius] using H
  have H := hnorm.comp horbit
  have he (p : Fin 3 → ℝ) : radialCoordinate (cartesianOrbitPoint p) = cartesianRadius p := by
    unfold radialCoordinate cartesianOrbitPoint
    ring
  change Tendsto (cartesianRadiusRatio r) _ (𝓝 (cartesianRadiusRatio r ![t,0,0]))
  have hz : cartesianRadiusRatio r ![t,0,0] = 1 := by
    simp [cartesianRadiusRatio,cartesianRadius]
  rw [hz]
  change Tendsto (fun p => if cartesianRadius p = 0 then 1 else
    r (cartesianOrbitPoint p) / cartesianRadius p) _ (𝓝 1)
  simpa only [Function.comp_def,he] using H

/-- Graph node RIA-SG, regular-centre bridge (arXiv v1 L.810,L807-L823):
the concrete Cartesian metric is continuous at the regular centre, using
the source first jets to remove its polar coordinate singularity. -/
theorem cartesianMetric_continuous_centre {Λ c K uIn : ℝ}
    (hΛ : Λ < 0) (hc : 3/4 ≤ c^2) (hc1 : c^2 < 1) (hK : 0 < K)
    (huIn : uIn < 0) (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hcentre : ∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ φ (t,t) = phiCenterLog c t)
    {t : ℝ} (ht : t ∈ Ico uIn 0) (X Y : Fin 3 → ℝ) :
    ContinuousWithinAt (fun p => cartesianMetric Ω r p X Y)
      (cartesianDomain (regionK (c^2) K uIn)) ![t,0,0] := by
  let D := regionK (c^2) K uIn
  let L := 𝓝[cartesianDomain D] ![t,0,0]
  have hp := riaSg_diagonal_mem (sq_nonneg c) hK huIn
    (riaBc_threshold_p1 hΛ hc hc1 hK huIn hcut) ht
  have hΩ1 := (hcentre t hp).2.2.1
  have horbit : Tendsto cartesianOrbitPoint L (𝓝[D] (t,t)) := by
    have H := (cartesianOrbitPoint_continuous.continuousWithinAt (x := ![t,0,0])).tendsto_nhdsWithin
      (show MapsTo cartesianOrbitPoint (cartesianDomain D) D from fun q hq => hq)
    simpa [L,cartesianOrbitPoint,cartesianRadius] using H
  have hA : Tendsto (fun p => Ω (cartesianOrbitPoint p)) L (𝓝 1) := by
    simpa only [Function.comp_def,hΩ1] using ((hs.2.2.1.continuousOn (t,t) hp).tendsto.comp horbit)
  have hrcont := cartesianRadiusRatio_continuous_centre hΛ hc hc1 hK huIn hcut hs hcentre ht
  have hB : Tendsto (fun p => cartesianRadiusRatio r p ^ 2) L (𝓝 1) := by
    simpa [cartesianRadiusRatio,cartesianRadius] using hrcont.tendsto.pow 2
  let C := (|X 1|+|X 2|)*(|Y 1|+|Y 2|)
  have hbound (p : Fin 3 → ℝ) :
      ‖(Ω (cartesianOrbitPoint p)-cartesianRadiusRatio r p ^ 2) *
          radialProjection p X * radialProjection p Y‖ ≤
      ‖Ω (cartesianOrbitPoint p)-cartesianRadiusRatio r p ^ 2‖*C := by
    simp only [Real.norm_eq_abs,abs_mul]
    simpa only [C,mul_assoc] using mul_le_mul_of_nonneg_left
      (mul_le_mul (radialProjection_bound p X) (radialProjection_bound p Y)
        (abs_nonneg _) (by positivity)) (abs_nonneg _)
  have hb : Tendsto (fun p => ‖Ω (cartesianOrbitPoint p)-cartesianRadiusRatio r p ^ 2‖*C)
      L (𝓝 0) := by simpa using ((hA.sub hB).norm.mul_const C)
  have hrem := squeeze_zero_norm' (Filter.Eventually.of_forall hbound) hb
  have H := (((hA.neg.mul_const (X 0)).mul_const (Y 0)).add
    (hB.mul_const (X 1*Y 1+X 2*Y 2))).add hrem
  change Tendsto (fun p => cartesianMetric Ω r p X Y) L (𝓝 (cartesianMetric Ω r ![t,0,0] X Y))
  rw [cartesianMetric_centre hΩ1]
  convert H using 1
  · funext p
    exact cartesianMetric_split Ω r p X Y
  · congr 1
    ring

end CriticalCollapse.Riasm275.MetricBridge

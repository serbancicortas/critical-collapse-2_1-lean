module

public import CriticalCollapse.Proofs.Riasm275.MetricCartesianFirst
public import CriticalCollapse.Proofs.Riasm275.MetricCartesianDomain
public import CriticalCollapse.Proofs.Riasm275.MetricJet

@[expose] public section
namespace CriticalCollapse.Riasm275.MetricBridge
open Set Filter Topology Ri211 Riabc272

/-- Paper L751 in regular Cartesian coordinates: the metric components
are the bilinear form applied to the three coordinate basis vectors. -/
noncomputable def cartesianMatrix (Ω r : ℝ × ℝ → ℝ) (p : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => cartesianMetric Ω r p (Pi.single i 1) (Pi.single j 1)

/-- Paper L751: inverse of the actual regular-chart metric matrix,
using matrix inversion rather than pointwise inversion of its components. -/
noncomputable def cartesianInverseMatrix (Ω r : ℝ × ℝ → ℝ) (p : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  @Inv.inv (Matrix (Fin 3) (Fin 3) ℝ) Matrix.inv (cartesianMatrix Ω r p)

/-- Paper L751,L756: first coordinate jet of the actual Cartesian
metric, using within-domain Fréchet derivatives on its chart domain. -/
noncomputable def cartesianFirstJet (D : Set (ℝ × ℝ)) (Ω r : ℝ × ℝ → ℝ)
    (p : Fin 3 → ℝ) (k i j : Fin 3) : ℝ :=
  fderivWithin ℝ (fun q => cartesianMatrix Ω r q i j) (cartesianDomain D) p (Pi.single k 1)

/-- Paper L751,L756-L762: second coordinate jet of the actual Cartesian
metric, using the agreed within-domain derivatives at every boundary. -/
noncomputable def cartesianSecondJet (D : Set (ℝ × ℝ)) (Ω r : ℝ × ℝ → ℝ)
    (p : Fin 3 → ℝ) (k l i j : Fin 3) : ℝ :=
  fderivWithin ℝ (fun q => cartesianFirstJet D Ω r q l i j)
    (cartesianDomain D) p (Pi.single k 1)

/-- Paper L131,L751,L756-L762: scalar curvature in the regular Cartesian
chart, computed from the inverse metric and its actual first and second
jets. It is independent of Lambda and the scalar field. Establishing C²
regularity of the chart metric remains a separate proof obligation. -/
noncomputable def cartesianScalarCurvature (D : Set (ℝ × ℝ)) (Ω r : ℝ × ℝ → ℝ)
    (p : Fin 3 → ℝ) : ℝ :=
  metricJetScalar (fun i j => cartesianInverseMatrix Ω r p i j)
    (cartesianFirstJet D Ω r p) (cartesianSecondJet D Ω r p)

/-- Paper L131,L751,L807-L823: metric scalar evaluated in a nondegenerate
polar chart off the axis and in the regular Cartesian chart on the axis.
This carrier contains only metric derivatives, never the source Einstein
on-shell curvature expression. The missing centre two-jet identification
is not encoded into its definition. -/
noncomputable def spacetimeScalarCurvature (D : Set (ℝ × ℝ)) (Ω r : ℝ × ℝ → ℝ)
    (q : ℝ × ℝ) : ℝ :=
  if q.1 = q.2 then cartesianScalarCurvature D Ω r ![q.1,0,0]
  else scalarCurvature D Ω r q

/-- Graph node RIA-SG, regular-centre bridge (arXiv v1 L.866-882): the
actual Cartesian metric matrix is Minkowski on the centre. -/
theorem cartesianMatrix_centre {Ω r : ℝ × ℝ → ℝ} {t : ℝ}
    (hΩ : Ω (t,t) = 1) : cartesianMatrix Ω r ![t,0,0] = centreInverseMetric := by
  ext i j
  rw [cartesianMatrix,cartesianMetric_centre hΩ]
  fin_cases i <;> fin_cases j <;> simp [centreInverseMetric]

/-- Graph node RIA-SG, regular-centre bridge (arXiv v1 L.866-882): the
inverse of the regular centre metric is the same Minkowski matrix. -/
theorem cartesianMatrix_inverse_centre {Ω r : ℝ × ℝ → ℝ} {t : ℝ}
    (hΩ : Ω (t,t) = 1) : cartesianInverseMatrix Ω r ![t,0,0] = centreInverseMetric := by
  unfold cartesianInverseMatrix
  rw [cartesianMatrix_centre hΩ]
  apply Matrix.inv_eq_left_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,centreInverseMetric,Fin.sum_univ_succ]


/-- Graph node RIA-SG, regular-centre bridge (arXiv v1 L.810,L807-L823):
the actual regular-chart first jet is zero, including at the initial centre.
Uniqueness of within-domain Cartesian derivatives is proved from the source
region geometry, rather than supplied as an extra premise. -/
theorem cartesianFirstJet_centre {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
    (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hpos : ∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p)
    (hcentre : ∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ φ (t,t) = phiCenterLog c t)
    {t : ℝ} (ht : t ∈ Ico uIn 0) :
    cartesianFirstJet (regionK (c^2) K uIn) Ω r ![t,0,0] = fun _ _ _ => 0 := by
  have hP1 := riaBc_threshold_p1 hΛ hc hc1 hK huIn hcut
  have hu := cartesianDomain_region_uniqueDiff (sq_nonneg c) hK huIn hP1
  have hp : ![t,0,0] ∈ cartesianDomain (regionK (c^2) K uIn) := by
    change cartesianOrbitPoint ![t,0,0] ∈ regionK (c^2) K uIn
    simpa [cartesianOrbitPoint,cartesianRadius] using riaSg_diagonal_mem (sq_nonneg c) hK huIn hP1 ht
  funext k i j
  have H := (cartesianMetric_first_zero hΛ hc hc1 hK huIn hcut hs hpos hcentre ht
    (Pi.single i 1) (Pi.single j 1)).fderivWithin (hu _ hp)
  change fderivWithin ℝ (fun q => cartesianMetric Ω r q (Pi.single i 1) (Pi.single j 1))
    (cartesianDomain (regionK (c^2) K uIn)) ![t,0,0] (Pi.single k 1) = 0
  rw [H]
  simp

/-- Graph node RIA-SG, regular-centre bridge (arXiv v1 L.810,L756-L762):
identifying the actual Cartesian second jet with the regular quadratic
jet suffices for its scalar contraction. This is a pointwise jet-calculus
helper, not an unconditional RIA-SG export. -/
theorem cartesianScalar_of_secondJet {D : Set (ℝ × ℝ)} {Ω r : ℝ × ℝ → ℝ}
    {t a b : ℝ} (hΩ : Ω (t,t) = 1)
    (hfirst : cartesianFirstJet D Ω r ![t,0,0] = fun _ _ _ => 0)
    (hsecond : cartesianSecondJet D Ω r ![t,0,0] = centreQuadraticJet a b) :
    cartesianScalarCurvature D Ω r ![t,0,0] = -2*a-12*b := by
  unfold cartesianScalarCurvature
  rw [cartesianMatrix_inverse_centre hΩ,hfirst,hsecond,centre_quadratic_scalar]

/-- Graph node RIA-SG, metric bridge (arXiv v1 L.810-828): the actual
metric scalar carrier equals the source trace at every noncentral Region I
point. No centre curvature or regularity premise is assumed. -/
theorem spacetimeScalar_eq_offCentre {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
    (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hpos : ∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p)
    {q : ℝ × ℝ} (hq : q ∈ regionK (c^2) K uIn) (hoff : q.1 < q.2) :
    spacetimeScalarCurvature (regionK (c^2) K uIn) Ω r q =
      doubleNullScalarCurvature Λ (regionK (c^2) K uIn) Ω φ q := by
  simp only [spacetimeScalarCurvature,ne_of_lt hoff,↓reduceIte]
  exact scalar_eq_region hΛ hc hc1 hK huIn hcut hs hpos hq hoff

/-- Graph node RIA-SG, regular-centre bridge (arXiv v1 L.810): the actual
Cartesian matrix away from the axis has the usual radial/angular form. -/
theorem cartesianMatrix_off {Ω r : ℝ × ℝ → ℝ} {p : Fin 3 → ℝ}
    (h0 : cartesianRadius p ≠ 0) :
    cartesianMatrix Ω r p =
      let A := Ω (cartesianOrbitPoint p)
      let B := (r (cartesianOrbitPoint p)/cartesianRadius p)^2
      let C := (A-B)/cartesianRadius p^2
      !![-A,0,0;0,B+C*(p 1)^2,C*p 1*p 2;0,C*p 1*p 2,B+C*(p 2)^2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cartesianMatrix,cartesianMetric,h0,cartesianForm] <;> ring

/-- Graph node RIA-SG, regular-centre bridge (arXiv v1 L.810): the determinant
of the actual Cartesian metric is negative away from the axis whenever
lapse and area radius are positive. -/
theorem cartesianMatrix_det_off {Ω r : ℝ × ℝ → ℝ} {p : Fin 3 → ℝ}
    (h0 : cartesianRadius p ≠ 0) :
    (cartesianMatrix Ω r p).det =
      -(Ω (cartesianOrbitPoint p))^2*(r (cartesianOrbitPoint p)/cartesianRadius p)^2 := by
  rw [cartesianMatrix_off h0]
  simp [Matrix.det_fin_three]
  let A := Ω (cartesianOrbitPoint p)
  let B := (r (cartesianOrbitPoint p)/cartesianRadius p)^2
  let C := (A-B)/cartesianRadius p^2
  change _ = -(A^2*B)
  calc
    _ = -A*(B^2+B*C*(p 1^2+p 2^2)) := by dsimp [A,B,C]; ring
    _ = _ := by
      have he : cartesianRadius p^2 = p 1^2+p 2^2 := Real.sq_sqrt (by positivity)
      rw [← he]
      dsimp [C]
      field_simp
      ring

/-- Graph node RIA-SG, regular-centre bridge (arXiv v1 L.810,L807-L823):
the actual regular-chart metric is nondegenerate throughout the chart,
including the collapsed circular orbits. -/
theorem cartesianMatrix_det_ne_zero {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution k Λ D Ω r φ)
    (hpos : ∀ q ∈ D, q.1 < q.2 → 0 < r q)
    {p : Fin 3 → ℝ} (hp : p ∈ cartesianDomain D) :
    (cartesianMatrix Ω r p).det ≠ 0 := by
  have hΩ := (hs.2.2.2.2.2.1 (cartesianOrbitPoint p) hp).ne'
  by_cases h0 : cartesianRadius p = 0
  · simpa [Matrix.det_fin_three,cartesianMatrix,cartesianMetric,h0] using neg_ne_zero.mpr hΩ
  · have hρ : 0 < cartesianRadius p := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
    have hoff : (cartesianOrbitPoint p).1 < (cartesianOrbitPoint p).2 := by
      change p 0-cartesianRadius p < p 0+cartesianRadius p
      linarith
    have hr := (hpos _ hp hoff).ne'
    rw [cartesianMatrix_det_off h0]
    exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hΩ)) (pow_ne_zero 2 (div_ne_zero hr h0))

/-- Graph node RIA-SG, metric bridge (RI-GAPS-A L329): the actual metric
scalar is continuous on the noncentral solution domain. -/
theorem spacetimeScalar_continuous_offCentre {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
    (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hpos : ∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p) :
    ContinuousOn (spacetimeScalarCurvature (regionK (c^2) K uIn) Ω r)
      {p : ℝ × ℝ | p ∈ regionK (c^2) K uIn ∧ p.1 < p.2} :=
  ((riaSg_curvature_continuous hs).mono (fun _ hp => hp.1)).congr
    (fun _ hp => spacetimeScalar_eq_offCentre hΛ hc hc1 hK huIn hcut hs hpos hp.1 hp.2)

/-- Graph node RIA-SG, metric bridge (RI-GAPS-A L329): the actual metric
scalar has the unique source-traced limit from noncentral points at every
solution point. The value of the actual Cartesian scalar at the centre is
not assumed in this limit theorem. -/
theorem spacetimeScalar_tendsto_region {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
    (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hpos : ∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p)
    {p : ℝ × ℝ} (hp : p ∈ regionK (c^2) K uIn) :
    Tendsto (spacetimeScalarCurvature (regionK (c^2) K uIn) Ω r)
      (𝓝[{q : ℝ × ℝ | q ∈ regionK (c^2) K uIn ∧ q.1 < q.2}] p)
      (𝓝 (doubleNullScalarCurvature Λ (regionK (c^2) K uIn) Ω φ p)) := by
  have H := ((riaSg_curvature_continuous hs) p hp).mono
    (show {q : ℝ × ℝ | q ∈ regionK (c^2) K uIn ∧ q.1 < q.2} ⊆
      regionK (c^2) K uIn from fun _ hq => hq.1)
  apply H.tendsto.congr'
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact (spacetimeScalar_eq_offCentre hΛ hc hc1 hK huIn hcut hs hpos hq.1 hq.2).symm

/-- Graph node RIA-SG, metric bridge (RI-GAPS-A L329): the actual
noncentral metric curvature tends to 6 Lambda-c²/t² on approach to every
centre point, for either sign of c. This is a punctured-chart limit, not a
claim that the still-unidentified Cartesian centre two-jet has that value. -/
theorem spacetimeScalar_limit_to_centre {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
    (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hpos : ∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p)
    (hcentre : ∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ φ (t,t) = phiCenterLog c t)
    {t : ℝ} (ht : t ∈ Ico uIn 0) :
    Tendsto (spacetimeScalarCurvature (regionK (c^2) K uIn) Ω r)
      (𝓝[{q : ℝ × ℝ | q ∈ regionK (c^2) K uIn ∧ q.1 < q.2}] (t,t))
      (𝓝 (6*Λ-c^2/t^2)) := by
  have hp := riaSg_diagonal_mem (sq_nonneg c) hK huIn
    (riaBc_threshold_p1 hΛ hc hc1 hK huIn hcut) ht
  have H := spacetimeScalar_tendsto_region hΛ hc hc1 hK huIn hcut hs hpos hp
  have hdata := riaBc_global_centerData hΛ hc hc1 hK huIn hcut hs hpos hcentre
  rw [riaSg_curvature_centre hdata ht.2 hp] at H
  exact H

end CriticalCollapse.Riasm275.MetricBridge

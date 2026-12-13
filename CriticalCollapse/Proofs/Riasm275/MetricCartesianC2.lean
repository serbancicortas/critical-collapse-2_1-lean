module

public import CriticalCollapse.Proofs.Riasm275.MetricOffAxisJet
public import CriticalCollapse.Proofs.Riasm275.MetricAxisGluing
public import CriticalCollapse.Proofs.Riasm275.MetricC2Criterion

@[expose] public section
namespace CriticalCollapse.Riasm275.MetricBridge
open Set Filter Topology Ri211 Riabc272

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810,L756-L762,
L807-L823): every actual Cartesian metric second-jet entry is continuous
on the full source chart, including the axis and initial boundary. -/
theorem cartesianSecondJet_continuousOn_region {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
    (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hpos : ∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p)
    (hcentre : ∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ φ (t,t) = phiCenterLog c t) (k l i j : Fin 3) :
    let D := regionK (c^2) K uIn
    ContinuousOn (fun p => cartesianSecondJet D Ω r p k l i j) (cartesianDomain D) := by
  let D := regionK (c^2) K uIn
  let E := cartesianDomain D
  have hP1 := riaBc_threshold_p1 hΛ hc hc1 hK huIn hcut
  have hE : UniqueDiffOn ℝ E := cartesianDomain_region_uniqueDiff (sq_nonneg c) hK huIn hP1
  apply cartesian_continuousOn_of_axis_off
  · intro p hp h0
    have H := cartesianMetric_contDiffWithinAt_off hs.2.2.1
      (hs.2.2.2.1.of_le (by norm_num)) hp h0 (Pi.single i 1) (Pi.single j 1)
    have hfirst : ContDiffWithinAt ℝ 1
        (fun q => fderivWithin ℝ (fun z => cartesianMetric Ω r z (Pi.single i 1) (Pi.single j 1))
          E q (Pi.single l 1)) E p :=
      H.fderivWithin_right_apply contDiffWithinAt_const hE (by norm_num) hp
    exact (hfirst.continuousWithinAt_fderivWithin hE one_ne_zero hp).clm_apply continuousWithinAt_const
  · have hdiag : {t : ℝ | ![t,0,0] ∈ E} = Ico uIn 0 := by
      ext t
      constructor
      · intro ht
        have hd : (t,t) ∈ D := by simpa [E,cartesianDomain,cartesianOrbitPoint,cartesianRadius] using ht
        exact ⟨hd.1,hd.2.1⟩
      · intro ht
        simpa [E,cartesianDomain,cartesianOrbitPoint,cartesianRadius] using
          riaSg_diagonal_mem (sq_nonneg c) hK huIn hP1 ht
    rw [hdiag]
    exact cartesianSecondJet_continuousOn_centre_region hΛ hc hc1 hK huIn hcut hs hpos hcentre k l i j
  · intro t ht
    have hd : (t,t) ∈ D := by simpa [E,cartesianDomain,cartesianOrbitPoint,cartesianRadius] using ht
    have htI : t ∈ Ico uIn 0 := ⟨hd.1,hd.2.1⟩
    have hval := congrArg (fun J => J k l i j)
      (cartesianSecondJet_region hΛ hc hc1 hK huIn hcut hs hpos hcentre htI)
    rw [hval]
    exact cartesianSecondJet_tendsto_off_region hΛ hc hc1 hK huIn hcut hs hpos hcentre htI k l i j

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810,L756-L762):
each actual regular Cartesian metric coefficient is C² on the full
chart domain, using within-domain derivatives at its initial boundary. -/
theorem cartesianMatrix_contDiff_two_region {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
    (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hpos : ∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p)
    (hcentre : ∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ φ (t,t) = phiCenterLog c t) (i j : Fin 3) :
    let D := regionK (c^2) K uIn
    ContDiffOn ℝ 2 (fun p => cartesianMatrix Ω r p i j) (cartesianDomain D) := by
  exact (cartesianMetric_basis_contDiff_two_iff_secondJet_region hΛ hc hc1 hK huIn hcut
    hs hpos hcentre i j).mpr (fun k l =>
      cartesianSecondJet_continuousOn_region hΛ hc hc1 hK huIn hcut hs hpos hcentre k l i j)

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810): the
Cartesian bilinear metric is the finite contraction of its actual matrix
coefficients with the two fixed Cartesian vectors. -/
theorem cartesianMetric_matrix_expansion (Ω r : ℝ × ℝ → ℝ) (p X Y : Fin 3 → ℝ) :
    cartesianMetric Ω r p X Y =
      ∑ i : Fin 3, ∑ j : Fin 3, (X i*Y j)*cartesianMatrix Ω r p i j := by
  by_cases h0 : cartesianRadius p = 0
  · simp [Fin.sum_univ_succ,cartesianMatrix,cartesianMetric,h0]
    ring
  · simp [Fin.sum_univ_succ,cartesianMatrix,cartesianMetric,cartesianForm,h0]
    ring

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810,L756-L762,
L807-L823): the actual Cartesian metric is C² on its complete regular
chart, under the original Region I source hypotheses alone. -/
theorem cartesianMetric_contDiff_two_region {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
    (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hpos : ∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p)
    (hcentre : ∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ φ (t,t) = phiCenterLog c t) (X Y : Fin 3 → ℝ) :
    let D := regionK (c^2) K uIn
    ContDiffOn ℝ 2 (fun p => cartesianMetric Ω r p X Y) (cartesianDomain D) := by
  let D := regionK (c^2) K uIn
  have hcoeff (i j : Fin 3) : ContDiffOn ℝ 2 (fun p => cartesianMatrix Ω r p i j) (cartesianDomain D) :=
    cartesianMatrix_contDiff_two_region hΛ hc hc1 hK huIn hcut hs hpos hcentre i j
  have H := ContDiffOn.sum (s := Finset.univ) (fun i _ =>
    ContDiffOn.sum (s := Finset.univ) (fun j _ =>
      (contDiffOn_const (c := X i*Y j)).mul (hcoeff i j)))
  exact H.congr (fun p _ => cartesianMetric_matrix_expansion Ω r p X Y)

end CriticalCollapse.Riasm275.MetricBridge

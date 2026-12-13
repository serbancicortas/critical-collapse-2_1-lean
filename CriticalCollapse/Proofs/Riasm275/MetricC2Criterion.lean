module

public import CriticalCollapse.Proofs.Riasm275.MetricCartesianDifferentiable

@[expose] public section
namespace CriticalCollapse.Riasm275.MetricBridge
open Set Filter Topology Ri211 Riabc272
open scoped ContDiff

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810,L756-L762):
for an actually twice differentiable function on a uniquely differentiable
domain, the remaining C² obligation is continuity of its second differential. -/
theorem contDiff_two_iff_second_continuous {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E} {f : E → ℝ}
    (hS : UniqueDiffOn ℝ S) (hf : DifferentiableOn ℝ f S)
    (hdf : DifferentiableOn ℝ (fderivWithin ℝ f S) S) :
    ContDiffOn ℝ 2 f S ↔
      ContinuousOn (fderivWithin ℝ (fderivWithin ℝ f S) S) S := by
  constructor
  · intro h
    exact (h.fderivWithin hS (show (1 : ℕ∞ω)+1 ≤ 2 by norm_num)).continuousOn_fderivWithin hS
      (by norm_num)
  · intro h
    apply (contDiffOn_succ_iff_fderivWithin (n := 1) hS).mpr
    refine ⟨hf,by simp,?_⟩
    apply (contDiffOn_succ_iff_fderivWithin (n := 0) hS).mpr
    exact ⟨hdf,by simp,contDiffOn_zero.mpr h⟩

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810,L756-L762):
under exactly the source hypotheses, full C² regularity of a Cartesian
metric coefficient is equivalent to continuity of its actual second
differential. No continuity premise is added to the source contract. -/
theorem cartesianMetric_contDiff_two_iff_region {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
    (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hpos : ∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p)
    (hcentre : ∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ φ (t,t) = phiCenterLog c t) (X Y : Fin 3 → ℝ) :
    let D := regionK (c^2) K uIn
    let E := cartesianDomain D
    let f := fun p => cartesianMetric Ω r p X Y
    ContDiffOn ℝ 2 f E ↔ ContinuousOn (fderivWithin ℝ (fderivWithin ℝ f E) E) E := by
  have hP1 := riaBc_threshold_p1 hΛ hc hc1 hK huIn hcut
  have hE := cartesianDomain_region_uniqueDiff (sq_nonneg c) hK huIn hP1
  exact contDiff_two_iff_second_continuous hE
    ((cartesianMetric_contDiff_one_region hΛ hc hc1 hK huIn hcut hs hpos hcentre X Y).differentiableOn
      (by norm_num))
    (cartesianMetric_twiceDifferentiable_region hΛ hc hc1 hK huIn hcut hs hpos hcentre X Y)

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810): continuity
of each Cartesian basis evaluation gives continuity of a covector field. -/
theorem covector_continuousOn_of_basis {S : Set (Fin 3 → ℝ)}
    {F : (Fin 3 → ℝ) → ((Fin 3 → ℝ) →L[ℝ] ℝ)}
    (h : ∀ i : Fin 3, ContinuousOn (fun p => F p (Pi.single i 1)) S) :
    ContinuousOn F S := by
  have H := (((h 0).smul (continuousOn_const (c :=
    (ContinuousLinearMap.proj (0 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ)))).add
    ((h 1).smul (continuousOn_const (c :=
    (ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ))))).add
    ((h 2).smul (continuousOn_const (c :=
    (ContinuousLinearMap.proj (2 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ))))
  apply H.congr
  intro p hp
  exact clm_cartesian_decomp (F p)

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810): C^k
regularity of the three Cartesian basis evaluations gives C^k regularity
of the full covector field. -/
theorem covector_contDiffOn_of_basis {S : Set (Fin 3 → ℝ)} {n : ℕ∞ω}
    {F : (Fin 3 → ℝ) → ((Fin 3 → ℝ) →L[ℝ] ℝ)}
    (h : ∀ i : Fin 3, ContDiffOn ℝ n (fun p => F p (Pi.single i 1)) S) :
    ContDiffOn ℝ n F S := by
  have H := (((h 0).smul_const (ContinuousLinearMap.proj (0 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ)).add
    ((h 1).smul_const (ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ))).add
    ((h 2).smul_const (ContinuousLinearMap.proj (2 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ))
  apply H.congr
  intro p hp
  exact clm_cartesian_decomp (F p)

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810,L756-L762):
for an actually twice differentiable Cartesian coefficient, C² is
exactly continuity of its nine actual coordinate second partials. -/
theorem cartesian_contDiff_two_iff_secondPartials {S : Set (Fin 3 → ℝ)}
    {f : (Fin 3 → ℝ) → ℝ} (hS : UniqueDiffOn ℝ S)
    (hf : DifferentiableOn ℝ f S)
    (hdf : DifferentiableOn ℝ (fderivWithin ℝ f S) S) :
    ContDiffOn ℝ 2 f S ↔ ∀ k l : Fin 3, ContinuousOn
      (fun p => fderivWithin ℝ (fun q => fderivWithin ℝ f S q (Pi.single l 1)) S p
        (Pi.single k 1)) S := by
  constructor
  · intro h k l
    have h1 : ContDiffOn ℝ 1 (fun p => fderivWithin ℝ f S p (Pi.single l 1)) S :=
      (h.fderivWithin hS (by norm_num)).clm_apply contDiffOn_const
    exact (h1.continuousOn_fderivWithin hS (by norm_num)).clm_apply continuousOn_const
  · intro h
    apply (contDiffOn_succ_iff_fderivWithin (n := 1) hS).mpr
    refine ⟨hf,by simp,?_⟩
    apply covector_contDiffOn_of_basis
    intro l
    apply (contDiffOn_succ_iff_fderivWithin (n := 0) hS).mpr
    refine ⟨fun p hp => (hdf p hp).clm_apply (differentiableWithinAt_const _),by simp,?_⟩
    apply contDiffOn_zero.mpr
    apply covector_continuousOn_of_basis
    intro k
    exact h k l

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810,L756-L762):
under exactly the source hypotheses, a metric coefficient is C² exactly
when all nine entries of its actual coordinate second jet are continuous.
This theorem isolates the remaining axis continuity obligation. -/
theorem cartesianMetric_basis_contDiff_two_iff_secondJet_region {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
    (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hpos : ∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p)
    (hcentre : ∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ φ (t,t) = phiCenterLog c t) (i j : Fin 3) :
    let D := regionK (c^2) K uIn
    let E := cartesianDomain D
    ContDiffOn ℝ 2 (fun p => cartesianMatrix Ω r p i j) E ↔
      ∀ k l : Fin 3, ContinuousOn (fun p => cartesianSecondJet D Ω r p k l i j) E := by
  have hP1 := riaBc_threshold_p1 hΛ hc hc1 hK huIn hcut
  have hE := cartesianDomain_region_uniqueDiff (sq_nonneg c) hK huIn hP1
  exact cartesian_contDiff_two_iff_secondPartials hE
    ((cartesianMetric_contDiff_one_region hΛ hc hc1 hK huIn hcut hs hpos hcentre
      (Pi.single i 1) (Pi.single j 1)).differentiableOn (by norm_num))
    (cartesianMetric_twiceDifferentiable_region hΛ hc hc1 hK huIn hcut hs hpos hcentre
      (Pi.single i 1) (Pi.single j 1))

end CriticalCollapse.Riasm275.MetricBridge

module

public import CriticalCollapse.Proofs.Riasm275.MetricCentreSecondJet

@[expose] public section
namespace CriticalCollapse.Riasm275.MetricBridge
open Set Filter Topology Ri211 Riabc272

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810): a Cartesian
covector is the sum of its coordinate basis evaluations. -/
theorem clm_cartesian_decomp (L : (Fin 3 → ℝ) →L[ℝ] ℝ) :
    L = L (Pi.single 0 1) • ContinuousLinearMap.proj 0+
      L (Pi.single 1 1) • ContinuousLinearMap.proj 1+
      L (Pi.single 2 1) • ContinuousLinearMap.proj 2 := by
  apply ContinuousLinearMap.ext
  intro v
  have hv : v = v 0 • Pi.single 0 1+v 1 • Pi.single 1 1+v 2 • Pi.single 2 1 := by
    ext i
    fin_cases i <;> simp
  calc
    L v = L (v 0 • Pi.single 0 1+v 1 • Pi.single 1 1+v 2 • Pi.single 2 1) := by rw [← hv]
    _ = _ := by simp; ring

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810,L756):
differentiability of every coordinate evaluation proves differentiability
of the full covector-valued map. -/
theorem covector_differentiable_of_basis {E : Set (Fin 3 → ℝ)}
    {F : (Fin 3 → ℝ) → ((Fin 3 → ℝ) →L[ℝ] ℝ)} {p : Fin 3 → ℝ}
    (h : ∀ i : Fin 3, DifferentiableWithinAt ℝ (fun q => F q (Pi.single i 1)) E p) :
    DifferentiableWithinAt ℝ F E p := by
  have H := (((h 0).smul_const (ContinuousLinearMap.proj (0 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ)).add
    ((h 1).smul_const (ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ))).add
    ((h 2).smul_const (ContinuousLinearMap.proj (2 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ))
  convert H using 1
  funext q
  exact clm_cartesian_decomp (F q)

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810,L756,L807-L823):
the actual metric has zero first differential and a differentiable full
first differential at every centre point. This establishes actual second
differentiability, separately from continuity of the second differential. -/
theorem cartesianMetric_twiceDifferentiable_centre_region {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
    (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hpos : ∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p)
    (hcentre : ∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ φ (t,t) = phiCenterLog c t)
    {t : ℝ} (ht : t ∈ Ico uIn 0) (X Y : Fin 3 → ℝ) :
    let D := regionK (c^2) K uIn
    HasFDerivWithinAt (𝕜 := ℝ) (fun p => cartesianMetric Ω r p X Y) 0
        (cartesianDomain D) ![t,0,0] ∧
      DifferentiableWithinAt ℝ
        (fderivWithin ℝ (fun p => cartesianMetric Ω r p X Y) (cartesianDomain D))
        (cartesianDomain D) ![t,0,0] := by
  refine ⟨cartesianMetric_first_zero hΛ hc hc1 hK huIn hcut hs hpos hcentre ht X Y,?_⟩
  apply covector_differentiable_of_basis
  intro l
  exact (cartesianMetric_second_region hΛ hc hc1 hK huIn hcut hs hpos hcentre ht X Y l).differentiableWithinAt

end CriticalCollapse.Riasm275.MetricBridge

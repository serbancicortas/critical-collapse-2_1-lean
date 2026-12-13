module

public import CriticalCollapse.Proofs.Riasm275.MetricRadialTensorLimits
public import CriticalCollapse.Proofs.Riasm275.MetricRadiusRemainder

@[expose] public section
namespace CriticalCollapse.Riasm275.MetricBridge
open Set Filter Topology Ri211 Riabc272

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810; RI-GAPS-A
L135-L136): the cubic radius residual and its first two actual source
derivative tensors have the joint divided limits needed for Cartesian
second derivatives. All three limits follow from source regularity and jets. -/
theorem radiusResidual_divided_norm_limits_region {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
    (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hcentre : ∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ φ (t,t) = phiCenterLog c t)
    {t : ℝ} (ht : t ∈ Ico uIn 0) :
    let D := regionK (c^2) K uIn
    let F := fun q => r q-(radialCoordinate q+(-Λ/3)*radialCoordinate q^3)
    let L := 𝓝[{q : ℝ × ℝ | q ∈ D ∧ q.1 < q.2}] (t,t)
    Tendsto (fun q => ‖F q‖/radialCoordinate q^3) L (𝓝 0) ∧
      Tendsto (fun q => ‖fderivWithin ℝ F D q‖/radialCoordinate q^2) L (𝓝 0) ∧
      Tendsto (fun q => ‖fderivWithin ℝ (fderivWithin ℝ F D) D q‖/radialCoordinate q) L (𝓝 0) := by
  let D := regionK (c^2) K uIn
  let F := fun q => r q-(radialCoordinate q+(-Λ/3)*radialCoordinate q^3)
  have hP1 := riaBc_threshold_p1 hΛ hc hc1 hK huIn hcut
  have hp : (t,t) ∈ D := riaSg_diagonal_mem (sq_nonneg c) hK huIn hP1 ht
  have hm : ContDiff ℝ 3 (fun q => radialCoordinate q+(-Λ/3)*radialCoordinate q^3) := by
    unfold radialCoordinate; fun_prop
  have hF : ContDiffOn ℝ 3 F D := hs.2.2.2.1.sub hm.contDiffOn
  have hjets (s : ℝ) (hsd : (s,s) ∈ D) :
      F (s,s) = 0 ∧ fderivWithin ℝ F D (s,s) = 0 ∧
        fderivWithin ℝ (fderivWithin ℝ F D) D (s,s) = 0 ∧
        fderivWithin ℝ (fderivWithin ℝ (fderivWithin ℝ F D) D) D (s,s) = 0 :=
    radius_residual_jets_region hΛ hc hc1 hK huIn hcut hs hcentre
      (show s ∈ Ico uIn 0 from ⟨hsd.1,hsd.2.1⟩)
  have hproj := fun q (hq : q ∈ D) => centreProjection_mem_region (sq_nonneg c) hK hq
  have hconv : Convex ℝ D := convex_region (sq_nonneg c) hK.le
  have hz : ∀ q ∈ D, F (centreProjection q) = 0 :=
    fun q hq => (hjets ((q.1+q.2)/2) (hproj q hq)).1
  have h1 : ∀ q ∈ D, fderivWithin ℝ F D (centreProjection q) = 0 :=
    fun q hq => (hjets ((q.1+q.2)/2) (hproj q hq)).2.1
  have h2 : ∀ q ∈ D, fderivWithin ℝ (fderivWithin ℝ F D) D (centreProjection q) = 0 :=
    fun q hq => (hjets ((q.1+q.2)/2) (hproj q hq)).2.2.1
  have h3 : fderivWithin ℝ (fderivWithin ℝ (fderivWithin ℝ F D) D) D (t,t) = 0 :=
    (hjets t hp).2.2.2
  exact radial_cubic_tensor_limits hs.2.1 hconv hF hproj hz h1 h2 hp h3

end CriticalCollapse.Riasm275.MetricBridge

module

public import CriticalCollapse.Proofs.Riasm275.MetricRadialUniform

@[expose] public section
namespace CriticalCollapse.Riasm275.MetricBridge
open Set Filter Topology

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810; RI-GAPS-A
L135-L136): a cubic radial residual has simultaneous joint limits for
its value and first two source derivative tensors. -/
theorem radial_cubic_tensor_limits {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {t : ℝ}
    (hD : UniqueDiffOn ℝ D) (hconv : Convex ℝ D) (hf : ContDiffOn ℝ 3 f D)
    (hproj : ∀ q ∈ D, centreProjection q ∈ D)
    (hz : ∀ q ∈ D, f (centreProjection q) = 0)
    (h1 : ∀ q ∈ D, fderivWithin ℝ f D (centreProjection q) = 0)
    (h2 : ∀ q ∈ D, fderivWithin ℝ (fderivWithin ℝ f D) D (centreProjection q) = 0)
    (hp : (t,t) ∈ D)
    (h3 : fderivWithin ℝ (fderivWithin ℝ (fderivWithin ℝ f D) D) D (t,t) = 0) :
    let L := 𝓝[{q : ℝ × ℝ | q ∈ D ∧ q.1 < q.2}] (t,t)
    Tendsto (fun q => ‖f q‖/radialCoordinate q^3) L (𝓝 0) ∧
      Tendsto (fun q => ‖fderivWithin ℝ f D q‖/radialCoordinate q^2) L (𝓝 0) ∧
      Tendsto (fun q => ‖fderivWithin ℝ (fderivWithin ℝ f D) D q‖/radialCoordinate q) L (𝓝 0) := by
  have hdf := hf.fderivWithin hD (m := 2) (by norm_num)
  have hddf := hdf.fderivWithin hD (m := 1) (by norm_num)
  refine ⟨radial_norm_third_tendsto_zero hD hconv hf hproj hz h1 h2 hp h3,?_,?_⟩
  · exact radial_norm_second_tendsto_zero (V := (ℝ × ℝ) →L[ℝ] ℝ)
      (f := fderivWithin ℝ f D) hD hconv hdf hproj h1 h2 hp h3
  · exact radial_norm_tendsto_zero (V := (ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ))
      (f := fderivWithin ℝ (fderivWithin ℝ f D) D) hD hconv hddf hproj h2 hp h3

end CriticalCollapse.Riasm275.MetricBridge

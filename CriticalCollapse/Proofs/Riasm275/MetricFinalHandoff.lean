module

public import CriticalCollapse.Proofs.Riasm275.Regularity
public import CriticalCollapse.Proofs.Riasm275.MetricC2Curvature

@[expose] public section
namespace CriticalCollapse.Riasm275.MetricBridge
open Set Ri211 Riabc272

/-- RIA-SG, metric-curvature bridge (arXiv v1 L.137,
L751-L769,L807-L823; RI-GAPS-A L323-L334): the actual source metric is
C² in its full regular chart; its scalar computed from actual metric
derivatives equals the traced Einstein expression throughout the source
domain and is represented by actual nondegenerate connection charts. -/
theorem riaSg_metric_curvature_bridge {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
    (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hpos : ∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p)
    (hcentre : ∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ φ (t,t) = phiCenterLog c t) :
    let D := regionK (c^2) K uIn
    (∀ X Y : Fin 3 → ℝ, ContDiffOn ℝ 2 (fun p => cartesianMetric Ω r p X Y) (cartesianDomain D)) ∧
    EqOn (spacetimeScalarCurvature D Ω r) (doubleNullScalarCurvature Λ D Ω φ) D ∧
    EqOn (spacetimeScalarCurvature D Ω r)
      (fun q => if q.1 = q.2 then cartesianLeviCivitaScalar D Ω r ![q.1,0,0]
        else scalarCurvature D Ω r q) D ∧
    ContinuousOn (cartesianLeviCivitaScalar D Ω r) (cartesianDomain D) := by
  exact ⟨fun X Y => cartesianMetric_contDiff_two_region hΛ hc hc1 hK huIn hcut hs hpos hcentre X Y,
    spacetimeScalar_eq_region hΛ hc hc1 hK huIn hcut hs hpos hcentre,
    spacetimeScalar_eq_connection_charts_region hΛ hc hc1 hK huIn hcut hs hpos hcentre,
    cartesianLeviCivitaScalar_continuousOn_region hΛ hc hc1 hK huIn hcut hs hpos hcentre⟩

end CriticalCollapse.Riasm275.MetricBridge

/-! Regular geometry and scalar curvature. RIA-SM is
the whole-radius smoothness theorem. RIA-SG states S1-S3 directly
for spacetimeScalarCurvature, which contains only actual metric and
connection derivatives. The companion bridge proves full Cartesian C²
regularity and actual curvature continuity from the same source binders.
There are no remaining off-axis second-jet or extra regularity premises. -/
namespace CriticalCollapse.Riasm275.RegularGeometry
open Set Filter Topology Ri211 Riabc272
export CriticalCollapse.Riasm275 (riaSm)
export MetricBridge (riaSg_metric_curvature_bridge
  cartesianSecondJet_tendsto_off_region cartesianSecondJet_continuousOn_region
  cartesianMatrix_contDiff_two_region cartesianMetric_contDiff_two_region
  cartesianChristoffel_contDiff_one_region cartesianLeviCivitaScalar_continuousOn_region
  cartesianScalarCurvature_continuousOn_region
  spacetimeScalar_eq_region spacetimeScalar_eq_connection_charts_region
  cartesianSecondJet_region cartesianLeviCivitaScalar_centre_region)

/-- RIA-SG (RI-GAPS-A L323-L334), S1-S3 in source order for
the actual metric scalar curvature. The proof uses the C² metric-curvature bridge
under the original source hypotheses. -/
theorem riaSg {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
    (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hpos : ∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p)
    (hcentre : ∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ φ (t,t) = phiCenterLog c t) :
    (∀ t ∈ Ico uIn 0, φ (t,t) = -c*Real.log (-t)) ∧
    (0 < c → Tendsto (fun t => φ (t,t)) (𝓝[<] (0 : ℝ)) atTop) ∧
    (c < 0 → Tendsto (fun t => φ (t,t)) (𝓝[<] (0 : ℝ)) atBot) ∧
    Tendsto (fun t => |φ (t,t)|) (𝓝[<] (0 : ℝ)) atTop ∧
    (∀ S : Set (ℝ × ℝ), regionK (c^2) K uIn ⊆ S → (0,0) ∈ S →
      ¬ ∃ F : ℝ × ℝ → ℝ, ContinuousOn F S ∧ EqOn F φ (regionK (c^2) K uIn)) ∧
    ContinuousOn (MetricBridge.spacetimeScalarCurvature (regionK (c^2) K uIn) Ω r)
      (regionK (c^2) K uIn) ∧
    (∀ t ∈ Ico uIn 0,
      MetricBridge.spacetimeScalarCurvature (regionK (c^2) K uIn) Ω r (t,t) = 6*Λ-c^2/t^2) ∧
    Tendsto (fun t => MetricBridge.spacetimeScalarCurvature (regionK (c^2) K uIn) Ω r (t,t))
      (𝓝[<] (0 : ℝ)) atBot := by
  obtain ⟨htrace,hposlim,hneglim,habslim,hno,hcont,hvalue,hlim⟩ :=
    CriticalCollapse.Riasm275.riaSg hΛ hc hc1 hK huIn hcut hs hpos hcentre
  have he := (riaSg_metric_curvature_bridge hΛ hc hc1 hK huIn hcut hs hpos hcentre).2.1
  have hP1 := riaBc_threshold_p1 hΛ hc hc1 hK huIn hcut
  have hdiag (t : ℝ) (ht : t ∈ Ico uIn 0) :=
    riaSg_diagonal_mem (sq_nonneg c) hK huIn hP1 ht
  refine ⟨htrace,hposlim,hneglim,habslim,hno,hcont.congr he,
    fun t ht => (he (hdiag t ht)).trans (hvalue t ht),?_⟩
  apply hlim.congr'
  filter_upwards [Ioo_mem_nhdsLT huIn] with t ht
  exact (he (hdiag t ⟨ht.1.le,ht.2⟩)).symm
end CriticalCollapse.Riasm275.RegularGeometry

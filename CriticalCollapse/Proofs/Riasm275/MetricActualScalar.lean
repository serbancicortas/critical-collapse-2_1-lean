module

public import CriticalCollapse.Proofs.Riasm275.MetricCentreSecondJet
public import CriticalCollapse.Proofs.Riasm275.MetricS3

@[expose] public section
namespace CriticalCollapse.Riasm275.MetricBridge
open Set Filter Topology Ri211 Riabc272

/-- Graph node RIA-SG, metric-curvature bridge (arXiv v1 L.137,L751-L769,
L807-L823): the metric scalar computed from actual polar derivatives off
the centre and actual regular Cartesian metric jets at the centre equals
the Einstein trace expression throughout the source solution domain. -/
theorem spacetimeScalar_eq_region {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
    (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hpos : ∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p)
    (hcentre : ∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ φ (t,t) = phiCenterLog c t) :
    let D := regionK (c^2) K uIn
    EqOn (spacetimeScalarCurvature D Ω r) (doubleNullScalarCurvature Λ D Ω φ) D := by
  dsimp only
  intro q hq
  by_cases he : q.1 = q.2
  · have hqeq : q = (q.1,q.1) := Prod.ext rfl he.symm
    have ht : q.1 ∈ Ico uIn 0 := ⟨hq.1,hq.2.1⟩
    have hp : (q.1,q.1) ∈ regionK (c^2) K uIn := by simpa only [← hqeq] using hq
    have hΩ := (hcentre q.1 hp).2.2.1
    have H := cartesianScalar_of_secondJet hΩ
      (cartesianFirstJet_centre hΛ hc hc1 hK huIn hcut hs hpos hcentre ht)
      (cartesianSecondJet_region hΛ hc hc1 hK huIn hcut hs hpos hcentre ht)
    rw [hqeq]
    simp only [spacetimeScalarCurvature,↓reduceIte,H,doubleNullScalarCurvature,hΩ,inv_one]
    ring
  · exact spacetimeScalar_eq_offCentre hΛ hc hc1 hK huIn hcut hs hpos hq
      (lt_of_le_of_ne hq.2.2.1 he)

/-- Graph node RIA-SG (RI-GAPS-A L323-L334), S1-S3 for the actual metric
scalar: signed and absolute centre-trace divergence, nonextension,
continuity of the metric scalar, its exact centre value, and divergence
to minus infinity. The metric-curvature identity is consumed explicitly. -/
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
    ContinuousOn (spacetimeScalarCurvature (regionK (c^2) K uIn) Ω r)
      (regionK (c^2) K uIn) ∧
    (∀ t ∈ Ico uIn 0,
      spacetimeScalarCurvature (regionK (c^2) K uIn) Ω r (t,t) = 6*Λ-c^2/t^2) ∧
    Tendsto (fun t => spacetimeScalarCurvature (regionK (c^2) K uIn) Ω r (t,t))
      (𝓝[<] (0 : ℝ)) atBot := by
  obtain ⟨htrace,hposlim,hneglim,habslim,hno,hcont,hvalue,hlim⟩ :=
    Riasm275.riaSg hΛ hc hc1 hK huIn hcut hs hpos hcentre
  have he := spacetimeScalar_eq_region hΛ hc hc1 hK huIn hcut hs hpos hcentre
  have hP1 := riaBc_threshold_p1 hΛ hc hc1 hK huIn hcut
  have hdiag (t : ℝ) (ht : t ∈ Ico uIn 0) :=
    riaSg_diagonal_mem (sq_nonneg c) hK huIn hP1 ht
  refine ⟨htrace,hposlim,hneglim,habslim,hno,hcont.congr he,
    fun t ht => (he (hdiag t ht)).trans (hvalue t ht),?_⟩
  apply hlim.congr'
  filter_upwards [Ioo_mem_nhdsLT huIn] with t ht
  exact (he (hdiag t ⟨ht.1.le,ht.2⟩)).symm

end CriticalCollapse.Riasm275.MetricBridge

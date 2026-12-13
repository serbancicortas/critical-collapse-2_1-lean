module

public import CriticalCollapse.Proofs.Riasm275.MetricRegion
public import CriticalCollapse.Proofs.Riasm275.Root

@[expose] public section
namespace CriticalCollapse.Riasm275.MetricBridge
open Set Filter Topology Riabc272 Ri211

/-- Graph node RIA-SG, intermediate S1-S3 (RI-GAPS-A L325-L334): the
metric-only continuous polar curvature completion has the source continuity,
centre value and divergence. This export does not identify that completion
with a curvature computed in a regular Cartesian chart at the centre. -/
theorem riaSg_polarScalarLimit {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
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
    ContinuousOn (polarScalarLimit (regionK (c^2) K uIn) Ω r)
      (regionK (c^2) K uIn) ∧
    (∀ t ∈ Ico uIn 0,
      polarScalarLimit (regionK (c^2) K uIn) Ω r (t,t) = 6*Λ-c^2/t^2) ∧
    Tendsto (fun t => polarScalarLimit (regionK (c^2) K uIn) Ω r (t,t))
      (𝓝[<] (0 : ℝ)) atBot := by
  obtain ⟨htrace,hposlim,hneglim,habslim,hno,hcont,hvalue,hlim⟩ :=
    Riasm275.riaSg hΛ hc hc1 hK huIn hcut hs hpos hcentre
  have he : EqOn (polarScalarLimit (regionK (c^2) K uIn) Ω r)
      (doubleNullScalarCurvature Λ (regionK (c^2) K uIn) Ω φ)
      (regionK (c^2) K uIn) :=
    fun p hp => polarScalarLimit_eq hΛ hc hc1 hK huIn hcut hs hpos hp
  have hP1 := riaBc_threshold_p1 hΛ hc hc1 hK huIn hcut
  have hdiag (t : ℝ) (ht : t ∈ Ico uIn 0) :=
    riaSg_diagonal_mem (sq_nonneg c) hK huIn hP1 ht
  refine ⟨htrace,hposlim,hneglim,habslim,hno,hcont.congr he,
    fun t ht => (he (hdiag t ht)).trans (hvalue t ht),?_⟩
  apply hlim.congr'
  filter_upwards [Ioo_mem_nhdsLT huIn] with t ht
  exact (he (hdiag t ⟨ht.1.le,ht.2⟩)).symm

/-- Graph node RIA-SG, geometric handoff (RI-GAPS-A L329): once a regular
chart scalar has the two defining geometric properties (continuity and
agreement with metric Ricci off the centre), all S3 clauses follow. This is a
helper about an arbitrary scalar, not an unconditional node export. -/
theorem scalar_S3_of_continuous_extension {Λ c K uIn : ℝ} (hΛ : Λ < 0)
    (hc : 3/4 ≤ c^2) (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ R : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hpos : ∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p)
    (hcentre : ∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ φ (t,t) = phiCenterLog c t)
    (hR : ContinuousOn R (regionK (c^2) K uIn))
    (hagree : ∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 →
      R p = scalarCurvature (regionK (c^2) K uIn) Ω r p) :
    EqOn R (doubleNullScalarCurvature Λ (regionK (c^2) K uIn) Ω φ)
      (regionK (c^2) K uIn) ∧
    ContinuousOn R (regionK (c^2) K uIn) ∧
    (∀ t ∈ Ico uIn 0, R (t,t) = 6*Λ-c^2/t^2) ∧
    Tendsto (fun t => R (t,t)) (𝓝[<] (0 : ℝ)) atBot := by
  have he := continuous_scalar_unique hΛ hc hc1 hK huIn hcut hs hpos hR hagree
  obtain ⟨_,_,_,_,_,_,hvalue,hlim⟩ :=
    Riasm275.riaSg hΛ hc hc1 hK huIn hcut hs hpos hcentre
  have hP1 := riaBc_threshold_p1 hΛ hc hc1 hK huIn hcut
  have hdiag (t : ℝ) (ht : t ∈ Ico uIn 0) :=
    riaSg_diagonal_mem (sq_nonneg c) hK huIn hP1 ht
  refine ⟨he,hR,fun t ht => (he (hdiag t ht)).trans (hvalue t ht),?_⟩
  apply hlim.congr'
  filter_upwards [Ioo_mem_nhdsLT huIn] with t ht
  exact (he (hdiag t ⟨ht.1.le,ht.2⟩)).symm

end CriticalCollapse.Riasm275.MetricBridge

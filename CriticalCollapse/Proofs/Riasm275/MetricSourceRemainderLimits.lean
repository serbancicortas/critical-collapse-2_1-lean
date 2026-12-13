module

public import CriticalCollapse.Proofs.Riasm275.MetricRadialUniform
public import CriticalCollapse.Proofs.Riasm275.MetricRadiusRemainder
public import CriticalCollapse.Proofs.Riasm275.MetricLapseRemainder

@[expose] public section
namespace CriticalCollapse.Riasm275.MetricBridge
open Set Filter Topology Ri211 Riabc272

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810,L763-L769,
L817-L820): the lapse residual has zero value and first jet on the full
axis, and zero source Hessian at the chosen centre. -/
theorem lapseResidual_jets_region {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
    (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hpos : ∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p)
    (hcentre : ∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ φ (t,t) = phiCenterLog c t)
    {t : ℝ} (ht : t ∈ Ico uIn 0) :
    let D := regionK (c^2) K uIn
    let a := 2*partialU D φ (t,t)*partialV D φ (t,t)-Λ
    let F := fun q => Ω q-(1+a*radialCoordinate q^2)
    (∀ s, (s,s) ∈ D → F (s,s) = 0 ∧ fderivWithin ℝ F D (s,s) = 0) ∧
      fderivWithin ℝ (fderivWithin ℝ F D) D (t,t) = 0 := by
  let D := regionK (c^2) K uIn
  let a := 2*partialU D φ (t,t)*partialV D φ (t,t)-Λ
  have hP1 := riaBc_threshold_p1 hΛ hc hc1 hK huIn hcut
  have hp : (t,t) ∈ D := riaSg_diagonal_mem (sq_nonneg c) hK huIn hP1 ht
  obtain ⟨hU,hV⟩ := lapse_residual_partials hs.2.1 hs.2.2.1 a
  have hdata := riaBc_global_centerData hΛ hc hc1 hK huIn hcut hs hpos hcentre
  refine ⟨?_,?_⟩
  · intro s hsd
    obtain ⟨_,_,_,_,hΩ,hu,hv⟩ := hdata.2 (s,s) hsd rfl
    refine ⟨by simp [radialCoordinate,hΩ],?_⟩
    rw [Calc.fderivWithin_eq_partials,hU hsd,hV hsd]
    simp [hu,hv,radialCoordinate]
  · obtain ⟨h11,h12,h22⟩ := lapse_second_region hΛ hc hc1 hK huIn hcut hs hpos hcentre ht
    have h21 := Calc.partialV_partialU_comm hs.2.1
      (region_subset_closure_interior (sq_nonneg c) hK huIn hP1) hs.2.2.1 hp
    apply lapse_residual_second_zero hs.2.1 hs.2.2.1 hp
    · linarith
    · linarith
    · rw [h21]; linarith
    · linarith

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810,L763-L769,
L817-L820): the joint divided lapse residual and divided first source
differential norms tend to zero, under the original source hypotheses. -/
theorem lapseResidual_divided_norm_limits_region {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
    (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hpos : ∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p)
    (hcentre : ∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ φ (t,t) = phiCenterLog c t)
    {t : ℝ} (ht : t ∈ Ico uIn 0) :
    let D := regionK (c^2) K uIn
    let a := 2*partialU D φ (t,t)*partialV D φ (t,t)-Λ
    let F := fun q => Ω q-(1+a*radialCoordinate q^2)
    let L := 𝓝[{q : ℝ × ℝ | q ∈ D ∧ q.1 < q.2}] (t,t)
    Tendsto (fun q => ‖F q‖/radialCoordinate q^2) L (𝓝 0) ∧
      Tendsto (fun q => ‖fderivWithin ℝ F D q‖/radialCoordinate q) L (𝓝 0) := by
  let D := regionK (c^2) K uIn
  let a := 2*partialU D φ (t,t)*partialV D φ (t,t)-Λ
  let F := fun q => Ω q-(1+a*radialCoordinate q^2)
  have hP1 := riaBc_threshold_p1 hΛ hc hc1 hK huIn hcut
  have hp : (t,t) ∈ D := riaSg_diagonal_mem (sq_nonneg c) hK huIn hP1 ht
  have hm : ContDiff ℝ 2 (fun q => 1+a*radialCoordinate q^2) := by
    unfold radialCoordinate; fun_prop
  have hF : ContDiffOn ℝ 2 F D := hs.2.2.1.sub hm.contDiffOn
  obtain ⟨haxis,hsecond⟩ := lapseResidual_jets_region hΛ hc hc1 hK huIn hcut hs hpos hcentre ht
  have hproj := fun q (hq : q ∈ D) => centreProjection_mem_region (sq_nonneg c) hK hq
  have hconv : Convex ℝ D := convex_region (sq_nonneg c) hK.le
  exact ⟨radial_norm_second_tendsto_zero hs.2.1 hconv hF hproj
      (fun q hq => (haxis ((q.1+q.2)/2) (hproj q hq)).1)
      (fun q hq => (haxis ((q.1+q.2)/2) (hproj q hq)).2) hp hsecond,
    radial_norm_tendsto_zero hs.2.1 hconv (hF.fderivWithin hs.2.1 (m := 1) (by norm_num)) hproj
      (fun q hq => (haxis ((q.1+q.2)/2) (hproj q hq)).2) hp hsecond⟩

end CriticalCollapse.Riasm275.MetricBridge

module

public import CriticalCollapse.Proofs.Riasm275.MetricLapseOffLimit
public import CriticalCollapse.Proofs.Riasm275.MetricQuotientFirstLimit

@[expose] public section
namespace CriticalCollapse.Riasm275.MetricBridge
open Set Filter Topology Ri211 Riabc272

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810): the
divided source first-differential norm bounds each first lifted partial
with the same radial power. -/
theorem orbitLift_first_divided_power_tendsto {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {t : ℝ} {n : ℕ}
    (hE : UniqueDiffOn ℝ (cartesianDomain D)) (hf : DifferentiableOn ℝ f D)
    (h1 : Tendsto (fun q => ‖fderivWithin ℝ f D q‖/radialCoordinate q^n)
      (𝓝[{q : ℝ × ℝ | q ∈ D ∧ q.1 < q.2}] (t,t)) (𝓝 0)) (l : Fin 3) :
    Tendsto (fun p => fderivWithin ℝ (fun q => f (cartesianOrbitPoint q))
      (cartesianDomain D) p (Pi.single l 1)/cartesianRadius p^n)
      (𝓝[{p | p ∈ cartesianDomain D ∧ cartesianRadius p ≠ 0}] ![t,0,0]) (𝓝 0) := by
  have H := h1.comp (cartesianOrbitPoint_tendsto_off D t)
  simp only [Function.comp_def,radialCoordinate_cartesianOrbitPoint] at H
  apply squeeze_zero_norm' (a := fun p => 2*(‖fderivWithin ℝ f D (cartesianOrbitPoint p)‖/cartesianRadius p^n))
  · filter_upwards [self_mem_nhdsWithin] with p hp
    simp only [norm_div,Real.norm_eq_abs,abs_pow,
      abs_of_nonneg (show 0 ≤ cartesianRadius p from Real.sqrt_nonneg _)]
    calc
      _ ≤ (2*‖fderivWithin ℝ f D (cartesianOrbitPoint p)‖)/cartesianRadius p^n :=
        div_le_div_of_nonneg_right (orbitLift_first_bound (hE _ hp.1) (hf _ hp.1) hp.2 l)
          (pow_nonneg (Real.sqrt_nonneg _) n)
      _ = _ := by ring
  · simpa using H.const_mul 2

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810,L763-L769,
L817-L820): the actual lifted lapse remainder has zero divided value,
zero divided first jet and zero limiting second jet jointly off the axis. -/
theorem lapseLift_remainder_limits_region {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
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
    let E := cartesianDomain D
    let a := 2*partialU D φ (t,t)*partialV D φ (t,t)-Λ
    let F := fun q => Ω q-(1+a*radialCoordinate q^2)
    let Q := fun p => F (cartesianOrbitPoint p)
    let L := 𝓝[{p | p ∈ E ∧ cartesianRadius p ≠ 0}] ![t,0,0]
    Tendsto (fun p => Q p/cartesianRadius p^2) L (𝓝 0) ∧
      (∀ l : Fin 3, Tendsto (fun p => fderivWithin ℝ Q E p (Pi.single l 1)/cartesianRadius p) L (𝓝 0)) ∧
      (∀ k l : Fin 3, Tendsto (fun p => fderivWithin ℝ
        (fun q => fderivWithin ℝ Q E q (Pi.single l 1)) E p (Pi.single k 1)) L (𝓝 0)) := by
  let D := regionK (c^2) K uIn
  let a := 2*partialU D φ (t,t)*partialV D φ (t,t)-Λ
  let F := fun q => Ω q-(1+a*radialCoordinate q^2)
  have hP1 := riaBc_threshold_p1 hΛ hc hc1 hK huIn hcut
  have hp : (t,t) ∈ D := riaSg_diagonal_mem (sq_nonneg c) hK huIn hP1 ht
  have hE := cartesianDomain_region_uniqueDiff (sq_nonneg c) hK huIn hP1
  have hm : ContDiff ℝ 2 (fun q => 1+a*radialCoordinate q^2) := by
    unfold radialCoordinate; fun_prop
  have hF : ContDiffOn ℝ 2 F D := hs.2.2.1.sub hm.contDiffOn
  obtain ⟨haxis,hsecond⟩ := lapseResidual_jets_region hΛ hc hc1 hK huIn hcut hs hpos hcentre ht
  obtain ⟨h0,h1⟩ := lapseResidual_divided_norm_limits_region hΛ hc hc1 hK huIn hcut hs hpos hcentre ht
  refine ⟨orbitLift_divided_value_tendsto h0,?_,?_⟩
  · intro l
    simpa only [pow_one] using orbitLift_first_divided_power_tendsto (n := 1) hE
      (hF.differentiableOn (by norm_num)) (by simpa only [pow_one] using h1) l
  · intro k l
    exact orbitLift_second_tendsto_zero hs.2.1 hE (convex_region (sq_nonneg c) hK.le) hF
      (fun q hq => centreProjection_mem_region (sq_nonneg c) hK hq)
      (fun s hsd => (haxis s hsd).2) hp hsecond k l

end CriticalCollapse.Riasm275.MetricBridge

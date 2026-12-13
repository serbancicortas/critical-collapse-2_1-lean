module

public import CriticalCollapse.Proofs.Riasm275.MetricCartesianJetAssembly
public import CriticalCollapse.Proofs.Riasm275.MetricSquareRemainder
public import CriticalCollapse.Proofs.Riasm275.MetricLapseRemainder

@[expose] public section
namespace CriticalCollapse.Riasm275.MetricBridge
open Set Filter Topology Ri211 Riabc272

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810,L763-L769,
L807-L823; RI-GAPS-A L135-L136): the full actual Cartesian metric second
jet is the regular quadratic jet dictated by the source Einstein equations.
No Cartesian jet or extra regularity premise is added to the node contract. -/
theorem cartesianMetric_second_region {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
    (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hpos : ∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p)
    (hcentre : ∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ φ (t,t) = phiCenterLog c t)
    {t : ℝ} (ht : t ∈ Ico uIn 0) (X Y : Fin 3 → ℝ) (l : Fin 3) :
    let D := regionK (c^2) K uIn
    let a := 2*partialU D φ (t,t)*partialV D φ (t,t)-Λ
    let b := -Λ/3
    HasFDerivWithinAt (𝕜 := ℝ)
      (fun p => fderivWithin ℝ (fun q => cartesianMetric Ω r q X Y) (cartesianDomain D) p (Pi.single l 1))
      (Y 0 • X 0 • -((2*a) • spatialCovector (Pi.single l 1))+
        (X 1*Y 1+X 2*Y 2) • ((4*b) • spatialCovector (Pi.single l 1))+
        (a-2*b) • (spatialCovector Y (Pi.single l 1) • spatialCovector X+
          spatialCovector X (Pi.single l 1) • spatialCovector Y))
      (cartesianDomain D) ![t,0,0] := by
  let D := regionK (c^2) K uIn
  let a := 2*partialU D φ (t,t)*partialV D φ (t,t)-Λ
  let b := -Λ/3
  have hP1 := riaBc_threshold_p1 hΛ hc hc1 hK huIn hcut
  have hE := cartesianDomain_region_uniqueDiff (sq_nonneg c) hK huIn hP1
  have hp : (t,t) ∈ D := riaSg_diagonal_mem (sq_nonneg c) hK huIn hP1 ht
  have hpE : ![t,0,0] ∈ cartesianDomain D := by
    simpa [cartesianDomain,cartesianOrbitPoint,cartesianRadius] using hp
  have hdata := riaBc_global_centerData hΛ hc hc1 hK huIn hcut hs hpos hcentre
  have hΩfd (s : ℝ) (hsd : (s,s) ∈ D) : fderivWithin ℝ Ω D (s,s) = 0 := by
    obtain ⟨_,_,_,_,_,hu,hv⟩ := hdata.2 (s,s) hsd rfl
    rw [Calc.fderivWithin_eq_partials,hu,hv]
    simp
  have hA := orbitLift_differentiable (hs.2.2.1.differentiableOn (by norm_num)) hΩfd
  obtain ⟨hN,hNj⟩ := radiusRatio_differentials_region hΛ hc hc1 hK huIn hcut hs hcentre
  have hB : DifferentiableOn ℝ (fun p => cartesianRadiusRatio r p^2) (cartesianDomain D) := hN.fun_pow 2
  have haxis (s : ℝ) (hsE : ![s,0,0] ∈ cartesianDomain D) : Ω (s,s) = 1 ∧
      HasFDerivWithinAt (𝕜 := ℝ) (fun p => Ω (cartesianOrbitPoint p)) 0
        (cartesianDomain D) ![s,0,0] ∧
      HasFDerivWithinAt (𝕜 := ℝ) (fun p => cartesianRadiusRatio r p^2) 0
        (cartesianDomain D) ![s,0,0] := by
    have hsd : (s,s) ∈ D := by
      simpa [cartesianDomain,cartesianOrbitPoint,cartesianRadius] using hsE
    have hsI : s ∈ Ico uIn 0 := ⟨hsd.1,hsd.2.1⟩
    have hΩsource : HasFDerivWithinAt (𝕜 := ℝ) Ω 0 D (s,s) := by
      have H := (hs.2.2.1.differentiableOn (by norm_num) _ hsd).hasFDerivWithinAt
      change HasFDerivWithinAt (𝕜 := ℝ) Ω (fderivWithin ℝ Ω D (s,s)) D (s,s) at H
      rwa [hΩfd s hsd] at H
    refine ⟨(hcentre s hsd).2.2.1,compose_orbit_zero hΩsource,?_⟩
    simpa using (hNj s hsI).1.pow 2
  have hAl (l : Fin 3) : HasFDerivWithinAt (𝕜 := ℝ)
      (fun p => fderivWithin ℝ (fun q => Ω (cartesianOrbitPoint q))
        (cartesianDomain D) p (Pi.single l 1)) ((2*a) • spatialCovector (Pi.single l 1))
      (cartesianDomain D) ![t,0,0] := by
    simpa only [spatialCovector] using
      lapseLift_second_region hΛ hc hc1 hK huIn hcut hs hpos hcentre ht l
  have hBl (l : Fin 3) : HasFDerivWithinAt (𝕜 := ℝ)
      (fun p => fderivWithin ℝ (fun q => cartesianRadiusRatio r q^2)
        (cartesianDomain D) p (Pi.single l 1)) ((4*b) • spatialCovector (Pi.single l 1))
      (cartesianDomain D) ![t,0,0] := by
    have H := square_second_partial hE hN hpE
      (show cartesianRadiusRatio r ![t,0,0] = 1 by simp [cartesianRadiusRatio,cartesianRadius])
      (hNj t ht).1 ((hNj t ht).2 l)
    convert H using 1
    apply ContinuousLinearMap.ext
    intro Z
    simp [spatialCovector,b]
    ring
  exact cartesianMetric_second_of_coefficients hE hpE hA hB haxis hAl hBl
    (lapseRemainder_div_first_zero_region hΛ hc hc1 hK huIn hcut hs hpos hcentre ht)
    (radiusSquareRemainder_div_first_zero_region hΛ hc hc1 hK huIn hcut hs hcentre ht) X Y l

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810,L763-L769,
L807-L823): the full actual Cartesian metric second jet is the regular
quadratic jet derived from the original source hypotheses. -/
theorem cartesianSecondJet_region {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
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
    cartesianSecondJet D Ω r ![t,0,0] =
      centreQuadraticJet (2*partialU D φ (t,t)*partialV D φ (t,t)-Λ) (-Λ/3) := by
  have hP1 := riaBc_threshold_p1 hΛ hc hc1 hK huIn hcut
  have hE := cartesianDomain_region_uniqueDiff (sq_nonneg c) hK huIn hP1
  have hp := riaSg_diagonal_mem (sq_nonneg c) hK huIn hP1 ht
  have hpE : ![t,0,0] ∈ cartesianDomain (regionK (c^2) K uIn) := by
    simpa [cartesianDomain,cartesianOrbitPoint,cartesianRadius] using hp
  funext k l i j
  have H := cartesianMetric_second_region hΛ hc hc1 hK huIn hcut hs hpos hcentre ht
    (Pi.single i 1) (Pi.single j 1) l
  change fderivWithin ℝ
    (fun p => fderivWithin ℝ (fun q => cartesianMetric Ω r q (Pi.single i 1) (Pi.single j 1))
      (cartesianDomain (regionK (c^2) K uIn)) p (Pi.single l 1))
    (cartesianDomain (regionK (c^2) K uIn)) ![t,0,0] (Pi.single k 1) = _
  rw [H.fderivWithin (hE _ hpE)]
  exact quadraticMetric_covector_eval _ _ k l i j

end CriticalCollapse.Riasm275.MetricBridge

module

public import CriticalCollapse.Proofs.Riasm275.MetricQuotientFirstLimit
public import CriticalCollapse.Proofs.Riasm275.MetricRadiusSourceLimits
public import CriticalCollapse.Proofs.Riasm275.MetricRadiusRatioJet
public import CriticalCollapse.Proofs.Riasm275.MetricSecondAlgebra

@[expose] public section
namespace CriticalCollapse.Riasm275.MetricBridge
open Set Filter Topology Ri211 Riabc272

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810; RI-GAPS-A
L135-L136): the divided cubic radius remainder has the three actual
Cartesian limits needed for second derivatives of the spatial metric. -/
theorem radiusRatio_remainder_limits_region {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
    (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hcentre : ∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ φ (t,t) = phiCenterLog c t)
    {t : ℝ} (ht : t ∈ Ico uIn 0) :
    let D := regionK (c^2) K uIn
    let E := cartesianDomain D
    let F := fun q => r q-(radialCoordinate q+(-Λ/3)*radialCoordinate q^3)
    let Q := fun p => F (cartesianOrbitPoint p)/cartesianRadius p
    let L := 𝓝[{p | p ∈ E ∧ cartesianRadius p ≠ 0}] ![t,0,0]
    Tendsto (fun p => Q p/cartesianRadius p^2) L (𝓝 0) ∧
      (∀ l : Fin 3, Tendsto (fun p => fderivWithin ℝ Q E p (Pi.single l 1)/cartesianRadius p) L (𝓝 0)) ∧
      (∀ k l : Fin 3, Tendsto (fun p => fderivWithin ℝ
        (fun q => fderivWithin ℝ Q E q (Pi.single l 1)) E p (Pi.single k 1)) L (𝓝 0)) := by
  let D := regionK (c^2) K uIn
  let F := fun q => r q-(radialCoordinate q+(-Λ/3)*radialCoordinate q^3)
  have hP1 := riaBc_threshold_p1 hΛ hc hc1 hK huIn hcut
  have hE := cartesianDomain_region_uniqueDiff (sq_nonneg c) hK huIn hP1
  have hP : ContDiff ℝ 3 (fun q => radialCoordinate q+(-Λ/3)*radialCoordinate q^3) := by
    unfold radialCoordinate; fun_prop
  have hF : ContDiffOn ℝ 2 F D := (hs.2.2.2.1.sub hP.contDiffOn).of_le (by norm_num)
  have haxis (s : ℝ) (hsd : (s,s) ∈ D) : fderivWithin ℝ F D (s,s) = 0 :=
    (radius_residual_jets_region hΛ hc hc1 hK huIn hcut hs hcentre
      (show s ∈ Ico uIn 0 from ⟨hsd.1,hsd.2.1⟩)).2.1
  obtain ⟨h0,h1,h2⟩ := radiusResidual_divided_norm_limits_region hΛ hc hc1 hK huIn hcut hs hcentre ht
  exact ⟨orbitQuotient_value_divided_tendsto h0,
    fun l => orbitQuotient_first_divided_tendsto hE (hF.differentiableOn (by norm_num)) haxis h0 h1 l,
    fun k l => orbitQuotient_second_tendsto_of_norm_limits hs.2.1 hE hF haxis h0 h1 h2 k l⟩

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810; RI-GAPS-A
L135-L136): every actual second partial of the normalized Cartesian
radius has its radial quadratic off-axis centre limit. -/
theorem radiusRatio_second_tendsto_region {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
    (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hcentre : ∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ φ (t,t) = phiCenterLog c t)
    {t : ℝ} (ht : t ∈ Ico uIn 0) (k l : Fin 3) :
    let D := regionK (c^2) K uIn
    let E := cartesianDomain D
    Tendsto (fun p => fderivWithin ℝ (fun q => fderivWithin ℝ
      (cartesianRadiusRatio r) E q (Pi.single l 1)) E p (Pi.single k 1))
      (𝓝[{p | p ∈ E ∧ cartesianRadius p ≠ 0}] ![t,0,0])
      (𝓝 (2*(-Λ/3)*((Pi.single l 1 : Fin 3 → ℝ) 1*(Pi.single k 1 : Fin 3 → ℝ) 1+
        (Pi.single l 1 : Fin 3 → ℝ) 2*(Pi.single k 1 : Fin 3 → ℝ) 2))) := by
  let D := regionK (c^2) K uIn
  let E := cartesianDomain D
  let b := -Λ/3
  let F := fun q => r q-(radialCoordinate q+b*radialCoordinate q^3)
  let Q := fun p => F (cartesianOrbitPoint p)/cartesianRadius p
  let C := 2*b*((Pi.single l 1 : Fin 3 → ℝ) 1*(Pi.single k 1 : Fin 3 → ℝ) 1+
    (Pi.single l 1 : Fin 3 → ℝ) 2*(Pi.single k 1 : Fin 3 → ℝ) 2)
  have hP1 := riaBc_threshold_p1 hΛ hc hc1 hK huIn hcut
  have hE : UniqueDiffOn ℝ E := cartesianDomain_region_uniqueDiff (sq_nonneg c) hK huIn hP1
  have hN := (radiusRatio_differentials_region hΛ hc hc1 hK huIn hcut hs hcentre).1
  have he : EqOn (cartesianRadiusRatio r) (fun p => Q p+(1+b*(p 1^2+p 2^2))) E := by
    intro p _
    simpa only [Q,F,radialQuotient_eq,radialCoordinate_cartesianOrbitPoint] using
      cartesianRadiusRatio_eq_remainder r b p
  have hP : DifferentiableOn ℝ (fun p : Fin 3 → ℝ => 1+b*(p 1^2+p 2^2)) E := by fun_prop
  have hQ : DifferentiableOn ℝ Q E := (hN.fun_sub hP).congr (by
    intro p hp
    have H := he hp
    linarith)
  have hPsrc : ContDiff ℝ 3 (fun q => radialCoordinate q+b*radialCoordinate q^3) := by
    unfold radialCoordinate; fun_prop
  have hF : ContDiffOn ℝ 2 F D := (hs.2.2.2.1.sub hPsrc.contDiffOn).of_le (by norm_num)
  have hlim := (radiusRatio_remainder_limits_region hΛ hc hc1 hK huIn hcut hs hcentre ht).2.2 k l
  have H := hlim.add_const C
  simp only [zero_add] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with p hp
  have hsq : ContDiffAt ℝ 2 (fun p : Fin 3 → ℝ => p 1^2+p 2^2) p := by fun_prop
  have hρ : ContDiffWithinAt ℝ 2 cartesianRadius E p :=
    (hsq.sqrt (by intro hh; exact hp.2 (by simp [cartesianRadius,hh]))).contDiffWithinAt
  have hC : ContDiffWithinAt ℝ 2 Q E p := (orbitLift_contDiffWithinAt_off hF hp.1 hp.2).div hρ hp.2
  have hpartial : DifferentiableWithinAt ℝ
      (fun q => fderivWithin ℝ Q E q (Pi.single l 1)) E p :=
    (hC.fderivWithin_right_apply (m := 1) contDiffWithinAt_const hE
      (by norm_num) hp.1).differentiableWithinAt one_ne_zero
  exact (quadraticShift_second_eval hE hQ hp.1 he k l hpartial).symm

end CriticalCollapse.Riasm275.MetricBridge

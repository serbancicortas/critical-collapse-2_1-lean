module

public import CriticalCollapse.Proofs.Riasm275.MetricRadiusOffLimit
public import CriticalCollapse.Proofs.Riasm275.MetricSquareOffLimits

@[expose] public section
namespace CriticalCollapse.Riasm275.MetricBridge
open Set Filter Topology Ri211 Riabc272

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810; RI-GAPS-A
L135-L136): the squared normalized radius residual has zero divided
value, zero divided first jet and zero limiting actual second jet, all
jointly off the centre and under exactly the source hypotheses. -/
theorem radiusSquare_remainder_limits_region {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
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
    let R := fun p => cartesianRadiusRatio r p^2-(1+(2*(-Λ/3))*(p 1^2+p 2^2))
    let L := 𝓝[{p | p ∈ E ∧ cartesianRadius p ≠ 0}] ![t,0,0]
    Tendsto (fun p => R p/cartesianRadius p^2) L (𝓝 0) ∧
      (∀ l : Fin 3, Tendsto (fun p => fderivWithin ℝ R E p (Pi.single l 1)/cartesianRadius p) L (𝓝 0)) ∧
      (∀ k l : Fin 3, Tendsto (fun p => fderivWithin ℝ
        (fun q => fderivWithin ℝ R E q (Pi.single l 1)) E p (Pi.single k 1)) L (𝓝 0)) := by
  let D := regionK (c^2) K uIn
  let E := cartesianDomain D
  let b := -Λ/3
  let F := fun q => r q-(radialCoordinate q+b*radialCoordinate q^3)
  let Q := fun p => F (cartesianOrbitPoint p)/cartesianRadius p
  let L := 𝓝[{p | p ∈ E ∧ cartesianRadius p ≠ 0}] ![t,0,0]
  have hP1 := riaBc_threshold_p1 hΛ hc hc1 hK huIn hcut
  have hE : UniqueDiffOn ℝ E := cartesianDomain_region_uniqueDiff (sq_nonneg c) hK huIn hP1
  have hp : ![t,0,0] ∈ E := by
    simpa [E,cartesianDomain,cartesianOrbitPoint,cartesianRadius] using
      riaSg_diagonal_mem (sq_nonneg c) hK huIn hP1 ht
  obtain ⟨hN,hNj⟩ := radiusRatio_differentials_region hΛ hc hc1 hK huIn hcut hs hcentre
  have he : EqOn (cartesianRadiusRatio r) (fun p => Q p+(1+b*(p 1^2+p 2^2))) E := by
    intro p _
    simpa only [Q,F,radialQuotient_eq,radialCoordinate_cartesianOrbitPoint] using
      cartesianRadiusRatio_eq_remainder r b p
  have hP : ContDiff ℝ 2 (fun p : Fin 3 → ℝ => 1+b*(p 1^2+p 2^2)) := by fun_prop
  have hQ : DifferentiableOn ℝ Q E := (hN.fun_sub (hP.differentiable (by norm_num)).differentiableOn).congr (by
    intro p hpd
    have H := he hpd
    linarith)
  have hPsrc : ContDiff ℝ 3 (fun q => radialCoordinate q+b*radialCoordinate q^3) := by
    unfold radialCoordinate; fun_prop
  have hF : ContDiffOn ℝ 2 F D := (hs.2.2.2.1.sub hPsrc.contDiffOn).of_le (by norm_num)
  have hOff (p : Fin 3 → ℝ) (hpd : p ∈ E) (h0 : cartesianRadius p ≠ 0) :
      ContDiffWithinAt ℝ 2 (cartesianRadiusRatio r) E p := by
    have hsq : ContDiffAt ℝ 2 (fun p : Fin 3 → ℝ => p 1^2+p 2^2) p := by fun_prop
    have hρ : ContDiffWithinAt ℝ 2 cartesianRadius E p :=
      (hsq.sqrt (by intro hh; exact h0 (by simp [cartesianRadius,hh]))).contDiffWithinAt
    exact (((orbitLift_contDiffWithinAt_off hF hpd h0).div hρ h0).add hP.contDiffWithinAt).congr he (he hpd)
  have hfilter : L ≤ 𝓝[E] ![t,0,0] := nhdsWithin_mono _ (fun _ h => h.1)
  have hN0 : Tendsto (cartesianRadiusRatio r) L (𝓝 1) := by
    have H := (cartesianRadiusRatio_continuous_centre hΛ hc hc1 hK huIn hcut hs hcentre ht).tendsto.mono_left hfilter
    simpa [cartesianRadiusRatio,cartesianRadius] using H
  have hN1 (l : Fin 3) : Tendsto (fun p => fderivWithin ℝ (cartesianRadiusRatio r) E p (Pi.single l 1)) L (𝓝 0) := by
    have H := ((hNj t ht).2 l).continuousWithinAt.tendsto.mono_left hfilter
    rw [(hNj t ht).1.fderivWithin (hE _ hp)] at H
    simpa only [zero_apply] using H
  obtain ⟨hQ0,hQ1,_⟩ := radiusRatio_remainder_limits_region hΛ hc hc1 hK huIn hcut hs hcentre ht
  exact squareRemainder_limits hE hN hQ he hOff hN0 hN1
    (fun k l => radiusRatio_second_tendsto_region hΛ hc hc1 hK huIn hcut hs hcentre ht k l) hQ0 hQ1

end CriticalCollapse.Riasm275.MetricBridge

module

public import CriticalCollapse.Proofs.Riasm275.MetricRadiusRatioJet

@[expose] public section
namespace CriticalCollapse.Riasm275.MetricBridge
open Set Filter Topology Ri211 Riabc272

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810): the cubic
Cartesian radius has zero first differential on every chart domain. -/
theorem cartesianRadius_cube_first_zero (E : Set (Fin 3 → ℝ)) (t : ℝ) :
    HasFDerivWithinAt (𝕜 := ℝ) (fun p => cartesianRadius p^3) 0 E ![t,0,0] := by
  have H := (quadraticCartesian_hasFDeriv 1 ![t,0,0]).hasFDerivWithinAt (s := E)
  have hsq : HasFDerivWithinAt (𝕜 := ℝ) (fun p => cartesianRadius p^2) 0 E ![t,0,0] := by
    have HH := H.sub_const 1
    convert HH using 1
    · funext p
      rw [cartesianRadius_sq]
      ring
    · simp
  have hc : ContinuousWithinAt cartesianRadius E ![t,0,0] := by
    unfold cartesianRadius
    fun_prop
  have Hmul := zero_derivative_mul_continuous hsq (by simp [cartesianRadius]) hc
  convert Hmul using 1
  funext p
  ring

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810; RI-GAPS-A
L135-L136): division of the squared-radius quadratic remainder is
controlled by the divided cubic source remainder. This is a calculus
helper on the specified Cartesian domain. -/
theorem radiusSquareRemainder_div_zero {D : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ} {b t : ℝ}
    (hN : ContinuousWithinAt (cartesianRadiusRatio r) (cartesianDomain D) ![t,0,0])
    (hF : HasFDerivWithinAt (𝕜 := ℝ)
      (fun p => (r (cartesianOrbitPoint p)-
        (cartesianRadius p+b*cartesianRadius p^3))/cartesianRadius p^2)
      0 (cartesianDomain D) ![t,0,0]) :
    HasFDerivWithinAt (𝕜 := ℝ)
      (fun p => (cartesianRadiusRatio r p^2-(1+(2*b)*(p 1^2+p 2^2)))/cartesianRadius p)
      0 (cartesianDomain D) ![t,0,0] := by
  let F := fun p => (r (cartesianOrbitPoint p)-
    (cartesianRadius p+b*cartesianRadius p^3))/cartesianRadius p^2
  have hc : ContinuousWithinAt
      (fun p => cartesianRadiusRatio r p+(1+b*(p 1^2+p 2^2)))
      (cartesianDomain D) ![t,0,0] := by
    have hpoly : Continuous (fun p : Fin 3 → ℝ => 1+b*(p 1^2+p 2^2)) := by fun_prop
    exact hN.add hpoly.continuousWithinAt
  have hmain := zero_derivative_mul_continuous hF (by simp [cartesianRadius]) hc
  have hrem := (cartesianRadius_cube_first_zero (cartesianDomain D) t).const_mul (b^2)
  have H : HasFDerivWithinAt (𝕜 := ℝ)
      (fun p => F p*(cartesianRadiusRatio r p+(1+b*(p 1^2+p 2^2)))+
        b^2*cartesianRadius p^3) 0 (cartesianDomain D) ![t,0,0] := by
    convert hmain.add hrem using 1; simp
  have he (p : Fin 3 → ℝ) :
      (cartesianRadiusRatio r p^2-(1+(2*b)*(p 1^2+p 2^2)))/cartesianRadius p =
        F p*(cartesianRadiusRatio r p+(1+b*(p 1^2+p 2^2)))+b^2*cartesianRadius p^3 := by
    have hρ : radialCoordinate (cartesianOrbitPoint p) = cartesianRadius p := by
      unfold radialCoordinate cartesianOrbitPoint
      ring
    rw [cartesianRadiusRatio_eq_remainder r b p,radialQuotient_eq,hρ,← cartesianRadius_sq p]
    dsimp [F]
    by_cases h0 : cartesianRadius p = 0
    · simp [h0]
    · field_simp
      ring
  exact H.congr (fun p _ => he p) (he _)

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810; RI-GAPS-A
L135-L136): the squared normalized source radius has a quadratic
remainder whose quotient by rho has zero first Cartesian differential. -/
theorem radiusSquareRemainder_div_first_zero_region {Λ c K uIn : ℝ}
    (hΛ : Λ < 0) (hc : 3/4 ≤ c^2) (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hcentre : ∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ φ (t,t) = phiCenterLog c t)
    {t : ℝ} (ht : t ∈ Ico uIn 0) :
    let D := regionK (c^2) K uIn
    HasFDerivWithinAt (𝕜 := ℝ)
      (fun p => (cartesianRadiusRatio r p^2-(1+(2*(-Λ/3))*(p 1^2+p 2^2)))/cartesianRadius p)
      0 (cartesianDomain D) ![t,0,0] := by
  let D := regionK (c^2) K uIn
  let b := -Λ/3
  let F := fun q => r q-(radialCoordinate q+b*radialCoordinate q^3)
  have hP1 := riaBc_threshold_p1 hΛ hc hc1 hK huIn hcut
  have hp : (t,t) ∈ D := riaSg_diagonal_mem (sq_nonneg c) hK huIn hP1 ht
  have hP : ContDiff ℝ 3 (fun q => radialCoordinate q+b*radialCoordinate q^3) := by
    unfold radialCoordinate
    fun_prop
  have hF : ContDiffOn ℝ 3 F D := hs.2.2.2.1.sub hP.contDiffOn
  have hjets (s : ℝ) (hsd : (s,s) ∈ D) :
      F (s,s) = 0 ∧ fderivWithin ℝ F D (s,s) = 0 ∧
        fderivWithin ℝ (fderivWithin ℝ F D) D (s,s) = 0 ∧
        fderivWithin ℝ (fderivWithin ℝ (fderivWithin ℝ F D) D) D (s,s) = 0 :=
    radius_residual_jets_region hΛ hc hc1 hK huIn hcut hs hcentre ⟨hsd.1,hsd.2.1⟩
  have hproj := fun q (hq : q ∈ D) => centreProjection_mem_region (sq_nonneg c) hK hq
  have Hsrc := radialSquareQuotient_hasFDeriv_zero hs.2.1 (convex_region (sq_nonneg c) hK.le) hF
    (fun q hq => hq.2.2.1) hproj
    (fun q hq => (hjets ((q.1+q.2)/2) (hproj q hq)).1)
    (fun q hq => (hjets ((q.1+q.2)/2) (hproj q hq)).2.1) hp
    (hjets t hp).2.2.1 (hjets t hp).2.2.2
  have HC : HasFDerivWithinAt (𝕜 := ℝ)
      (fun p => (r (cartesianOrbitPoint p)-
        (cartesianRadius p+b*cartesianRadius p^3))/cartesianRadius p^2)
      0 (cartesianDomain D) ![t,0,0] := by
    convert compose_orbit_zero Hsrc using 1
    funext p
    have hρ : radialCoordinate (cartesianOrbitPoint p) = cartesianRadius p := by
      unfold radialCoordinate cartesianOrbitPoint
      ring
    simp only [F,hρ]
  exact radiusSquareRemainder_div_zero
    (cartesianRadiusRatio_continuous_centre hΛ hc hc1 hK huIn hcut hs hcentre ht) HC

end CriticalCollapse.Riasm275.MetricBridge

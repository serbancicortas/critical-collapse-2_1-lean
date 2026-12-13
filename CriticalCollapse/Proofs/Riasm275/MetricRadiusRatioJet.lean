module

public import CriticalCollapse.Proofs.Riasm275.MetricQuotientSource
public import CriticalCollapse.Proofs.Riasm275.MetricRadiusRemainder
public import CriticalCollapse.Proofs.Riasm275.MetricJetCalc
public import CriticalCollapse.Proofs.Riasm275.MetricCartesianFactor

@[expose] public section
namespace CriticalCollapse.Riasm275.MetricBridge
open Set Filter Topology Ri211 Riabc272

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810; RI-GAPS-A
L135-L136): the normalized Cartesian radius equals its quadratic model
plus the divided cubic source remainder, including on the axis. -/
theorem cartesianRadiusRatio_eq_remainder (r : ℝ × ℝ → ℝ) (b : ℝ) (p : Fin 3 → ℝ) :
    cartesianRadiusRatio r p =
      radialQuotient (fun q => r q-(radialCoordinate q+b*radialCoordinate q^3))
        (cartesianOrbitPoint p)+(1+b*(p 1^2+p 2^2)) := by
  have hρ : radialCoordinate (cartesianOrbitPoint p) = cartesianRadius p := by
    unfold radialCoordinate cartesianOrbitPoint
    ring
  rw [radialQuotient_eq,hρ,← cartesianRadius_sq p]
  by_cases h0 : cartesianRadius p = 0
  · simp [cartesianRadiusRatio,h0]
  · simp only [cartesianRadiusRatio,h0,↓reduceIte]
    field_simp
    ring

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810; RI-GAPS-A
L135-L136): the actual normalized Cartesian radius is differentiable
on the full chart, has zero first jet at the centre, and has the radial
quadratic second jet with coefficient -Lambda/3. -/
theorem radiusRatio_differentials_region {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
    (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hcentre : ∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ φ (t,t) = phiCenterLog c t) :
    let D := regionK (c^2) K uIn
    DifferentiableOn ℝ (cartesianRadiusRatio r) (cartesianDomain D) ∧
      ∀ t ∈ Ico uIn 0,
        HasFDerivWithinAt (𝕜 := ℝ) (cartesianRadiusRatio r) 0 (cartesianDomain D) ![t,0,0] ∧
        ∀ l : Fin 3, HasFDerivWithinAt (𝕜 := ℝ)
          (fun p => fderivWithin ℝ (cartesianRadiusRatio r) (cartesianDomain D) p (Pi.single l 1))
          ((2*(-Λ/3)) • ((Pi.single l 1 : Fin 3 → ℝ) 1 •
              (ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ)+
            (Pi.single l 1 : Fin 3 → ℝ) 2 •
              (ContinuousLinearMap.proj (2 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ)))
          (cartesianDomain D) ![t,0,0] := by
  let D := regionK (c^2) K uIn
  let b := -Λ/3
  let F := fun q => r q-(radialCoordinate q+b*radialCoordinate q^3)
  let Q := fun p => radialQuotient F (cartesianOrbitPoint p)
  have hP1 := riaBc_threshold_p1 hΛ hc hc1 hK huIn hcut
  have hE := cartesianDomain_region_uniqueDiff (sq_nonneg c) hK huIn hP1
  have hproj := fun q (hq : q ∈ D) => centreProjection_mem_region (sq_nonneg c) hK hq
  have hconv : Convex ℝ D := convex_region (sq_nonneg c) hK.le
  have hhalf := fun q (hq : q ∈ D) => hq.2.2.1
  have hP : ContDiff ℝ 3 (fun q => radialCoordinate q+b*radialCoordinate q^3) := by
    unfold radialCoordinate
    fun_prop
  have hF : ContDiffOn ℝ 3 F D := hs.2.2.2.1.sub hP.contDiffOn
  have hjets (s : ℝ) (hsd : (s,s) ∈ D) :
      F (s,s) = 0 ∧ fderivWithin ℝ F D (s,s) = 0 ∧
        fderivWithin ℝ (fderivWithin ℝ F D) D (s,s) = 0 ∧
        fderivWithin ℝ (fderivWithin ℝ (fderivWithin ℝ F D) D) D (s,s) = 0 :=
    radius_residual_jets_region hΛ hc hc1 hK huIn hcut hs hcentre ⟨hsd.1,hsd.2.1⟩
  have hz := fun q (hq : q ∈ D) => (hjets ((q.1+q.2)/2) (hproj q hq)).1
  have ha (s : ℝ) (hsd : (s,s) ∈ D) :
      HasFDerivWithinAt (𝕜 := ℝ) (radialQuotient F) 0 D (s,s) :=
    radialQuotient_hasFDeriv_zero hs.2.1 hconv (hF.of_le (by norm_num)) hhalf hproj hz hsd
      (hjets s hsd).2.1 (hjets s hsd).2.2.1
  have hQ : DifferentiableOn ℝ Q (cartesianDomain D) :=
    orbitLift_differentiable (radialQuotient_differentiable (hF.differentiableOn (by norm_num)) ha)
      (fun s hsd => (ha s hsd).fderivWithin (hs.2.1 _ hsd))
  have he : EqOn (cartesianRadiusRatio r) (fun p => Q p+(1+b*(p 1^2+p 2^2)))
      (cartesianDomain D) := fun p _ => cartesianRadiusRatio_eq_remainder r b p
  have hPd : DifferentiableOn ℝ (fun p : Fin 3 → ℝ => 1+b*(p 1^2+p 2^2)) (cartesianDomain D) :=
    fun p _ => (quadraticCartesian_hasFDeriv b p).differentiableAt.differentiableWithinAt
  refine ⟨(hQ.add hPd).congr he,?_⟩
  intro t ht
  have hp : (t,t) ∈ D := riaSg_diagonal_mem (sq_nonneg c) hK huIn hP1 ht
  have hpE : ![t,0,0] ∈ cartesianDomain D := by
    simpa [cartesianDomain,cartesianOrbitPoint,cartesianRadius] using hp
  have hQ0 := compose_orbit_zero (ha t hp)
  have hP0 : HasFDerivWithinAt (𝕜 := ℝ)
      (fun p : Fin 3 → ℝ => 1+b*(p 1^2+p 2^2)) 0 (cartesianDomain D) ![t,0,0] := by
    simpa using (quadraticCartesian_hasFDeriv b ![t,0,0]).hasFDerivWithinAt (s := cartesianDomain D)
  have hsum : HasFDerivWithinAt (𝕜 := ℝ)
      (fun p => Q p+(1+b*(p 1^2+p 2^2))) 0 (cartesianDomain D) ![t,0,0] := by
    convert hQ0.add hP0 using 1; simp
  refine ⟨hsum.congr he (he hpE),?_⟩
  intro l
  apply quadraticShift_second_partial hE hQ hpE he l
  exact orbitQuotient_second_of_source hs.2.1 hE hconv hF hhalf hproj
    (fun s hsd => (hjets s hsd).1) (fun s hsd => (hjets s hsd).2.1)
    (fun s hsd => (hjets s hsd).2.2.1) hp (hjets t hp).2.2.2 l

end CriticalCollapse.Riasm275.MetricBridge

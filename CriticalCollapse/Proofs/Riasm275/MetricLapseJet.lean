module

public import CriticalCollapse.Proofs.Riasm275.MetricOrbitDifferential

@[expose] public section
namespace CriticalCollapse.Riasm275.MetricBridge
open Set Filter Topology Ri211 Riabc272

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810): the time-time
component of the actual Cartesian metric is the negative squared lapse. -/
theorem cartesianMatrix_lapse (Ω r : ℝ × ℝ → ℝ) (p : Fin 3 → ℝ) :
    cartesianMatrix Ω r p 0 0 = -Ω (cartesianOrbitPoint p) := by
  simp [cartesianMatrix,cartesianMetric,cartesianForm]

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810,L817-L820):
removing a radial quadratic source jet identifies the derivative of
each actual Cartesian first lapse partial. The residual premise is a
source Hessian identity, proved for solutions in the theorem below. -/
theorem orbitLift_second_quadratic {D : Set (ℝ × ℝ)} {Ω : ℝ × ℝ → ℝ} {t a : ℝ}
    (hD : UniqueDiffOn ℝ D) (hE : UniqueDiffOn ℝ (cartesianDomain D))
    (hΩ : ContDiffOn ℝ 2 Ω D) (hp : (t,t) ∈ D)
    (haxis : ∀ s, (s,s) ∈ D → fderivWithin ℝ Ω D (s,s) = 0)
    (hsecond : fderivWithin ℝ
      (fderivWithin ℝ (fun q => Ω q-(1+a*radialCoordinate q^2)) D) D (t,t) = 0)
    (l : Fin 3) :
    HasFDerivWithinAt (𝕜 := ℝ)
      (fun p => fderivWithin ℝ (fun q => Ω (cartesianOrbitPoint q))
        (cartesianDomain D) p (Pi.single l 1))
      ((2*a) • (((Pi.single l 1 : Fin 3 → ℝ) 1) • (ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ) +
        ((Pi.single l 1 : Fin 3 → ℝ) 2) • (ContinuousLinearMap.proj (2 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ)))
      (cartesianDomain D) ![t,0,0] := by
  let F := fun q => Ω q-(1+a*radialCoordinate q^2)
  let P := fun p : Fin 3 → ℝ => 1+a*(p 1^2+p 2^2)
  have hm : ContDiff ℝ 2 (fun q => 1+a*radialCoordinate q^2) := by
    unfold radialCoordinate
    fun_prop
  have hF : ContDiffOn ℝ 2 F D := hΩ.sub hm.contDiffOn
  obtain ⟨hU,hV⟩ := lapse_residual_partials hD hΩ a
  have hFa (s : ℝ) (hs : (s,s) ∈ D) : fderivWithin ℝ F D (s,s) = 0 := by
    rw [Calc.fderivWithin_eq_partials,hU hs,hV hs]
    have hu : partialU D Ω (s,s) = 0 := by simp [partialU,haxis s hs]
    have hv : partialV D Ω (s,s) = 0 := by simp [partialV,haxis s hs]
    simp [hu,hv,radialCoordinate]
  have hFlift := orbitLift_differentiable (hF.differentiableOn (by norm_num)) hFa
  have hzero := orbitLift_second_zero hD hE hF hp hFa hsecond l
  have hP (p : Fin 3 → ℝ) : HasFDerivAt P
      (a • ((2*p 1) • (ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ) +
        (2*p 2) • (ContinuousLinearMap.proj (2 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ))) p := by
    have h1 : HasFDerivAt (𝕜 := ℝ) (fun q : Fin 3 → ℝ => q 1)
        ((ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ)) p := hasFDerivAt_apply 1 p
    have h2 : HasFDerivAt (𝕜 := ℝ) (fun q : Fin 3 → ℝ => q 2)
        ((ContinuousLinearMap.proj (2 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ)) p := hasFDerivAt_apply 2 p
    convert (((h1.pow 2).add (h2.pow 2)).const_mul a).const_add 1 using 1;
      simp [pow_one,smul_smul]
  have he : (fun p => Ω (cartesianOrbitPoint p)) =
      (fun p => F (cartesianOrbitPoint p)+P p) := by
    funext p
    have hρ : radialCoordinate (cartesianOrbitPoint p) = cartesianRadius p := by
      unfold radialCoordinate cartesianOrbitPoint
      ring
    dsimp [F,P]
    rw [hρ,show cartesianRadius p^2 = p 1^2+p 2^2 from Real.sq_sqrt (by positivity)]
    ring
  have hepart : EqOn
      (fun p => fderivWithin ℝ (fun q => Ω (cartesianOrbitPoint q)) (cartesianDomain D) p
        (Pi.single l 1))
      (fun p => fderivWithin ℝ (fun q => F (cartesianOrbitPoint q)) (cartesianDomain D) p
        (Pi.single l 1)+2*a*(p 1*(Pi.single l 1 : Fin 3 → ℝ) 1+
          p 2*(Pi.single l 1 : Fin 3 → ℝ) 2)) (cartesianDomain D) := by
    intro p hpd
    dsimp only
    rw [he,fderivWithin_fun_add (hE _ hpd) (hFlift _ hpd)
      (hP p).differentiableAt.differentiableWithinAt,(hP p).hasFDerivWithinAt.fderivWithin (hE _ hpd)]
    simp
    ring
  have h1 : HasFDerivAt (𝕜 := ℝ) (fun q : Fin 3 → ℝ => q 1)
      (ContinuousLinearMap.proj 1) ![t,0,0] := hasFDerivAt_apply 1 ![t,0,0]
  have h2 : HasFDerivAt (𝕜 := ℝ) (fun q : Fin 3 → ℝ => q 2)
      (ContinuousLinearMap.proj 2) ![t,0,0] := hasFDerivAt_apply 2 ![t,0,0]
  have hpoly := (((h1.mul_const
    ((Pi.single l 1 : Fin 3 → ℝ) 1)).add
    (h2.mul_const
      ((Pi.single l 1 : Fin 3 → ℝ) 2))).const_mul (2*a)).hasFDerivWithinAt (s := cartesianDomain D)
  have hpE : ![t,0,0] ∈ cartesianDomain D := by
    simpa [cartesianDomain,cartesianOrbitPoint,cartesianRadius] using hp
  have H := hzero.add hpoly
  have HH : HasFDerivWithinAt (𝕜 := ℝ)
      (fun p => fderivWithin ℝ (fun q => F (cartesianOrbitPoint q)) (cartesianDomain D) p
        (Pi.single l 1)+2*a*(p 1*(Pi.single l 1 : Fin 3 → ℝ) 1+
          p 2*(Pi.single l 1 : Fin 3 → ℝ) 2))
      ((2*a) • (((Pi.single l 1 : Fin 3 → ℝ) 1) • (ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ) +
        ((Pi.single l 1 : Fin 3 → ℝ) 2) • (ContinuousLinearMap.proj (2 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ)))
      (cartesianDomain D) ![t,0,0] := by
    convert H using 1; simp [smul_smul]
  exact HH.congr hepart (hepart hpE)

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810,L763-L769,
L817-L820): the actual Cartesian lapse second jet is the radial quadratic
jet dictated by the Einstein equations, including at the initial centre. -/
theorem lapseLift_second_region {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
    (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hpos : ∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p)
    (hcentre : ∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ φ (t,t) = phiCenterLog c t)
    {t : ℝ} (ht : t ∈ Ico uIn 0) (l : Fin 3) :
    let D := regionK (c^2) K uIn
    let a := 2*partialU D φ (t,t)*partialV D φ (t,t)-Λ
    HasFDerivWithinAt (𝕜 := ℝ)
      (fun p => fderivWithin ℝ (fun q => Ω (cartesianOrbitPoint q))
        (cartesianDomain D) p (Pi.single l 1))
      ((2*a) • (((Pi.single l 1 : Fin 3 → ℝ) 1) • (ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ) +
        ((Pi.single l 1 : Fin 3 → ℝ) 2) • (ContinuousLinearMap.proj (2 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ)))
      (cartesianDomain D) ![t,0,0] := by
  let D := regionK (c^2) K uIn
  let a := 2*partialU D φ (t,t)*partialV D φ (t,t)-Λ
  have hP1 := riaBc_threshold_p1 hΛ hc hc1 hK huIn hcut
  have hp : (t,t) ∈ D := riaSg_diagonal_mem (sq_nonneg c) hK huIn hP1 ht
  have hE := cartesianDomain_region_uniqueDiff (sq_nonneg c) hK huIn hP1
  have hdata := riaBc_global_centerData hΛ hc hc1 hK huIn hcut hs hpos hcentre
  have haxis (s : ℝ) (hsd : (s,s) ∈ D) : fderivWithin ℝ Ω D (s,s) = 0 := by
    obtain ⟨_,_,_,_,_,hu,hv⟩ := hdata.2 (s,s) hsd rfl
    rw [Calc.fderivWithin_eq_partials,hu,hv]
    simp
  obtain ⟨h11,h12,h22⟩ := lapse_second_region hΛ hc hc1 hK huIn hcut hs hpos hcentre ht
  have h21 := Calc.partialV_partialU_comm hs.2.1
    (region_subset_closure_interior (sq_nonneg c) hK huIn hP1) hs.2.2.1 hp
  apply orbitLift_second_quadratic hs.2.1 hE hs.2.2.1 hp haxis
  apply lapse_residual_second_zero hs.2.1 hs.2.2.1 hp
  · linarith
  · linarith
  · rw [h21]; linarith
  · linarith

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810,L763-L769,
L817-L820): every time-time component of the actual Cartesian metric
second jet equals the required regular quadratic jet. -/
theorem cartesianSecondJet_lapse_region {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
    (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hpos : ∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p)
    (hcentre : ∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ φ (t,t) = phiCenterLog c t)
    {t : ℝ} (ht : t ∈ Ico uIn 0) (k l : Fin 3) :
    let D := regionK (c^2) K uIn
    cartesianSecondJet D Ω r ![t,0,0] k l 0 0 =
      centreQuadraticJet (2*partialU D φ (t,t)*partialV D φ (t,t)-Λ) (-Λ/3) k l 0 0 := by
  let D := regionK (c^2) K uIn
  have hP1 := riaBc_threshold_p1 hΛ hc hc1 hK huIn hcut
  have hE := cartesianDomain_region_uniqueDiff (sq_nonneg c) hK huIn hP1
  have hp : (t,t) ∈ D := riaSg_diagonal_mem (sq_nonneg c) hK huIn hP1 ht
  have hpE : ![t,0,0] ∈ cartesianDomain D := by
    simpa [cartesianDomain,cartesianOrbitPoint,cartesianRadius] using hp
  have he : EqOn (fun p => cartesianFirstJet D Ω r p l 0 0)
      (fun p => -fderivWithin ℝ (fun q => Ω (cartesianOrbitPoint q)) (cartesianDomain D) p
        (Pi.single l 1)) (cartesianDomain D) := by
    intro p hpd
    unfold cartesianFirstJet
    simp only [cartesianMatrix_lapse]
    change fderivWithin ℝ (-(fun q => Ω (cartesianOrbitPoint q))) (cartesianDomain D) p _ = _
    rw [fderivWithin_neg (hE _ hpd)]
    rfl
  have H := (lapseLift_second_region hΛ hc hc1 hK huIn hcut hs hpos hcentre ht l).neg
  have HH := (H.congr he (he hpE)).fderivWithin (hE _ hpE)
  change fderivWithin ℝ (fun p => cartesianFirstJet D Ω r p l 0 0)
    (cartesianDomain D) ![t,0,0] (Pi.single k 1) = _
  rw [HH]
  fin_cases k <;> fin_cases l <;> simp [centreQuadraticJet]

end CriticalCollapse.Riasm275.MetricBridge

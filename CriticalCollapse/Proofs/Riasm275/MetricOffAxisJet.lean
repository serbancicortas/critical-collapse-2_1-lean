module

public import CriticalCollapse.Proofs.Riasm275.MetricLapseRemainderLimits
public import CriticalCollapse.Proofs.Riasm275.MetricRadiusSquareLimits
public import CriticalCollapse.Proofs.Riasm275.MetricRemainderDifference
public import CriticalCollapse.Proofs.Riasm275.MetricQuadraticSecond
public import CriticalCollapse.Proofs.Riasm275.MetricOffWithin
public import CriticalCollapse.Proofs.Riasm275.MetricCartesianC1

@[expose] public section
namespace CriticalCollapse.Riasm275.MetricBridge
open Set Filter Topology Ri211 Riabc272

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810): every
radial unit projection is C² within the chart at an off-axis point. -/
theorem radialProjection_contDiffWithinAt_off {E : Set (Fin 3 → ℝ)}
    {p : Fin 3 → ℝ} (h0 : cartesianRadius p ≠ 0) (X : Fin 3 → ℝ) :
    ContDiffWithinAt ℝ 2 (fun q => radialProjection q X) E p := by
  have hN : ContDiffAt ℝ 2 (fun q : Fin 3 → ℝ => q 1*X 1+q 2*X 2) p := by fun_prop
  convert (hN.div (cartesianRadius_contDiffAt_off h0) h0).contDiffWithinAt (s := E) using 1
  funext q
  simp [radialProjection,div_eq_mul_inv]
  ring

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810,L756-L762,
L763-L769,L807-L823; RI-GAPS-A L135-L136): the full actual Cartesian
metric second jet has its joint off-axis regular-centre limit. All
divided source remainder estimates are proved, rather than assumed. -/
theorem cartesianSecondJet_tendsto_off_region {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
    (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hpos : ∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p)
    (hcentre : ∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ φ (t,t) = phiCenterLog c t)
    {t : ℝ} (ht : t ∈ Ico uIn 0) (k l i j : Fin 3) :
    let D := regionK (c^2) K uIn
    Tendsto (fun p => cartesianSecondJet D Ω r p k l i j)
      (𝓝[{p | p ∈ cartesianDomain D ∧ cartesianRadius p ≠ 0}] ![t,0,0])
      (𝓝 (centreQuadraticJet (2*partialU D φ (t,t)*partialV D φ (t,t)-Λ) (-Λ/3) k l i j)) := by
  let D := regionK (c^2) K uIn
  let E := cartesianDomain D
  let a := 2*partialU D φ (t,t)*partialV D φ (t,t)-Λ
  let b := -Λ/3
  let X : Fin 3 → ℝ := Pi.single i 1
  let Y : Fin 3 → ℝ := Pi.single j 1
  let α := -X 0*Y 0
  let β := X 1*Y 1+X 2*Y 2
  let FA := fun q => Ω q-(1+a*radialCoordinate q^2)
  let A := fun p => FA (cartesianOrbitPoint p)
  let B := fun p => cartesianRadiusRatio r p^2-(1+(2*b)*(p 1^2+p 2^2))
  let C := fun p => (A p-B p)*radialProjection p X*radialProjection p Y
  let P := fun p : Fin 3 → ℝ => -(1+a*(p 1^2+p 2^2))*X 0*Y 0+
    (1+(2*b)*(p 1^2+p 2^2))*β+(a-2*b)*spatialCovector X p*spatialCovector Y p
  have hP1 := riaBc_threshold_p1 hΛ hc hc1 hK huIn hcut
  have hE : UniqueDiffOn ℝ E := cartesianDomain_region_uniqueDiff (sq_nonneg c) hK huIn hP1
  have hPa : ContDiff ℝ 2 (fun q => 1+a*radialCoordinate q^2) := by
    unfold radialCoordinate; fun_prop
  have hFA : ContDiffOn ℝ 2 FA D := hs.2.2.1.sub hPa.contDiffOn
  obtain ⟨haxis,_⟩ := lapseResidual_jets_region hΛ hc hc1 hK huIn hcut hs hpos hcentre ht
  have hA : DifferentiableOn ℝ A E := orbitLift_differentiable
    (hFA.differentiableOn (by norm_num)) (fun s hsd => (haxis s hsd).2)
  have hN := (radiusRatio_differentials_region hΛ hc hc1 hK huIn hcut hs hcentre).1
  have hPb : ContDiff ℝ 2 (fun p : Fin 3 → ℝ => 1+(2*b)*(p 1^2+p 2^2)) := by fun_prop
  have hB : DifferentiableOn ℝ B E := (hN.fun_pow 2).fun_sub
    (hPb.differentiable (by norm_num)).differentiableOn
  have hAo (p : Fin 3 → ℝ) (hp : p ∈ E) (h0 : cartesianRadius p ≠ 0) :
      ContDiffWithinAt ℝ 2 A E p := orbitLift_contDiffWithinAt_off hFA hp h0
  have hBo (p : Fin 3 → ℝ) (hp : p ∈ E) (h0 : cartesianRadius p ≠ 0) :
      ContDiffWithinAt ℝ 2 B E p :=
    ((radiusRatio_contDiffWithinAt_off (hs.2.2.2.1.of_le (by norm_num)) hp h0).pow 2).sub hPb.contDiffWithinAt
  have hCo (p : Fin 3 → ℝ) (hp : p ∈ E) (h0 : cartesianRadius p ≠ 0) :
      ContDiffWithinAt ℝ 2 C E p :=
    (((hAo p hp h0).sub (hBo p hp h0)).mul (radialProjection_contDiffWithinAt_off h0 X)).mul
      (radialProjection_contDiffWithinAt_off h0 Y)
  have hP : ContDiff ℝ 2 P := by dsimp only [P,spatialCovector]; fun_prop
  have hPd : DifferentiableOn ℝ P E := (hP.differentiable (by norm_num)).differentiableOn
  have he : EqOn (fun p => cartesianMetric Ω r p X Y) (fun p => α*A p+β*B p+C p+P p) E := by
    intro p _
    change cartesianMetric Ω r p X Y = α*A p+β*B p+C p+P p
    rw [cartesianMetric_split]
    dsimp only [α,β,A,FA,B,C,P]
    rw [radialCoordinate_cartesianOrbitPoint,← cartesianRadius_sq]
    linear_combination (a-2*b)*radialProjection_product p X Y
  have hM : DifferentiableOn ℝ (fun p => cartesianMetric Ω r p X Y) E :=
    (cartesianMetric_contDiff_one_region hΛ hc hc1 hK huIn hcut hs hpos hcentre X Y).differentiableOn one_ne_zero
  have hC : DifferentiableOn ℝ C E :=
    (((hM.fun_sub (hA.const_mul α)).fun_sub (hB.const_mul β)).fun_sub hPd).congr (by
      intro p hp
      have H := he hp
      dsimp only at H
      linarith)
  obtain ⟨hA0,hA1,hA2⟩ := lapseLift_remainder_limits_region hΛ hc hc1 hK huIn hcut hs hpos hcentre ht
  obtain ⟨hB0,hB1,hB2⟩ := radiusSquare_remainder_limits_region hΛ hc hc1 hK huIn hcut hs hcentre ht
  have hClim := angularDifference_second_tendsto hE hA hB hAo hBo hA0 hB0 hA1 hB1 hA2 hB2 k l i j
  have HH := ((((hA2 k l).const_mul α).add ((hB2 k l).const_mul β)).add hClim).add_const
    (centreQuadraticJet a b k l i j)
  simp only [mul_zero,zero_add] at HH
  apply HH.congr'
  filter_upwards [self_mem_nhdsWithin] with p hp
  have hdA : DifferentiableWithinAt ℝ (fun q => fderivWithin ℝ A E q (Pi.single l 1)) E p :=
    ((hAo p hp.1 hp.2).fderivWithin_right_apply (m := 1) contDiffWithinAt_const hE
      (by norm_num) hp.1).differentiableWithinAt one_ne_zero
  have hdB : DifferentiableWithinAt ℝ (fun q => fderivWithin ℝ B E q (Pi.single l 1)) E p :=
    ((hBo p hp.1 hp.2).fderivWithin_right_apply (m := 1) contDiffWithinAt_const hE
      (by norm_num) hp.1).differentiableWithinAt one_ne_zero
  have hdC : DifferentiableWithinAt ℝ (fun q => fderivWithin ℝ C E q (Pi.single l 1)) E p :=
    ((hCo p hp.1 hp.2).fderivWithin_right_apply (m := 1) contDiffWithinAt_const hE
      (by norm_num) hp.1).differentiableWithinAt one_ne_zero
  have hdP : DifferentiableWithinAt ℝ (fun q => fderivWithin ℝ P E q (Pi.single l 1)) E p :=
    (hP.contDiffWithinAt.fderivWithin_right_apply (m := 1) contDiffWithinAt_const hE
      (by norm_num) hp.1).differentiableWithinAt one_ne_zero
  have he' : EqOn (fun p => cartesianMetric Ω r p X Y) (fun p => α*A p+β*B p+C p+(1 : ℝ)*P p) E := by
    intro q hq
    simpa only [one_mul] using he hq
  have Hjet := cartesianSecond_linear_eval hE hA hB hC hPd he' hp.1
    (Pi.single k 1) (Pi.single l 1) hdA hdB hdC hdP
  have HP : fderivWithin ℝ (fun q => fderivWithin ℝ P E q (Pi.single l 1)) E p (Pi.single k 1) =
      centreQuadraticJet a b k l i j := quadraticMetric_second_eval hE hp.1 a b k l i j
  change α*fderivWithin ℝ (fun q => fderivWithin ℝ A E q (Pi.single l 1)) E p (Pi.single k 1)+
    β*fderivWithin ℝ (fun q => fderivWithin ℝ B E q (Pi.single l 1)) E p (Pi.single k 1)+
    fderivWithin ℝ (fun q => fderivWithin ℝ C E q (Pi.single l 1)) E p (Pi.single k 1)+
    centreQuadraticJet a b k l i j =
    fderivWithin ℝ (fun q => fderivWithin ℝ (fun z => cartesianMetric Ω r z X Y) E q (Pi.single l 1)) E p (Pi.single k 1)
  rw [Hjet,HP,one_mul]

end CriticalCollapse.Riasm275.MetricBridge

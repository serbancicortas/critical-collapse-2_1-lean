module

public import CriticalCollapse.Proofs.Riasm275.MetricOrbitLimit
public import CriticalCollapse.Proofs.Riasm275.MetricRadialDivideJet
public import CriticalCollapse.Proofs.Riasm275.MetricSecondAlgebra
public import CriticalCollapse.Proofs.Riasm275.MetricSourceRemainderLimits

@[expose] public section
namespace CriticalCollapse.Riasm275.MetricBridge
open Set Filter Topology Ri211 Riabc272

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810,L763-L769,
L817-L820): the actual second lapse jet has the required joint off-axis
limit, under the original source solution and centre gauge hypotheses. -/
theorem lapseLift_second_tendsto_region {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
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
    let E := cartesianDomain D
    let a := 2*partialU D φ (t,t)*partialV D φ (t,t)-Λ
    Tendsto (fun p => fderivWithin ℝ (fun q => fderivWithin ℝ
      (fun z => Ω (cartesianOrbitPoint z)) E q (Pi.single l 1)) E p (Pi.single k 1))
      (𝓝[{p | p ∈ E ∧ cartesianRadius p ≠ 0}] ![t,0,0])
      (𝓝 (2*a*((Pi.single l 1 : Fin 3 → ℝ) 1*(Pi.single k 1 : Fin 3 → ℝ) 1+
        (Pi.single l 1 : Fin 3 → ℝ) 2*(Pi.single k 1 : Fin 3 → ℝ) 2))) := by
  let D := regionK (c^2) K uIn
  let E := cartesianDomain D
  let a := 2*partialU D φ (t,t)*partialV D φ (t,t)-Λ
  let F := fun q => Ω q-(1+a*radialCoordinate q^2)
  let Q := fun p => F (cartesianOrbitPoint p)
  have hP1 := riaBc_threshold_p1 hΛ hc hc1 hK huIn hcut
  have hp : (t,t) ∈ D := riaSg_diagonal_mem (sq_nonneg c) hK huIn hP1 ht
  have hE : UniqueDiffOn ℝ E := cartesianDomain_region_uniqueDiff (sq_nonneg c) hK huIn hP1
  have hm : ContDiff ℝ 2 (fun q => 1+a*radialCoordinate q^2) := by
    unfold radialCoordinate; fun_prop
  have hF : ContDiffOn ℝ 2 F D := hs.2.2.1.sub hm.contDiffOn
  obtain ⟨haxis,hsecond⟩ := lapseResidual_jets_region hΛ hc hc1 hK huIn hcut hs hpos hcentre ht
  have hFa := fun s (hsd : (s,s) ∈ D) => (haxis s hsd).2
  have hQ : DifferentiableOn ℝ Q E := orbitLift_differentiable (hF.differentiableOn (by norm_num)) hFa
  have hlim := orbitLift_second_tendsto_zero hs.2.1 hE (convex_region (sq_nonneg c) hK.le) hF
    (fun q hq => centreProjection_mem_region (sq_nonneg c) hK hq) hFa hp hsecond k l
  let C := 2*a*((Pi.single l 1 : Fin 3 → ℝ) 1*(Pi.single k 1 : Fin 3 → ℝ) 1+
    (Pi.single l 1 : Fin 3 → ℝ) 2*(Pi.single k 1 : Fin 3 → ℝ) 2)
  have H := hlim.add_const C
  simp only [zero_add] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with p hpd
  have he : EqOn (fun p => Ω (cartesianOrbitPoint p))
      (fun p => Q p+(1+a*(p 1^2+p 2^2))) E := by
    intro q _
    dsimp only [Q,F]
    rw [radialCoordinate_cartesianOrbitPoint,cartesianRadius_sq]
    ring
  have hC := orbitLift_contDiffWithinAt_off hF hpd.1 hpd.2
  have hpartial : DifferentiableWithinAt ℝ
      (fun q => fderivWithin ℝ Q E q (Pi.single l 1)) E p :=
    (hC.fderivWithin_right_apply (m := 1) contDiffWithinAt_const hE
      (by norm_num) hpd.1).differentiableWithinAt one_ne_zero
  exact (quadraticShift_second_eval hE hQ hpd.1 he k l hpartial).symm

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810,L756): the
time-time metric second jet is the negative actual lapse-lift second jet
on the entire chart domain, including its boundary. -/
theorem cartesianSecondJet_lapse_eq {D : Set (ℝ × ℝ)} {Ω r : ℝ × ℝ → ℝ}
    (hE : UniqueDiffOn ℝ (cartesianDomain D)) {p : Fin 3 → ℝ}
    (hp : p ∈ cartesianDomain D) (k l : Fin 3) :
    cartesianSecondJet D Ω r p k l 0 0 =
      -fderivWithin ℝ (fun q => fderivWithin ℝ
        (fun z => Ω (cartesianOrbitPoint z)) (cartesianDomain D) q (Pi.single l 1))
        (cartesianDomain D) p (Pi.single k 1) := by
  have he : EqOn (fun q => cartesianFirstJet D Ω r q l 0 0)
      (fun q => -fderivWithin ℝ (fun z => Ω (cartesianOrbitPoint z)) (cartesianDomain D) q (Pi.single l 1))
      (cartesianDomain D) := by
    intro q hq
    unfold cartesianFirstJet
    simp only [cartesianMatrix_lapse]
    change fderivWithin ℝ (-(fun z => Ω (cartesianOrbitPoint z))) (cartesianDomain D) q _ = _
    rw [fderivWithin_neg (hE _ hq)]
    rfl
  unfold cartesianSecondJet
  rw [fderivWithin_congr he (he hp)]
  change fderivWithin ℝ (-(fun q => fderivWithin ℝ
    (fun z => Ω (cartesianOrbitPoint z)) (cartesianDomain D) q (Pi.single l 1)))
    (cartesianDomain D) p _ = _
  rw [fderivWithin_neg (hE _ hp)]
  rfl

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810,L763-L769,
L817-L820): all nine actual second-jet entries of the time-time metric
coefficient have the required joint off-axis centre limit. -/
theorem cartesianSecondJet_lapse_tendsto_region {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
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
    Tendsto (fun p => cartesianSecondJet D Ω r p k l 0 0)
      (𝓝[{p | p ∈ cartesianDomain D ∧ cartesianRadius p ≠ 0}] ![t,0,0])
      (𝓝 (centreQuadraticJet (2*partialU D φ (t,t)*partialV D φ (t,t)-Λ) (-Λ/3) k l 0 0)) := by
  have hP1 := riaBc_threshold_p1 hΛ hc hc1 hK huIn hcut
  have hE := cartesianDomain_region_uniqueDiff (sq_nonneg c) hK huIn hP1
  have H := (lapseLift_second_tendsto_region hΛ hc hc1 hK huIn hcut hs hpos hcentre ht k l).neg
  have he : -(2*(2*partialU (regionK (c^2) K uIn) φ (t,t)*partialV (regionK (c^2) K uIn) φ (t,t)-Λ)*
      ((Pi.single l 1 : Fin 3 → ℝ) 1*(Pi.single k 1 : Fin 3 → ℝ) 1+
        (Pi.single l 1 : Fin 3 → ℝ) 2*(Pi.single k 1 : Fin 3 → ℝ) 2)) =
      centreQuadraticJet (2*partialU (regionK (c^2) K uIn) φ (t,t)*
        partialV (regionK (c^2) K uIn) φ (t,t)-Λ) (-Λ/3) k l 0 0 := by
    fin_cases k <;> fin_cases l <;> simp [centreQuadraticJet]
  rw [he] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with p hp
  exact (cartesianSecondJet_lapse_eq hE hp.1 k l).symm

end CriticalCollapse.Riasm275.MetricBridge

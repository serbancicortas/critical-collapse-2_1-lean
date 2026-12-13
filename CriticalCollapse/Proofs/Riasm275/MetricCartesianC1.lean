module

public import CriticalCollapse.Proofs.Riasm275.MetricCartesianTwice
public import CriticalCollapse.Proofs.Riasm275.MetricCartesianRegular

@[expose] public section
namespace CriticalCollapse.Riasm275.MetricBridge
open Set Filter Topology Ri211 Riabc272

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810,L807-L823):
C² off the axis together with actual second differentiability on the axis
proves C¹ regularity of the chart metric throughout its source domain. -/
theorem cartesian_contDiff_one_of_axis_differentials {D : Set (ℝ × ℝ)}
    {f : (Fin 3 → ℝ) → ℝ}
    (hE : UniqueDiffOn ℝ (cartesianDomain D))
    (hOff : ContDiffOn ℝ 2 f {p | p ∈ cartesianDomain D ∧ cartesianRadius p ≠ 0})
    (hAxis : ∀ t, ![t,0,0] ∈ cartesianDomain D →
      DifferentiableWithinAt ℝ f (cartesianDomain D) ![t,0,0] ∧
      DifferentiableWithinAt ℝ (fderivWithin ℝ f (cartesianDomain D)) (cartesianDomain D) ![t,0,0]) :
    ContDiffOn ℝ 1 f (cartesianDomain D) := by
  let E := cartesianDomain D
  let T := {p : Fin 3 → ℝ | cartesianRadius p ≠ 0}
  let S := E ∩ T
  have hρ : Continuous cartesianRadius := by unfold cartesianRadius; fun_prop
  have hT : IsOpen T := isOpen_ne_fun hρ continuous_const
  have hS : UniqueDiffOn ℝ S := hE.inter hT
  have hnhds {p : Fin 3 → ℝ} (hp : p ∈ T) : S ∈ 𝓝[E] p :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hT.mem_nhds hp))
  have hefd : EqOn (fderivWithin ℝ f E) (fderivWithin ℝ f S) S := by
    intro p hp
    change fderivWithin ℝ f E p = fderivWithin ℝ f (E ∩ T) p
    rw [fderivWithin_inter (hT.mem_nhds hp.2)]
  have hfdOff : ContinuousOn (fderivWithin ℝ f E) S :=
    (hOff.continuousOn_fderivWithin hS (by norm_num)).congr hefd
  have hPoint (p : Fin 3 → ℝ) (hp : p ∈ E) :
      DifferentiableWithinAt ℝ f E p ∧ ContinuousWithinAt (fderivWithin ℝ f E) E p := by
    by_cases h0 : cartesianRadius p = 0
    · obtain ⟨hx,hy⟩ := coordinate_abs_le_radius p
      rw [h0] at hx hy
      have hx0 : p 1 = 0 := abs_nonpos_iff.mp hx
      have hy0 : p 2 = 0 := abs_nonpos_iff.mp hy
      have he : p = ![p 0,0,0] := by ext i; fin_cases i <;> simp [hx0,hy0]
      obtain ⟨hd,hdd⟩ := hAxis (p 0) (by simpa only [← he] using hp)
      rw [← he] at hd hdd
      exact ⟨hd,hdd.continuousWithinAt⟩
    · have hpS : p ∈ S := ⟨hp,h0⟩
      exact ⟨(hOff.differentiableOn (by norm_num) p hpS).mono_of_mem_nhdsWithin (hnhds h0),
        (hfdOff p hpS).mono_of_mem_nhdsWithin (hnhds h0)⟩
  apply (contDiffOn_succ_iff_fderivWithin (n := 0) hE).mpr
  exact ⟨fun p hp => (hPoint p hp).1,by simp,contDiffOn_zero.mpr (fun p hp => (hPoint p hp).2)⟩

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810,L807-L823):
the actual Cartesian metric is C¹ on the full source chart, including the
initial centre and the regular axis, with within-domain derivatives. -/
theorem cartesianMetric_contDiff_one_region {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
    (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hpos : ∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p)
    (hcentre : ∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ φ (t,t) = phiCenterLog c t) (X Y : Fin 3 → ℝ) :
    let D := regionK (c^2) K uIn
    ContDiffOn ℝ 1 (fun p => cartesianMetric Ω r p X Y) (cartesianDomain D) := by
  have hP1 := riaBc_threshold_p1 hΛ hc hc1 hK huIn hcut
  have hE := cartesianDomain_region_uniqueDiff (sq_nonneg c) hK huIn hP1
  apply cartesian_contDiff_one_of_axis_differentials hE
    (cartesianMetric_contDiff_offCentre hs.2.2.1 (hs.2.2.2.1.of_le (by norm_num)) X Y)
  intro t ht
  have htd : (t,t) ∈ regionK (c^2) K uIn := by
    simpa [cartesianDomain,cartesianOrbitPoint,cartesianRadius] using ht
  have hti : t ∈ Ico uIn 0 := ⟨htd.1,htd.2.1⟩
  have H := cartesianMetric_twiceDifferentiable_centre_region hΛ hc hc1 hK huIn hcut hs hpos hcentre hti X Y
  exact ⟨H.1.differentiableWithinAt,H.2⟩

end CriticalCollapse.Riasm275.MetricBridge

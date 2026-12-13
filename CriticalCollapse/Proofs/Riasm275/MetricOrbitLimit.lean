module

public import CriticalCollapse.Proofs.Riasm275.MetricOrbitHessian
public import CriticalCollapse.Proofs.Riasm275.MetricRadialUniform

@[expose] public section
namespace CriticalCollapse.Riasm275.MetricBridge
open Set Filter Topology

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810): the null
radial coordinate agrees with the Cartesian radius on the orbit map. -/
theorem radialCoordinate_cartesianOrbitPoint (p : Fin 3 → ℝ) :
    radialCoordinate (cartesianOrbitPoint p) = cartesianRadius p := by
  unfold radialCoordinate cartesianOrbitPoint
  ring

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810): an off-axis
Cartesian approach to the centre maps to a strictly positive source
radial approach inside the solution domain. -/
theorem cartesianOrbitPoint_tendsto_off (D : Set (ℝ × ℝ)) (t : ℝ) :
    Tendsto cartesianOrbitPoint
      (𝓝[{p | p ∈ cartesianDomain D ∧ cartesianRadius p ≠ 0}] ![t,0,0])
      (𝓝[{q : ℝ × ℝ | q ∈ D ∧ q.1 < q.2}] (t,t)) := by
  have hm : MapsTo cartesianOrbitPoint
      {p | p ∈ cartesianDomain D ∧ cartesianRadius p ≠ 0}
      {q : ℝ × ℝ | q ∈ D ∧ q.1 < q.2} := by
    intro p hp
    refine ⟨hp.1,?_⟩
    have hρ : 0 < cartesianRadius p := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hp.2)
    change p 0-cartesianRadius p < p 0+cartesianRadius p
    linarith
  have H := (cartesianOrbitPoint_continuous.continuousWithinAt
    (x := ![t,0,0])).tendsto_nhdsWithin hm
  simpa [cartesianOrbitPoint,cartesianRadius] using H

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810,L807-L823):
if the source first jet vanishes on the axis and its Hessian vanishes at
the limiting centre, every actual second lifted partial tends to zero
jointly from the off-axis domain. No off-domain derivative is used. -/
theorem orbitLift_second_tendsto_zero {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {t : ℝ}
    (hD : UniqueDiffOn ℝ D) (hE : UniqueDiffOn ℝ (cartesianDomain D))
    (hconv : Convex ℝ D) (hf : ContDiffOn ℝ 2 f D)
    (hproj : ∀ q ∈ D, centreProjection q ∈ D)
    (haxis : ∀ s, (s,s) ∈ D → fderivWithin ℝ f D (s,s) = 0)
    (hp : (t,t) ∈ D)
    (hsecond : fderivWithin ℝ (fderivWithin ℝ f D) D (t,t) = 0) (k l : Fin 3) :
    Tendsto (fun p => fderivWithin ℝ (fun q => fderivWithin ℝ
      (fun z => f (cartesianOrbitPoint z)) (cartesianDomain D) q (Pi.single l 1))
      (cartesianDomain D) p (Pi.single k 1))
      (𝓝[{p | p ∈ cartesianDomain D ∧ cartesianRadius p ≠ 0}] ![t,0,0]) (𝓝 0) := by
  have hdf := hf.fderivWithin hD (m := 1) (by norm_num)
  have Hdf := radial_norm_tendsto_zero hD hconv hdf hproj
    (fun q hq => haxis ((q.1+q.2)/2) (hproj q hq)) hp hsecond
  have horbit := cartesianOrbitPoint_tendsto_off D t
  have HD : Tendsto cartesianOrbitPoint
      (𝓝[{p | p ∈ cartesianDomain D ∧ cartesianRadius p ≠ 0}] ![t,0,0]) (𝓝[D] (t,t)) :=
    horbit.mono_right (nhdsWithin_mono _ (fun _ h => h.1))
  have HH := (((hdf.continuousOn_fderivWithin hD le_rfl) (t,t) hp).norm).tendsto.comp HD
  rw [hsecond,norm_zero] at HH
  have HQ := Hdf.comp horbit
  simp only [Function.comp_def,radialCoordinate_cartesianOrbitPoint] at HQ
  apply squeeze_zero_norm'
    (a := fun p => 4*‖fderivWithin ℝ (fderivWithin ℝ f D) D (cartesianOrbitPoint p)‖+
      2*(‖fderivWithin ℝ f D (cartesianOrbitPoint p)‖/cartesianRadius p))
  · filter_upwards [self_mem_nhdsWithin] with p hpd
    rw [Real.norm_eq_abs]
    convert orbitLift_second_bound hD hE hf hpd.1 hpd.2 k l using 1
    ring
  · simpa using (HH.const_mul 4).add (HQ.const_mul 2)

end CriticalCollapse.Riasm275.MetricBridge

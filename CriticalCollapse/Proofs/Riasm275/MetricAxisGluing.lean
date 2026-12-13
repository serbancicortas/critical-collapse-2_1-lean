module

public import CriticalCollapse.Proofs.Riasm275.MetricAxisJetContinuous

@[expose] public section
namespace CriticalCollapse.Riasm275.MetricBridge
open Set Filter Topology

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810): a point
of zero Cartesian radius lies on the time axis. -/
theorem cartesian_eq_axis_of_radius_zero {p : Fin 3 → ℝ} (h0 : cartesianRadius p = 0) :
    p = ![p 0,0,0] := by
  obtain ⟨hx,hy⟩ := coordinate_abs_le_radius p
  rw [h0] at hx hy
  have hx0 : p 1 = 0 := abs_nonpos_iff.mp hx
  have hy0 : p 2 = 0 := abs_nonpos_iff.mp hy
  ext i
  fin_cases i <;> simp [hx0,hy0]

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810,L756):
continuity on the full chart follows from continuity off the axis,
continuity along the axis, and the joint transverse centre limit.
The domain may have a boundary at the initial centre. -/
theorem cartesian_continuousOn_of_axis_off {V : Type*} [TopologicalSpace V]
    {E : Set (Fin 3 → ℝ)} {F : (Fin 3 → ℝ) → V}
    (hoff : ∀ p ∈ E, cartesianRadius p ≠ 0 → ContinuousWithinAt F E p)
    (haxis : ContinuousOn (fun t => F ![t,0,0]) {t | ![t,0,0] ∈ E})
    (hlim : ∀ t, ![t,0,0] ∈ E → Tendsto F
      (𝓝[{p | p ∈ E ∧ cartesianRadius p ≠ 0}] ![t,0,0]) (𝓝 (F ![t,0,0]))) :
    ContinuousOn F E := by
  let A := {p : Fin 3 → ℝ | p ∈ E ∧ cartesianRadius p = 0}
  let O := {p : Fin 3 → ℝ | p ∈ E ∧ cartesianRadius p ≠ 0}
  have hm : MapsTo (fun p : Fin 3 → ℝ => p 0) A {t | ![t,0,0] ∈ E} := by
    intro p hp
    change ![p 0,0,0] ∈ E
    rw [← cartesian_eq_axis_of_radius_zero hp.2]
    exact hp.1
  have hc : ContinuousOn (fun p : Fin 3 → ℝ => p 0) A := by fun_prop
  have hA : ContinuousOn F A := (haxis.comp hc hm).congr (by
    intro p hp
    exact congrArg F (cartesian_eq_axis_of_radius_zero hp.2))
  have hsplit : O ∪ A = E := by
    ext p
    constructor
    · rintro (hp | hp) <;> exact hp.1
    · intro hp
      by_cases h0 : cartesianRadius p = 0
      · exact Or.inr ⟨hp,h0⟩
      · exact Or.inl ⟨hp,h0⟩
  intro p hp
  by_cases h0 : cartesianRadius p = 0
  · have he := cartesian_eq_axis_of_radius_zero h0
    have hpaxis : ![p 0,0,0] ∈ E := by simpa only [← he] using hp
    have hpa : ![p 0,0,0] ∈ A := ⟨hpaxis,by simp [cartesianRadius]⟩
    have hO : ContinuousWithinAt F O ![p 0,0,0] := hlim (p 0) hpaxis
    have H : ContinuousWithinAt F (O ∪ A) ![p 0,0,0] := hO.union (hA _ hpa)
    simpa only [hsplit,← he] using H
  · exact hoff p hp h0

end CriticalCollapse.Riasm275.MetricBridge

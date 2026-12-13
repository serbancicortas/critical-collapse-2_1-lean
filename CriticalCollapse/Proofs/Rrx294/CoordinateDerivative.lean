module

public import CriticalCollapse.Proofs.Rrx294.CoordinateIntegral

@[expose] public section
namespace CriticalCollapse.Rrx294
open Set MeasureTheory
open scoped Topology

/-- Graph node P:region-ii-epsilon-part-2-proposition#renormalized-coordinate
(arXiv v1 L.2745): the actual integral-defined coordinate has its source
first Jacobian within the closed interval, including both endpoints. -/
theorem tildeV_hasDerivWithinAt {eps a T VEnd V : ℝ} {gammaTrace : ℝ → ℝ}
    (hV : V ∈ Icc VEnd 0)
    (hF : ContinuousOn (fun s => (2*T^a/gammaTrace s)^(eps*(2-eps))) (Icc VEnd 0)) :
    HasDerivWithinAt (tildeV eps a T gammaTrace)
      ((2*T^a/gammaTrace V)^(eps*(2-eps))) (Icc VEnd 0) V := by
  let F : ℝ → ℝ := fun s => (2*T^a/gammaTrace s)^(eps*(2-eps))
  let : Fact (V ∈ Icc VEnd 0) := ⟨hV⟩
  have hInt : IntervalIntegrable F volume 0 V := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_ge hV.2]
    exact hF.mono (Icc_subset_Icc hV.1 le_rfl)
  exact intervalIntegral.integral_hasDerivWithinAt_right hInt
    (hF.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc V) (hF V hV)

/-- Graph node P:region-ii-epsilon-part-2-proposition#tilde-v-comparability
(arXiv v1 L.2745-2747): the frozen within-interval first Jacobian is the
literal source power, at every closed-interval point. -/
theorem tildeV_derivWithin {eps a T VEnd V : ℝ} {gammaTrace : ℝ → ℝ}
    (hVEnd : VEnd < 0) (hV : V ∈ Icc VEnd 0)
    (hF : ContinuousOn (fun s => (2*T^a/gammaTrace s)^(eps*(2-eps))) (Icc VEnd 0)) :
    derivWithin (tildeV eps a T gammaTrace) (Icc VEnd 0) V =
      (2*T^a/gammaTrace V)^(eps*(2-eps)) :=
  (tildeV_hasDerivWithinAt hV hF).derivWithin (uniqueDiffOn_Icc hVEnd V hV)

end CriticalCollapse.Rrx294

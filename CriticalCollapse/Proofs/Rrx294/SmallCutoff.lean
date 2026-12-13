module

public import CriticalCollapse.Proofs.Rrx294.Parameters

@[expose] public section
namespace CriticalCollapse.Rrx294
open Set Elem Filter
open scoped Topology

/-- Graph node RR-P, P1(iii):
a fixed positive cutoff power has a positive uniform epsilon threshold,
chosen before any cone or point. -/
theorem rrP_cutoffPower_threshold {b : ℝ} (hb : 0 < b) :
    ∃ epsB > 0, ∀ eps : ℝ, 0 < eps → eps ≤ epsB → |uEps eps| ^ b ≤ eps := by
  have hevent : {eps : ℝ | |uEps eps| ^ b ≤ eps} ∈ 𝓝[>] 0 := bn01_rpow_le_eps hb
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhdsWithin_iff.mp hevent
  refine ⟨δ/2, by positivity, ?_⟩
  intro eps he0 he1
  apply hsub
  constructor
  · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos he0]
    linarith
  · exact he0

end CriticalCollapse.Rrx294

module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic

@[expose] public section
namespace CriticalCollapse.ExtOwnerC
open Set

/-- Graph node P5IMP-DCONT, continuity intermediate: a continuous normalized maximum starting at zero cannot leave
the improved half bound when the unit bound always improves to one half.
This proves only the one-parameter topological step; quotient continuity
and its actual PDE inputs are separate obligations. -/
theorem p5impDcont_continuity {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (h0 : f 0 = 0)
    (himprove : ∀ t ∈ Icc 0 1, f t ≤ 1 → f t ≤ 1/2) :
    ∀ t ∈ Icc 0 1, f t ≤ 1/2 := by
  intro t ht
  by_contra hbad
  have hlarge : 1 < f t := by
    by_contra h
    exact hbad (himprove t ht (le_of_not_gt h))
  have hcont : ContinuousOn f (Icc 0 t) := hf.mono (Icc_subset_Icc le_rfl ht.2)
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc ht.1 hcont
    (show (3/4:ℝ) ∈ Icc (f 0) (f t) by rw [h0]; constructor <;> linarith)
  have hs1 : s ∈ Icc 0 1 := ⟨hs.1,hs.2.trans ht.2⟩
  have hh := himprove s hs1 (show f s ≤ 1 by rw [he]; norm_num)
  rw [he] at hh
  norm_num at hh

end CriticalCollapse.ExtOwnerC

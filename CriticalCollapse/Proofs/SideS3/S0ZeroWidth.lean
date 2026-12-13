module

public import CriticalCollapse.Proofs.SideS3.WeightedS

/-! # Degenerate-domain diagnostic for the literal GT-CT-S0 contract
The node block does not separately state δ > 0. With frozen fderivWithin derivatives,
the second centre trace is false on a singleton triangle. This file records that issue
without changing the positive-width theorem.
-/

@[expose] public section
namespace CriticalCollapse.SideS3
open Real Set MeasureTheory intervalIntegral Filter Topology
  CriticalCollapse.Abel CriticalCollapse.SideS CriticalCollapse.SideS2

/-- Graph node GT-CT-S0 (L.249): a zero-width sideways triangle is a singleton. -/
lemma sideTriangle_zeroWidth (t : ℝ) : sideTriangle t 0 = {((0:ℝ),t)} := by
  ext q
  simp only [sideTriangle,mem_ofPred_eq,mem_singleton_iff]
  constructor
  · intro h
    apply Prod.ext <;> dsimp <;> linarith [h.1,h.2.1,h.2.2.1,h.2.2.2]
  · rintro rfl
    exact ⟨by simp,by simp,by simp,by simp⟩

/-- Graph node GT-CT-S0 (L.249): if δ = 0 is admitted literally, g = 1 is C¹
but the frozen second radial centre partial is zero, contradicting the asserted g/2 trace. -/
theorem gtCtS0_zeroWidth_counterexample (t : ℝ) :
    ContDiffOn ℝ 1 (fun _ : ℝ × ℝ => (1:ℝ)) (sideTriangle t 0) ∧
    partialU (sideTriangle t 0) (partialU (sideTriangle t 0)
      (sideS (fun _ : ℝ × ℝ => (1:ℝ)))) (0,t) ≠ (1/2:ℝ) := by
  refine ⟨contDiffOn_const,?_⟩
  have ha : ¬AccPt ((0:ℝ),t) (𝓟 {((0:ℝ),t)}) :=
    fun h => (finite_singleton ((0:ℝ),t)).not_infinite (Set.Infinite.of_accPt h)
  rw [partialU,sideTriangle_zeroWidth,fderivWithin_zero_of_not_accPt ha]
  norm_num

end CriticalCollapse.SideS3

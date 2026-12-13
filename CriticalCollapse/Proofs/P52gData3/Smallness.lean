module

public import CriticalCollapse.Proofs.P52gData2.EdgeBounds

@[expose] public section

namespace CriticalCollapse.P52gData

/-- Graph node P52G-DATAR (P52-GAPS L.157): a positive power of epsilon
absorbs any fixed coefficient. The threshold is chosen before epsilon. -/
theorem datar_smallness {w η : ℝ} (hw : 0 < w) (hη : 0 < η) (C : ℝ) :
    ∃ U : ℝ, 0 < U ∧ U ≤ 1 ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ U → C * ε ^ w ≤ η := by
  have hc : ContinuousAt (fun x : ℝ => C * x ^ w) 0 :=
    continuousAt_const.mul (Real.continuousAt_rpow_const 0 w (Or.inr hw.le))
  obtain ⟨δ, hδ, hbound⟩ := Metric.continuousAt_iff.mp hc η hη
  refine ⟨min 1 (δ / 2), lt_min zero_lt_one (by positivity), min_le_left _ _, ?_⟩
  intro ε hε hεU
  have hεδ : dist ε 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε]
    have hh := hεU.trans (min_le_right 1 (δ / 2))
    linarith
  have hb := hbound hεδ
  simp only [Real.dist_eq, Real.zero_rpow hw.ne', mul_zero, sub_zero] at hb
  exact (le_abs_self _).trans hb.le

end CriticalCollapse.P52gData

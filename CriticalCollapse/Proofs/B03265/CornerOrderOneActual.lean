module

public import CriticalCollapse.Proofs.B03265.CornerKernel

@[expose] public section
namespace CriticalCollapse.B03265
open AxcK AxcK3Verified Set

/-- Graph node BNC09-03, order-one transport step ( BNC09-03 NOTE): the actual two-step weighted scalar
transport on every radius in Lemma K's source class contracts by
`0.684` at the corrected cutoff `θ₀=0.027`. -/
theorem bnc0903_actual_orderOne_twoStep {η a b : ℝ}
    (R : Radius η a b (27/1000)) {p : ℝ × ℝ → ℝ}
    (hp : IsSourceTransportField η p) :
    puncturedSup η (twoStep η R.r p) ≤ (684/1000:ℝ)*fieldSup η p := by
  have h := (gtAxcTwoStep R).2.2.1 p hp
  have hs : 0 ≤ fieldSup η p := by
    have h0 := gtAxc_abs_le_fieldSup
      (sourceField_isTransportField R.eta_pos.le hp)
      (z := (0,0)) (show (0,0) ∈ quadrant η by simp [quadrant,R.eta_pos.le])
    exact (abs_nonneg _).trans h0
  exact h.2.trans (mul_le_mul_of_nonneg_right (bnc0903_kernel_at_cutoff.le) hs)

end CriticalCollapse.B03265

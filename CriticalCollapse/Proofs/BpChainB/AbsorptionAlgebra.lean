module

public import CriticalCollapse.Proofs.BpChainB.Constants

@[expose] public section
namespace CriticalCollapse.BpChainB

/-- BP-PERT-a#absorption,: a finite nonnegative
supremum satisfying the source contraction must vanish. This is an algebraic
helper; deriving the contraction from the field equations remains an obligation. -/
theorem bpPertA_absorption_sup_zero {T c : ℝ} (hT : 0 ≤ T)
    (hc : c ≤ 25 / 1000) (hcontract : T ≤ c * T) : T = 0 := by
  have := mul_le_mul_of_nonneg_right hc hT
  linarith

/-- BP-PERT-a#absorption, (3.6): S8 absorbs the quadratic coefficient β₂. -/
theorem bpPertA_absorption_beta2 {L A U v : ℝ}
    (hS8 : 330000 * L * A * U * v ≤ 1) :
    50 + 16000000 * L * A * U * v ≤ 100 := by
  linarith

/-- BP-PERT-a#absorption, (3.6): S9 absorbs the linear coefficient β₁. -/
theorem bpPertA_absorption_beta1 {L A vs : ℝ}
    (hS9 : 26000000 * L * A * vs ≤ 1) :
    2000 * Real.sqrt L * (1 + 1280000 * L * A * vs) ≤ 2100 * Real.sqrt L := by
  have h := mul_le_mul_of_nonneg_right hS9 (Real.sqrt_nonneg L)
  nlinarith only [h, Real.sqrt_nonneg L]

/-- BP-PERT-a#absorption, (3.7): the source coefficient has the valid bound
0.025. The graph's rounded 0.0246 is slightly smaller than its threshold gives. -/
theorem bpPertA_absorption_contraction {L A vs : ℝ}
    (hS9 : 26000000 * L * A * vs ≤ 1) :
    (L / 4) * (8 + 2560000) * A * vs ≤ 25 / 1000 := by
  linarith

/-- BP-PERT-a#absorption, graph rounding audit: at equality in S9 the displayed
coefficient is strictly larger than 0.0246. -/
theorem bpPertA_absorption_rounding :
    (8 + 2560000 : ℝ) / (4 * 26000000) > 246 / 10000 := by
  norm_num

end CriticalCollapse.BpChainB

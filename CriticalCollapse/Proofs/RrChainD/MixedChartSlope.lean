module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public section

namespace CriticalCollapse.RrChainD
open Set
open scoped ContDiff

/-- Section 6 mixed chart (GT-CONT §2.9, L.549–555). The positive
integrand for the shifted chart exists for every negative splice point.
The smooth cutoff combines the identity Jacobian with the physical
V-coordinate Jacobian on the two specified intervals. -/
theorem strip2G_exists_mixedChartSlope {n vC : ℝ} (hn : 0 < n) (hC : vC < 0) :
    ∃ g : ℝ → ℝ, ContDiffOn ℝ ∞ g (Iio 0) ∧
      (∀ v < 0, 0 < g v) ∧ EqOn g (fun _ => 1) (Iic vC) ∧
      EqOn g (fun v => (2*n)⁻¹ * (-v)^((2*n)⁻¹-1)) (Ico (vC / 2) 0) := by
  let a : ℝ → ℝ := fun v => Real.smoothTransition ((v-vC)/(-vC/2))
  let q : ℝ → ℝ := fun v => (2*n)⁻¹ * (-v)^((2*n)⁻¹-1)
  have hd : 0 < -vC/2 := by linarith
  have hq (v : ℝ) (hv : v < 0) : 0 < q v :=
    mul_pos (inv_pos.mpr (mul_pos (by norm_num) hn)) (Real.rpow_pos_of_pos (neg_pos.mpr hv) _)
  have ha : ContDiff ℝ ∞ a :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  have hqd : ContDiffOn ℝ ∞ q (Iio 0) := by
    dsimp [q]
    exact contDiffOn_const.mul (contDiffOn_id.neg.rpow_const_of_ne
      (fun v hv => neg_ne_zero.mpr (ne_of_lt hv)))
  refine ⟨fun v => (1-a v)+a v*q v, (contDiffOn_const.sub ha.contDiffOn).add
    (ha.contDiffOn.mul hqd), ?_, ?_, ?_⟩
  · intro v hv
    have h0 : 0 ≤ a v := Real.smoothTransition.nonneg _
    have h1 : a v ≤ 1 := Real.smoothTransition.le_one _
    by_cases h : a v = 0
    · simp [h]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr h1)
        (mul_pos (lt_of_le_of_ne h0 (Ne.symm h)) (hq v hv))
  · intro v hv
    have hz : a v = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hv) hd.le)
    simp [hz]
  · intro v hv
    have ho : a v = 1 := Real.smoothTransition.one_of_one_le
      ((le_div_iff₀ hd).mpr (by have := hv.1; linarith))
    simp only [ho, sub_self, one_mul, zero_add, q]

end CriticalCollapse.RrChainD

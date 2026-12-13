module

public import CriticalCollapse.Proofs.P5a288.Flux

@[expose] public section
namespace CriticalCollapse.ExtOwnerB
open Set

/-- Graph node P5IMP-DA2, outgoing-flux step
(P51-P52-IMPROVE section 4.0, D-Psi0): the L1 norm of a pure
difference jet has the exact three-halves V power, including V=0. -/
theorem integral_abs_three_halves {g : ℝ → ℝ} {V A : ℝ}
    (hV : 0 ≤ V) (hA : 0 ≤ A) (hg : ContinuousOn g (Icc 0 V))
    (hflux : (∫ t in 0..V, (g t)^2) ≤ A^2*V^2) :
    (∫ t in 0..V, |g t|) ≤ A*V^(3/2:ℝ) := by
  have hcs := P5a288.integral_sq_le_length_mul_integral_sq hV hg.abs
  simp only [sq_abs] at hcs
  have hvpow : (V^(3/2:ℝ))^2 = V^3 := by
    rw [← Real.rpow_natCast _ 2,← Real.rpow_mul hV]
    norm_num
  have hh := hcs.trans (mul_le_mul_of_nonneg_left hflux hV)
  have hn : 0 ≤ A*V^(3/2:ℝ) := mul_nonneg hA (Real.rpow_nonneg hV _)
  nlinarith

end CriticalCollapse.ExtOwnerB

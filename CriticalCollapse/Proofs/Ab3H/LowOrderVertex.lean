module

public import CriticalCollapse.Proofs.Centre.AB3Formula
public import CriticalCollapse.Proofs.Abel2.SupBounds

/-!
# The vertex clauses of low-order Abel inversion

Source: L.450–456, using (★).
The unrestricted-length uniform norm estimate in that node requires clarification;
these identities hold for every interval length and introduce no extra hypotheses.
-/

@[expose] public section

namespace CriticalCollapse.Ab3H

open Real Set MeasureTheory intervalIntegral CriticalCollapse.Abel
  CriticalCollapse.Abel2 CriticalCollapse.Centre

/-- Graph node GT-CT-AB3: F(0) = f(0). -/
theorem gtCtAb3_value_zero (ℓ : ℝ) (f : ℝ → ℝ) :
    abelInverse ℓ f 0 = f 0 := by
  simp [abelInverse]

/-- Graph node GT-CT-AB3: M1 sends a constant
q = c to the constant 2c. -/
theorem gtCtAb3_M1_const (c τ : ℝ) : abelM1 (fun _ => c) τ = 2 * c := by
  simp only [abelM1, sub_self, zero_mul, intervalIntegral.integral_zero, mul_zero, add_zero]
  rw [intervalIntegral.integral_const_mul, integral_kernel_eq_two]
  ring

/-- Graph node GT-CT-AB3: the M1 expression at the
vertex is 2q(0), the value required for the one-sided derivative. -/
theorem gtCtAb3_M1_zero (q : ℝ → ℝ) : abelM1 q 0 = 2 * q 0 := by
  simpa only [abelM1, zero_mul] using gtCtAb3_M1_const (q 0) 0

end CriticalCollapse.Ab3H

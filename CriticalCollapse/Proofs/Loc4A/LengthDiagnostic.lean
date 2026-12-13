module

public import CriticalCollapse.Proofs.Ab3H.LengthDiagnostic

/-!
# FL-AB: the unrestricted-length norm clause is false

Source: FL-AB's CONSTANT_SCOPE in,.
The stated constant C_k depends only on k, with no upper bound on the interval
length. The landed AB3 diagnostic supplies smooth translated exponentials;
their every derivative has sup norm at most one, while the inverse's first
derivative grows at least as half the square root of the interval length.
 corrects GT-CT-AB3 only; there is no corresponding FL-AB amendment.
-/

@[expose] public section

namespace CriticalCollapse.Flat

open Real Set CriticalCollapse.Abel YClass CriticalCollapse.Ab3H CriticalCollapse.Centre

/-- Graph node FL-AB diagnostic: every iterated
derivative of the smooth exponential test datum equals that same datum. -/
theorem flAb_lengthData_iterated (R : ℝ) (j : ℕ) :
    iteratedDeriv j (lengthData R) = lengthData R := by
  induction j with
  | zero => exact iteratedDeriv_zero
  | succ j ih =>
    rw [iteratedDeriv_succ', funext (fun t => (lengthData_deriv R t).deriv)]
    exact ih

/-- Graph node FL-AB diagnostic: the C^k norm
of exp(t-R) on [0,R] is bounded by one at every finite order k. -/
theorem flAb_lengthData_ckNorm {R : ℝ} (hR : 0 < R) (k : ℕ) :
    ckNorm k R (lengthData R) ≤ 1 := by
  apply ckNorm_le (by norm_num)
  intro j _ t ht
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hR)
    (lengthData_smooth R j).contDiffAt ht, flAb_lengthData_iterated]
  simpa only [abs_of_pos (lengthData_bounds ht).1] using (lengthData_bounds ht).2

/-- Graph node FL-AB, source obstruction:
for every k>=3 there is no constant depending only on k giving the asserted
C^k to C^(k-1) bound on all positive interval lengths. This negates the
unamended node contract, using smooth data and the genuine endpoint derivative. -/
theorem flAb_no_uniform_length_bound (k : ℕ) (hk : 3 ≤ k) :
    ¬ ∃ C : ℝ, ∀ ℓ : ℝ, 0 < ℓ → ∀ f : ℝ → ℝ,
      ContDiffOn ℝ k f (Icc 0 ℓ) →
      ContDiffOn ℝ (k - 1 : ℕ) (abelInverse ℓ f) (Icc 0 ℓ) ∧
        ckNorm (k - 1) ℓ (abelInverse ℓ f) ≤ C * ckNorm k ℓ f := by
  rintro ⟨C, hC⟩
  let A : ℝ := max C 0
  have hA : 0 ≤ A := le_max_right _ _
  let R : ℝ := (2 * A + 2) ^ 2
  have hR1 : 1 ≤ R := by dsimp [R]; nlinarith
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  obtain ⟨hF, hN⟩ := hC R hR (lengthData R) (lengthData_smooth R k).contDiffOn
  have hupper : ckNorm (k - 1) R (abelInverse R (lengthData R)) ≤ A := by
    calc
      ckNorm (k - 1) R (abelInverse R (lengthData R)) ≤
          C * ckNorm k R (lengthData R) := hN
      _ ≤ A * ckNorm k R (lengthData R) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) ckNorm_nonneg
      _ ≤ A * 1 := mul_le_mul_of_nonneg_left (flAb_lengthData_ckNorm hR k) hA
      _ = A := mul_one A
  have hnorm := abs_le_ckNorm (j := 1) hF (by omega)
    (show R ∈ Icc 0 R from ⟨hR.le, le_rfl⟩)
  have hα : (1 / 2 : ℝ) < 3 / 4 ∧ (3 / 4 : ℝ) < 1 := by norm_num
  rw [iteratedDerivWithin_one, lengthData_inverse_deriv hα hR] at hnorm
  have hlower := lengthData_M1_lower hα hR1
  have hp : R ^ (1 / 2 : ℝ) = 2 * A + 2 := by
    rw [← Real.sqrt_eq_rpow, show R = (2 * A + 2) ^ 2 from rfl,
      Real.sqrt_sq (by positivity)]
  rw [hp] at hlower
  have habs := le_abs_self (abelM1 (lengthData R) R)
  linarith

end CriticalCollapse.Flat

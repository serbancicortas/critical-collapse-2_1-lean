module

public import CriticalCollapse.Proofs.GarfEight.Chart

@[expose] public section

namespace CriticalCollapse.RiiOwnerC

open Set GarfEight

/-- Analytic helper for #dV3-lapse-cancellation (arXiv v1 L.1864–1869):
at the comparison curve, differentiate at fixed u before evaluation. The
Garfinkle logarithmic lapse and scalar terms cancel exactly for either c sign. -/
theorem lapseThirdCancellation_fixed_u (c : ℝ) (n : ℕ) (hn : 4 ≤ n)
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n))
    {u V : ℝ} (hu : u < 0) (hV : V < 0) :
    iteratedDerivWithin 3 (fun W => Real.log (chartLapse c n u W)) (Iio 0) V +
      2 * c * iteratedDerivWithin 3 (chartPhi c n u) (Iio 0) V = 0 := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  apply garfEight_chartThirdCancellation c n (by linarith) _ hu hV
  rw [hcn]
  field_simp

/-- Analytic helper for #dV3-lapse-cancellation (arXiv v1 L.1864–1871):
the singular summands disappear before estimating the two admissible errors.
The resulting constant is the sum of their constants. -/
theorem lapseThirdCancellation_error_bound (c : ℝ) (n : ℕ) (hn : 4 ≤ n)
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n))
    {u V L B eL eB CL CB T : ℝ} (hu : u < 0) (hV : V < 0)
    (hL : L = iteratedDerivWithin 3 (fun W => Real.log (chartLapse c n u W))
      (Iio 0) V + eL)
    (hB : B = 2 * c * iteratedDerivWithin 3 (chartPhi c n u) (Iio 0) V + eB)
    (heL : |eL| ≤ CL * T) (heB : |eB| ≤ CB * T) :
    L + B = eL + eB ∧ |L + B| ≤ (CL + CB) * T := by
  have hc := lapseThirdCancellation_fixed_u c n hn hcn hu hV
  have he : L + B = eL + eB := by linarith
  refine ⟨he, ?_⟩
  rw [he]
  calc |eL + eB| ≤ |eL| + |eB| := abs_add_le _ _
    _ ≤ CL * T + CB * T := add_le_add heL heB
    _ = (CL + CB) * T := by ring

/-- Analytic helper for #dV3-lapse-cancellation (arXiv v1 L.1864):
the exact borderline exponent is negative nine over twenty-three at n=4. -/
theorem lapseThirdCancellation_exponent_four :
    (4 : ℝ) - 3 - 2 * 4 ^ 2 / (6 * 4 - 1) = -9 / 23 := by norm_num

/-- Analytic helper for #dV3-lapse-cancellation (arXiv v1 L.1864):
the same comparison-curve exponent is strictly positive for every n≥5. -/
theorem lapseThirdCancellation_exponent_positive {n : ℕ} (hn : 5 ≤ n) :
    0 < (n : ℝ) - 3 - 2 * (n : ℝ) ^ 2 / (6 * n - 1) := by
  have hnR : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < 6 * (n : ℝ) - 1 := by linarith
  rw [sub_pos, div_lt_iff₀ hd]
  nlinarith [sq_nonneg ((n : ℝ) - 5)]

end CriticalCollapse.RiiOwnerC

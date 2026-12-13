module

public import CriticalCollapse.Proofs.BpChainB.Smallness

@[expose] public section
namespace CriticalCollapse.BpChainC
open Set

/-- BP-PERT#improve-A3: the corrected
cross-term powers are controlled by the first S7 inequality. This numerical
lemma does not assume the energy estimate it is intended to close. -/
theorem bpPert_improveA3_coefficient {p : ℕ} (hp : 2 ≤ p) {v C : ℝ}
    (hv : v ∈ Icc (0 : ℝ) 1) (hC : 0 ≤ C) (hS7 : C * v ^ (1 / 6 : ℝ) ≤ 1) :
    2 * C * v ^ (1 / 2 : ℝ) + 2 / (2 * p + 1 : ℝ) +
      8 * v ^ (1 / 4 : ℝ) / (2 * p + 5 / 4 : ℝ) +
      8 * v ^ (1 / 2 : ℝ) / (2 * p + 3 / 2 : ℝ) ≤ 10 := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hhalf := Real.rpow_le_rpow_of_exponent_ge' hv.1 hv.2
    (by norm_num : (0 : ℝ) ≤ 1 / 6) (by norm_num : (1 / 6 : ℝ) ≤ 1 / 2)
  have hChalf := (mul_le_mul_of_nonneg_left hhalf hC).trans hS7
  have hquart := Real.rpow_le_one hv.1 hv.2 (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hhalf1 := Real.rpow_le_one hv.1 hv.2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have h1 : 2 / (2 * p + 1 : ℝ) ≤ 1 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * p + 1)).mpr
    linarith
  have h2 : 8 * v ^ (1 / 4 : ℝ) / (2 * p + 5 / 4 : ℝ) ≤ 2 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * p + 5 / 4)).mpr
    linarith
  have h3 : 8 * v ^ (1 / 2 : ℝ) / (2 * p + 3 / 2 : ℝ) ≤ 2 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * p + 3 / 2)).mpr
    linarith
  linarith

/-- BP-PERT#improve-A3, B4 absorption:
the factor exp(2) belongs to C, and S7 absorbs exactly the extra v^(1/6). -/
theorem bpPert_improveA3_B4_absorb {p : ℕ} (hp : 2 ≤ p) {lam v b C : ℝ}
    (hv : 0 ≤ v) (hS7 : C * v ^ (1 / 6 : ℝ) ≤ 1) :
    C * lam^2 * v ^ (2 * p + 3 / 2 : ℝ) * Real.exp (2 * b) ≤
      lam^2 * v ^ (2 * p + 4 / 3 : ℝ) * Real.exp (2 * b) := by
  by_cases hv0 : v = 0
  · subst v
    have hp1 : (2 * p + 3 / 2 : ℝ) ≠ 0 := by positivity
    have hp2 : (2 * p + 4 / 3 : ℝ) ≠ 0 := by positivity
    simp only [Real.zero_rpow hp1, Real.zero_rpow hp2, mul_zero, zero_mul, le_refl]
  · have hvpos : 0 < v := lt_of_le_of_ne hv (Ne.symm hv0)
    have hpow : v ^ (2 * p + 3 / 2 : ℝ) =
        v ^ (2 * p + 4 / 3 : ℝ) * v ^ (1 / 6 : ℝ) := by
      rw [← Real.rpow_add hvpos]
      congr 1
      ring
    have h := mul_le_mul_of_nonneg_right hS7
      (show 0 ≤ lam^2 * v ^ (2 * p + 4 / 3 : ℝ) * Real.exp (2 * b) by positivity)
    rw [hpow]
    nlinarith only [h]

/-- BP-PERT#improve-A0-A2-A1, S6 absorption:
the second coefficient is 32 a0, with no factor L. -/
theorem bpPert_improveA1_absorb {p : ℕ} {v L A U epsPrime : ℝ}
    (hv : 0 < v) (hA : 0 ≤ A) (heps : epsPrime ≤ 1)
    (hS6 : 20 * L * A * U * v ^ (3 / 4 : ℝ) +
      32 * A * v ^ (1 / 12 - 1 / (10 * p) : ℝ) ≤ 1) :
    20 * L * A * U * v +
      32 * A * epsPrime * v ^ (1 / 3 - 1 / (10 * p) : ℝ) ≤ v ^ (1 / 4 : ℝ) := by
  have hfirst : v = v ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add hv]
    norm_num
  have hsecond : v ^ (1 / 3 - 1 / (10 * p) : ℝ) =
      v ^ (1 / 12 - 1 / (10 * p) : ℝ) * v ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add hv]
    congr 1
    ring
  have h := mul_le_mul_of_nonneg_right hS6 (Real.rpow_nonneg hv.le (1 / 4))
  have he := mul_le_mul_of_nonneg_right heps
    (show 0 ≤ 32 * A * v ^ (1 / 12 - 1 / (10 * p) : ℝ) * v ^ (1 / 4 : ℝ) by positivity)
  rw [hsecond]
  calc
    _ ≤ 20 * L * A * U * v + 32 * A *
        (v ^ (1 / 12 - 1 / (10 * p) : ℝ) * v ^ (1 / 4 : ℝ)) := by nlinarith only [he]
    _ = (20 * L * A * U * v ^ (3 / 4 : ℝ) +
        32 * A * v ^ (1 / 12 - 1 / (10 * p) : ℝ)) * v ^ (1 / 4 : ℝ) := by
      conv_lhs => lhs; rw [hfirst]
      ring
    _ ≤ _ := by simpa only [one_mul] using h

end CriticalCollapse.BpChainC

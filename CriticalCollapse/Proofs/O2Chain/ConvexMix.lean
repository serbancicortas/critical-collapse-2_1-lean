module

public import CriticalCollapse.Proofs.O2Chain.Averaging

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set

/-- Graph node O2-A3, convex-combination step (RR-O2 §6.2, L.307–315):
the logarithm of the ratio of two positive sums is controlled by the weighted
logarithmic errors of their two summands. Either summand may vanish, so this
also applies at the terminal boundary where the integral summand is zero. -/
theorem o2A3_convexLogBound (A B f g S : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : 0 < A + B) (hS : 0 ≤ S)
    (hf : |f| ≤ S) (hg : |g| ≤ S) :
    |Real.log ((A * Real.exp f + B * Real.exp g) / (A + B))| ≤
      Real.exp (2 * S) * (A / (A + B) * |f| + B / (A + B) * |g|) := by
  have hlo : Real.exp (-S) ≤ (A * Real.exp f + B * Real.exp g) / (A + B) := by
    apply (le_div_iff₀ hAB).mpr
    have h1 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (abs_le.mp hf).1) hA
    have h2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (abs_le.mp hg).1) hB
    nlinarith only [h1, h2]
  have hhi : (A * Real.exp f + B * Real.exp g) / (A + B) ≤ Real.exp S := by
    apply (div_le_iff₀ hAB).mpr
    have h1 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (abs_le.mp hf).2) hA
    have h2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (abs_le.mp hg).2) hB
    nlinarith only [h1, h2]
  have hlog := o2M2_logDifference
    ((A * Real.exp f + B * Real.exp g) / (A + B)) S hS ⟨hlo, hhi⟩
  have hdiff : |(A * Real.exp f + B * Real.exp g) / (A + B) - 1| ≤
      Real.exp S * (A / (A + B) * |f| + B / (A + B) * |g|) := by
    have heq : (A * Real.exp f + B * Real.exp g) / (A + B) - 1 =
        (A * (Real.exp f - 1) + B * (Real.exp g - 1)) / (A + B) := by
      field_simp
      <;> ring
    rw [heq, abs_div, abs_of_pos hAB]
    calc
      _ ≤ (|A * (Real.exp f - 1)| + |B * (Real.exp g - 1)|) / (A + B) :=
        div_le_div_of_nonneg_right (abs_add_le _ _) hAB.le
      _ = (A * |Real.exp f - 1| + B * |Real.exp g - 1|) / (A + B) := by
        rw [abs_mul, abs_mul, abs_of_nonneg hA, abs_of_nonneg hB]
      _ ≤ (A * (Real.exp S * |f|) + B * (Real.exp S * |g|)) / (A + B) := by
        gcongr
        · exact o2M2_expDifference f S hS hf
        · exact o2M2_expDifference g S hS hg
      _ = _ := by ring
  calc
    _ ≤ Real.exp S * |(A * Real.exp f + B * Real.exp g) / (A + B) - 1| := hlog
    _ ≤ Real.exp S *
        (Real.exp S * (A / (A + B) * |f| + B / (A + B) * |g|)) := by gcongr
    _ = _ := by rw [← mul_assoc, ← Real.exp_add, show S + S = 2 * S by ring]

/-- Graph node O2-A3, B3 improvement assembly (RR-O2 §6.2, L.307–315):
the geometric suppression of the A-term's large chart logarithm leaves a
uniform logarithmic error for the reciprocal-lapse sum. -/
theorem o2A3_convexLogImprovement (A B f g S L E : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : 0 < A + B) (hS : 0 ≤ S)
    (hfS : |f| ≤ S) (hgS : |g| ≤ S)
    (hf : |f| ≤ L + E) (hg : |g| ≤ E) (hL : A / (A + B) * L ≤ E) :
    |Real.log ((A * Real.exp f + B * Real.exp g) / (A + B))| ≤
      2 * Real.exp (2 * S) * E := by
  have hsum : A / (A + B) + B / (A + B) = 1 := by field_simp
  have hwa : 0 ≤ A / (A + B) := div_nonneg hA hAB.le
  have hwb : 0 ≤ B / (A + B) := div_nonneg hB hAB.le
  have hweighted : A / (A + B) * |f| + B / (A + B) * |g| ≤ 2 * E := by
    calc
      _ ≤ A / (A + B) * (L + E) + B / (A + B) * E :=
        add_le_add (mul_le_mul_of_nonneg_left hf hwa) (mul_le_mul_of_nonneg_left hg hwb)
      _ = A / (A + B) * L + (A / (A + B) + B / (A + B)) * E := by ring
      _ = A / (A + B) * L + E := by rw [hsum, one_mul]
      _ ≤ _ := by linarith
  calc
    _ ≤ Real.exp (2 * S) * (A / (A + B) * |f| + B / (A + B) * |g|) :=
      o2A3_convexLogBound A B f g S hA hB hAB hS hfS hgS
    _ ≤ Real.exp (2 * S) * (2 * E) := by gcongr
    _ = _ := by ring

end CriticalCollapse.O2Chain

module

public import CriticalCollapse.Proofs.Elem.BN01
public import CriticalCollapse.Proofs.Abel2.BdMon
public import CriticalCollapse.Proofs.BdSmall2.BdSmall
public import Mathlib.Tactic

@[expose] public section

namespace CriticalCollapse.BdFam

open Real

/-- Graph node BD-V (P65-BONDI-DIFFS section 2.0): the cutoff has modulus
strictly between zero and one. -/
theorem cutoff_bounds {eps : ℝ} (heps : 0 < eps) :
    0 < |Elem.uEps eps| ∧ |Elem.uEps eps| < 1 := by
  rw [Elem.abs_uEps]
  exact ⟨Real.rpow_pos_of_pos (by norm_num) _,
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr (one_div_pos.mpr heps))⟩

/-- Graph node BD-V (P65-BONDI-DIFFS L.81–86): the four powers of the
strip width. The named hypotheses are precisely the consumed upper-bound
projections of the parameter and coordinate comparability predecessors.
`a` denotes the source parameter `c²`. -/
theorem bdV_of_inputs {n : ℕ} (hn : 4 ≤ n) {eps a V Vtilde KV kappa : ℝ}
    (heps : 0 < eps) (heps16 : eps ≤ 1 / 16)
    (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hParameterComparabilities :
      |V| ≤ KV * |Elem.uEps eps| ^ ((a * (1 - eps) ^ 2 + 2) / (2 * n)))
    (hTildeVComparability : |Vtilde| ≤ kappa * |V|) :
    |V| ≤ KV * |Elem.uEps eps| ^ (1 / (n : ℝ)) ∧
    |V| ^ n ≤ 2 * KV ^ n * |Elem.uEps eps| ^ ((a + 2) / 2) ∧
    |V| ^ (2 * n) ≤ 4 * KV ^ (2 * n) * |Elem.uEps eps| ^ (a + 2) ∧
    |Vtilde| ≤ kappa * |V| := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨hT, hT1⟩ := cutoff_bounds heps
  have hKV : 0 ≤ KV := by
    have hpow := Real.rpow_pos_of_pos hT
      ((a * (1 - eps) ^ 2 + 2) / (2 * n))
    nlinarith [abs_nonneg V]
  have hd : a - a * (1 - eps) ^ 2 ≤ 2 * eps := by
    have he1 : eps ≤ 1 := by linarith
    nlinarith [sq_nonneg (1 - eps), sq_nonneg eps,
      mul_nonneg (sub_nonneg.mpr ha1) (mul_nonneg heps.le (by linarith : 0 ≤ 2 - eps))]
  have hhalf : |Elem.uEps eps| ^ ((a * (1 - eps) ^ 2 + 2) / 2) ≤
      2 * |Elem.uEps eps| ^ ((a + 2) / 2) := by
    calc
      _ ≤ |Elem.uEps eps| ^ ((a + 2) / 2 - eps) :=
        Real.rpow_le_rpow_of_exponent_ge hT hT1.le (by linarith)
      _ = 2 * |Elem.uEps eps| ^ ((a + 2) / 2) := by
        rw [sub_eq_add_neg, Real.rpow_add hT, Elem.bn01_abs_rpow (a := -eps)]
        have he : -(-eps / eps) = (1 : ℝ) := by field_simp
        rw [he]
        norm_num
        ring
  have hfull : |Elem.uEps eps| ^ (a * (1 - eps) ^ 2 + 2) ≤
      4 * |Elem.uEps eps| ^ (a + 2) := by
    calc
      _ ≤ |Elem.uEps eps| ^ (a + 2 + (-2 * eps)) :=
        Real.rpow_le_rpow_of_exponent_ge hT hT1.le (by linarith)
      _ = 4 * |Elem.uEps eps| ^ (a + 2) := by
        rw [Real.rpow_add hT, Elem.bn01_abs_rpow_neg_two_eps heps]
        ring
  refine ⟨?_, ?_, ?_, hTildeVComparability⟩
  · apply hParameterComparabilities.trans
    apply mul_le_mul_of_nonneg_left _ hKV
    apply Real.rpow_le_rpow_of_exponent_ge hT hT1.le
    apply (div_le_div_iff₀ hn0 (by positivity : 0 < 2 * (n : ℝ))).2
    nlinarith [mul_nonneg ha (sq_nonneg (1 - eps))]
  · have h := pow_le_pow_left₀ (abs_nonneg V) hParameterComparabilities n
    rw [mul_pow, ← Real.rpow_mul_natCast (le_of_lt hT)] at h
    have he : ((a * (1 - eps) ^ 2 + 2) / (2 * (n : ℝ))) * n =
        (a * (1 - eps) ^ 2 + 2) / 2 := by field_simp
    rw [he] at h
    calc
      _ ≤ KV ^ n * |Elem.uEps eps| ^ ((a * (1 - eps) ^ 2 + 2) / 2) := h
      _ ≤ KV ^ n * (2 * |Elem.uEps eps| ^ ((a + 2) / 2)) :=
        mul_le_mul_of_nonneg_left hhalf (pow_nonneg hKV _)
      _ = _ := by ring
  · have h := pow_le_pow_left₀ (abs_nonneg V) hParameterComparabilities (2 * n)
    rw [mul_pow, ← Real.rpow_mul_natCast (le_of_lt hT)] at h
    have he : ((a * (1 - eps) ^ 2 + 2) / (2 * (n : ℝ))) * (2 * n) =
        a * (1 - eps) ^ 2 + 2 := by field_simp
    simp only [Nat.cast_mul, Nat.cast_ofNat] at h
    rw [he] at h
    calc
      _ ≤ KV ^ (2 * n) * |Elem.uEps eps| ^ (a * (1 - eps) ^ 2 + 2) := h
      _ ≤ KV ^ (2 * n) * (4 * |Elem.uEps eps| ^ (a + 2)) :=
        mul_le_mul_of_nonneg_left hfull (pow_nonneg hKV _)
      _ = _ := by ring

end CriticalCollapse.BdFam

module

public import CriticalCollapse.Proofs.MiscBGB.MonomialBounds

@[expose] public section

namespace CriticalCollapse.MiscBGB

/-- S2-K20 strip width (BDFAM-CLOSE section 2.6): the complete BD-V
n-th power row yields the stronger width needed for sharp monomials.
No new parameter-comparison hypothesis is required. -/
theorem sharp_width_from_power {n : ℕ} (hn : 4 ≤ n) {T U V KV : ℝ}
    (hT : 0 ≤ T) (hU : 0 < U) (hTU : T ≤ U) (hKV : 0 ≤ KV)
    (hpower : |V| ^ n ≤ 2 * KV ^ n * T ^ (((1 - 1 / (2 * (n : ℝ))) + 2) / 2)) :
    |V| ≤ 2 * KV * U ^ (((1 - 1 / (2 * (n : ℝ))) + 2) / (2 * (n : ℝ))) := by
  let a : ℝ := 1 - 1 / (2 * (n : ℝ))
  let theta := (a + 2) / (2 * (n : ℝ))
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have ha : 0 < a + 2 := by
    have hf : 1 / (2 * (n : ℝ)) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    dsimp [a]
    linarith
  have hexp : theta * (n : ℝ) = (a + 2) / 2 := by dsimp [theta]; field_simp
  apply (pow_le_pow_iff_left₀ (abs_nonneg V) (by positivity : 0 ≤ 2 * KV * U ^ theta)
    (by omega : n ≠ 0)).mp
  have htwo : (2 : ℝ) ≤ 2 ^ n := by
    calc
      _ = (2 : ℝ) ^ 1 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  calc
    _ ≤ 2 * KV ^ n * T ^ ((a + 2) / 2) := hpower
    _ ≤ 2 * KV ^ n * U ^ ((a + 2) / 2) := by
      gcongr
    _ ≤ 2 ^ n * KV ^ n * U ^ ((a + 2) / 2) := by gcongr
    _ = (2 * KV * U ^ theta) ^ n := by
      rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast hU.le, hexp]

end CriticalCollapse.MiscBGB

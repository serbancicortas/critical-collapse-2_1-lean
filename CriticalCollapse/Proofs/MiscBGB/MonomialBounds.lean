module

public import CriticalCollapse.Proofs.MiscBGB.ExponentMargins

@[expose] public section

namespace CriticalCollapse.MiscBGB

/-- S2-K20 source conversion (BDFAM-CLOSE section 2.6): substitute the
strip-width comparison into a nonnegative outgoing-coordinate power. -/
theorem strip_monomial_bound {U v B a b theta k : ℝ}
    (hU : 0 < U) (hU1 : U ≤ 1) (hB : 0 ≤ B)
    (hv : |v| ≤ B * U ^ theta) (hb : 0 ≤ b) (hk : k ≤ a + theta * b) :
    U ^ a * |v| ^ b ≤ B ^ b * U ^ k := by
  calc
    _ ≤ U ^ a * (B * U ^ theta) ^ b := by gcongr
    _ = B ^ b * U ^ (a + theta * b) := by
      rw [Real.mul_rpow hB (Real.rpow_nonneg hU.le _), ← Real.rpow_mul hU.le,
        Real.rpow_add hU]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hU hU1 hk) (by positivity)

/-- S2-K20 uniform exponent inequalities (BDFAM-CLOSE section 2.6):
all eight width exponents, their signs, and the source c-squared range,
now expressed in the actual integer n rather than an auxiliary variable. -/
theorem strip_exponent_margins {n : ℕ} (hn : 4 ≤ n) :
    let a : ℝ := 1 - 1 / (2 * (n : ℝ))
    let theta := (a + 2) / (2 * (n : ℝ))
    7 / 8 ≤ a ∧ a ≤ 1 ∧ 0 < theta ∧
    0 ≤ (n : ℝ) - 2 - (n : ℝ) / (a + 2) ∧
    (69 / 64 : ℝ) ≤ ((n : ℝ) - 1) * theta ∧
    (23 / 32 : ℝ) ≤ ((n : ℝ) - 2) * theta ∧
    (23 / 64 : ℝ) ≤ ((n : ℝ) - 3) * theta ∧
    (161 / 64 : ℝ) ≤ (2 * (n : ℝ) - 1) * theta ∧
    (69 / 32 : ℝ) ≤ (2 * (n : ℝ) - 2) * theta ∧
    (115 / 64 : ℝ) ≤ (2 * (n : ℝ) - 3) * theta ∧
    (37 / 64 : ℝ) ≤ ((n : ℝ) - 1 - (n : ℝ) / (a + 2)) * theta ∧
    (7 / 32 : ℝ) ≤ ((n : ℝ) - 2 - (n : ℝ) / (a + 2)) * theta := by
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hnne : (n : ℝ) ≠ 0 := hn0.ne'
  have ht : 0 ≤ 1 / (n : ℝ) := by positivity
  have ht4 : 1 / (n : ℝ) ≤ 1 / 4 := by
    apply (div_le_div_iff₀ hn0 (by norm_num : (0 : ℝ) < 4)).2
    linarith
  have H := s2K20_monomialMargins ht ht4
  let a : ℝ := 1 - 1 / (2 * (n : ℝ))
  let theta := (a + 2) / (2 * (n : ℝ))
  have he : 1 - (1 / (n : ℝ)) / 2 = a := by dsimp [a]; field_simp <;> ring
  dsimp only at H
  rw [he] at H
  obtain ⟨ha, ha1, h1, h2, h3, h4, h5, h6, h7, h8⟩ := H
  have ha2 : 0 < a + 2 := by linarith
  have htheta : 0 < theta := by dsimp [theta]; positivity
  have heq (k : ℝ) : ((n : ℝ) - k) * theta = (1 - k / (n : ℝ)) * (a + 2) / 2 := by
    dsimp [theta]
    field_simp
    <;> ring
  have heq' (k : ℝ) : ((n : ℝ) - k - (n : ℝ) / (a + 2)) * theta =
      (1 - k / (n : ℝ)) * (a + 2) / 2 - 1 / 2 := by
    dsimp [theta]
    field_simp
    <;> ring
  have heq2 (k : ℝ) : (2 * (n : ℝ) - k) * theta = (2 - k / (n : ℝ)) * (a + 2) / 2 := by
    dsimp [theta]
    field_simp
    <;> ring
  have h7' : (37 / 64 : ℝ) ≤ ((n : ℝ) - 1 - (n : ℝ) / (a + 2)) * theta := by
    rw [heq']; simpa only [one_div] using h7
  have h8' : (7 / 32 : ℝ) ≤ ((n : ℝ) - 2 - (n : ℝ) / (a + 2)) * theta := by
    rw [heq']; simpa only [div_eq_mul_inv, mul_comm, mul_one] using h8
  refine ⟨ha, ha1, htheta, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h7', h8'⟩
  · nlinarith
  · rw [heq]; simpa only [one_div] using h1
  · rw [heq]; simpa only [div_eq_mul_inv, mul_comm, mul_one] using h2
  · rw [heq]; simpa only [div_eq_mul_inv, mul_comm, mul_one] using h3
  · rw [heq2]; simpa only [one_div] using h4
  · rw [heq2]; simpa only [div_eq_mul_inv, mul_comm, mul_one] using h5
  · rw [heq2]; simpa only [div_eq_mul_inv, mul_comm, mul_one] using h6

end CriticalCollapse.MiscBGB

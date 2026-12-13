module

public import CriticalCollapse.Proofs.SealP52.Monotonicity

@[expose] public section
namespace CriticalCollapse.SealP52

/-- Graph node P:main-proposition-auxiliary-exterior-region (L1837–1842):
all seventeen background estimate clauses survive replacement of C_H by max C_H 1.
The clauses are stated directly, including all mixed derivative bounds. -/
theorem backgroundBounds_max_one (k : ℕ) (C_H u c α κ : ℝ) (hCH : 0 < C_H)
    (Sminus : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ) :
    let lΩ : ℝ × ℝ → ℝ := fun q => Real.log (Ω2 q)
    (C_H⁻¹ * |Real.log (-u)| ≤ |φ (u, 0)| ∧ |φ (u, 0)| ≤ C_H * |Real.log (-u)| ∧
    C_H⁻¹ * |u|⁻¹ ≤ |partialU Sminus φ (u, 0)| ∧
    |partialU Sminus φ (u, 0)| ≤ C_H * |u|⁻¹ ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ k →
      |((partialV Sminus)^[j] φ) (u, 0)| ≤ C_H * |u| ^ ((j : ℝ) * (c ^ 2 + 1))) ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ k →
      |((partialV Sminus)^[j - 1] (partialU Sminus (partialV Sminus φ))) (u, 0)| ≤
        C_H * |u| ^ ((j : ℝ) * (c ^ 2 + 1) - 1)) ∧
    |r (u, 0) - -u / 2| ≤ C_H * |u| ^ (c ^ 2 + 2) ∧
    |partialU Sminus r (u, 0) + 1 / 2| ≤ C_H * |u| ^ (c ^ 2 + 1) ∧
    |partialV Sminus r (u, 0) - κ / 2 * |u| ^ (c ^ 2 + 2)| ≤
      C_H * (|κ / 2 * |u| ^ (c ^ 2 + 2)| * |u| ^ (2 - α)) ∧
    (∀ i : ℕ, i ≤ k + 1 →
      |((partialV Sminus)^[i] r) (u, 0)| ≤ C_H * |u| ^ ((i : ℝ) * (c ^ 2 + 1) + 1)) ∧
    |partialU Sminus r (u, 0)| ≤ C_H ∧
    (∀ i : ℕ, 1 ≤ i → i ≤ k + 1 →
      |((partialV Sminus)^[i - 1] (partialU Sminus (partialV Sminus r))) (u, 0)| ≤
        C_H * |u| ^ ((i : ℝ) * (c ^ 2 + 1))) ∧
    C_H⁻¹ * |u| ^ (c ^ 2) ≤ Ω2 (u, 0) ∧ Ω2 (u, 0) ≤ C_H * |u| ^ (c ^ 2) ∧
    |partialU Sminus Ω2 (u, 0)| ≤ C_H * |u| ^ (c ^ 2 - 1) ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ k →
      |((partialV Sminus)^[j] lΩ) (u, 0)| ≤ C_H * |u| ^ ((j : ℝ) * (c ^ 2 + 1))) ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ k →
      |((partialV Sminus)^[j - 1] (partialU Sminus (partialV Sminus lΩ))) (u, 0)| ≤
        C_H * |u| ^ ((j : ℝ) * (c ^ 2 + 1) - 1))) →
    ((max C_H 1)⁻¹ * |Real.log (-u)| ≤ |φ (u, 0)| ∧ |φ (u, 0)| ≤ (max C_H 1) * |Real.log (-u)| ∧
    (max C_H 1)⁻¹ * |u|⁻¹ ≤ |partialU Sminus φ (u, 0)| ∧
    |partialU Sminus φ (u, 0)| ≤ (max C_H 1) * |u|⁻¹ ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ k →
      |((partialV Sminus)^[j] φ) (u, 0)| ≤ (max C_H 1) * |u| ^ ((j : ℝ) * (c ^ 2 + 1))) ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ k →
      |((partialV Sminus)^[j - 1] (partialU Sminus (partialV Sminus φ))) (u, 0)| ≤
        (max C_H 1) * |u| ^ ((j : ℝ) * (c ^ 2 + 1) - 1)) ∧
    |r (u, 0) - -u / 2| ≤ (max C_H 1) * |u| ^ (c ^ 2 + 2) ∧
    |partialU Sminus r (u, 0) + 1 / 2| ≤ (max C_H 1) * |u| ^ (c ^ 2 + 1) ∧
    |partialV Sminus r (u, 0) - κ / 2 * |u| ^ (c ^ 2 + 2)| ≤
      (max C_H 1) * (|κ / 2 * |u| ^ (c ^ 2 + 2)| * |u| ^ (2 - α)) ∧
    (∀ i : ℕ, i ≤ k + 1 →
      |((partialV Sminus)^[i] r) (u, 0)| ≤ (max C_H 1) * |u| ^ ((i : ℝ) * (c ^ 2 + 1) + 1)) ∧
    |partialU Sminus r (u, 0)| ≤ (max C_H 1) ∧
    (∀ i : ℕ, 1 ≤ i → i ≤ k + 1 →
      |((partialV Sminus)^[i - 1] (partialU Sminus (partialV Sminus r))) (u, 0)| ≤
        (max C_H 1) * |u| ^ ((i : ℝ) * (c ^ 2 + 1))) ∧
    (max C_H 1)⁻¹ * |u| ^ (c ^ 2) ≤ Ω2 (u, 0) ∧ Ω2 (u, 0) ≤ (max C_H 1) * |u| ^ (c ^ 2) ∧
    |partialU Sminus Ω2 (u, 0)| ≤ (max C_H 1) * |u| ^ (c ^ 2 - 1) ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ k →
      |((partialV Sminus)^[j] lΩ) (u, 0)| ≤ (max C_H 1) * |u| ^ ((j : ℝ) * (c ^ 2 + 1))) ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ k →
      |((partialV Sminus)^[j - 1] (partialU Sminus (partialV Sminus lΩ))) (u, 0)| ≤
        (max C_H 1) * |u| ^ ((j : ℝ) * (c ^ 2 + 1) - 1))) := by
  dsimp only
  intro h
  rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17⟩
  refine ⟨lowerBound_max_one hCH (abs_nonneg _) h1,
    upperBound_max_one (abs_nonneg _) h2,
    lowerBound_max_one hCH (by positivity) h3,
    upperBound_max_one (by positivity) h4, ?_, ?_,
    upperBound_max_one (by positivity) h7,
    upperBound_max_one (by positivity) h8,
    upperBound_max_one (by positivity) h9, ?_,
    h11.trans (le_max_left _ _), ?_,
    lowerBound_max_one hCH (by positivity) h13,
    upperBound_max_one (by positivity) h14,
    upperBound_max_one (by positivity) h15, ?_, ?_⟩
  · intro j hj hjk
    exact upperBound_max_one (by positivity) (h5 j hj hjk)
  · intro j hj hjk
    exact upperBound_max_one (by positivity) (h6 j hj hjk)
  · intro i hi
    exact upperBound_max_one (by positivity) (h10 i hi)
  · intro i hi hik
    exact upperBound_max_one (by positivity) (h12 i hi hik)
  · intro j hj hjk
    exact upperBound_max_one (by positivity) (h16 j hj hjk)
  · intro j hj hjk
    exact upperBound_max_one (by positivity) (h17 j hj hjk)

end CriticalCollapse.SealP52

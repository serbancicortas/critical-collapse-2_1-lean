module

public import CriticalCollapse.Proofs.Riia291.Exponents
public import CriticalCollapse.Proofs.Riia291.Smallness

@[expose] public section

namespace CriticalCollapse.Riia291

/-- Graph node P:main-proposition-region-ii#choice-delta1 (arXiv v1 L.1713):
absorption of the boundary power and every displayed bulk power. This numerical
intermediate chooses its cutoff before either sign of c, the point, or the energy. -/
theorem choiceDelta1_absorb (n : ℕ) (hn : 4 ≤ n) (C : ℝ) (hC : 0 < C) :
    ∃ U > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ x E : ℝ, 0 < x → x ≤ U →
      E ≤ C * (x ^ (2 + (4 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2)) +
        x ^ ((delta1 n + delta2 n + c ^ 2 + 5 - alphaC c) / 2) +
        x ^ ((delta1 n + delta2 n + c ^ 2 + 1 + alphaC c) / 2) +
        x ^ (delta1 n / 2 + 1 + (4 * (n : ℝ) - 1) / (8 * (n : ℝ) ^ 2)) +
        x ^ (delta1 n + c ^ 2 + 1) +
        x ^ ((delta1 n + 3 * c ^ 2 + alphaC c + 1) / 2) +
        x ^ ((delta1 n + delta2 n + c ^ 2 + 5 - alphaC c) / 2) +
        x ^ ((delta1 n + 4 + 2 * c ^ 2 - alphaC c) / 2)) →
      E ≤ (1 / 2) * x ^ (delta1 n) := by
  let q : ℝ := (2 * (n : ℝ) - 1) / (2 * n)
  let c₀ := Real.sqrt q
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 ≤ q := by
    dsimp [q]
    exact div_nonneg (by linarith) (by positivity)
  have hc₀ : c₀ ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) := Real.sq_sqrt hq
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := improveA1DV_energy_exponent_margins hn hc₀
  have hb := (choiceDelta_parameters hn hc₀).2.2.2.1
  let powers : List ℝ := [
    2 + (4 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2),
    (delta1 n + delta2 n + c₀ ^ 2 + 5 - alphaC c₀) / 2,
    (delta1 n + delta2 n + c₀ ^ 2 + 1 + alphaC c₀) / 2,
    delta1 n / 2 + 1 + (4 * (n : ℝ) - 1) / (8 * (n : ℝ) ^ 2),
    delta1 n + c₀ ^ 2 + 1,
    (delta1 n + 3 * c₀ ^ 2 + alphaC c₀ + 1) / 2,
    (delta1 n + delta2 n + c₀ ^ 2 + 5 - alphaC c₀) / 2,
    (delta1 n + 4 + 2 * c₀ ^ 2 - alphaC c₀) / 2]
  have hm : ∀ b ∈ powers, delta1 n < b := by
    intro b hb'
    simp only [powers, List.mem_cons, List.not_mem_nil, or_false] at hb'
    rcases hb' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hb
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact h7
  obtain ⟨U, hU, H⟩ := power_sum_absorb (delta1 n) C (1 / 2) hC (by norm_num) powers hm
  refine ⟨U, hU, ?_⟩
  intro c hc x E hx hxU hE
  have heq : c ^ 2 = c₀ ^ 2 := hc.trans hc₀.symm
  have hα : alphaC c = alphaC c₀ := by unfold alphaC; rw [heq]
  exact hE.trans (by simpa [powers, heq, hα, add_assoc] using H x hx hxU)

/-- Graph node P:main-proposition-region-ii#choice-delta2 (arXiv v1 L.1736):
absorption of the boundary power and every displayed bulk power. This numerical
intermediate chooses its cutoff before either sign of c, the point, or the energy. -/
theorem choiceDelta2_absorb (n : ℕ) (hn : 4 ≤ n) (C : ℝ) (hC : 0 < C) :
    ∃ U > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ x E : ℝ, 0 < x → x ≤ U →
      E ≤ C * (x ^ ((5 * (n : ℝ) - 1) / (2 * (n : ℝ) ^ 2)) +
        x ^ ((delta1 n + delta2 n + c ^ 2 + 1 - alphaC c) / 2) +
        x ^ (delta2 n / 2 + c ^ 2 + 2 - alphaC c) +
        x ^ (delta2 n / 2 + 2 * c ^ 2 + 1) +
        x ^ ((delta1 n + delta2 n + 3 * c ^ 2 + 3 - alphaC c) / 2) +
        x ^ (delta2 n + 3 - alphaC c + c ^ 2) +
        x ^ ((delta2 n + 3 * c ^ 2 + 5 - 2 * alphaC c) / 2)) →
      E ≤ (1 / 2) * x ^ (delta2 n) := by
  let q : ℝ := (2 * (n : ℝ) - 1) / (2 * n)
  let c₀ := Real.sqrt q
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 ≤ q := by
    dsimp [q]
    exact div_nonneg (by linarith) (by positivity)
  have hc₀ : c₀ ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) := Real.sq_sqrt hq
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := improveA2Du_energy_exponent_margins hn hc₀
  have hb := (choiceDelta_parameters hn hc₀).2.2.2.2
  let powers : List ℝ := [
    (5 * (n : ℝ) - 1) / (2 * (n : ℝ) ^ 2),
    (delta1 n + delta2 n + c₀ ^ 2 + 1 - alphaC c₀) / 2,
    delta2 n / 2 + c₀ ^ 2 + 2 - alphaC c₀,
    delta2 n / 2 + 2 * c₀ ^ 2 + 1,
    (delta1 n + delta2 n + 3 * c₀ ^ 2 + 3 - alphaC c₀) / 2,
    delta2 n + 3 - alphaC c₀ + c₀ ^ 2,
    (delta2 n + 3 * c₀ ^ 2 + 5 - 2 * alphaC c₀) / 2]
  have hm : ∀ b ∈ powers, delta2 n < b := by
    intro b hb'
    simp only [powers, List.mem_cons, List.not_mem_nil, or_false] at hb'
    rcases hb' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hb
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
  obtain ⟨U, hU, H⟩ := power_sum_absorb (delta2 n) C (1 / 2) hC (by norm_num) powers hm
  refine ⟨U, hU, ?_⟩
  intro c hc x E hx hxU hE
  have heq : c ^ 2 = c₀ ^ 2 := hc.trans hc₀.symm
  have hα : alphaC c = alphaC c₀ := by unfold alphaC; rw [heq]
  exact hE.trans (by simpa [powers, heq, hα, add_assoc] using H x hx hxU)

end CriticalCollapse.Riia291

module

public import Mathlib
public import CriticalCollapse.Proofs.Rii295.SourceCarriers

@[expose] public section

namespace CriticalCollapse.Riia291

/-- Source bootstrap exponent, arXiv v1 L.1713: δ₁ = 2+(4n−1)/(8n²). -/
noncomputable def delta1 (n : ℕ) : ℝ := 2 + (4 * (n : ℝ) - 1) / (8 * (n : ℝ) ^ 2)

/-- Source bootstrap exponent, arXiv v1 L.1736: δ₂ = (5n−1)/(4n²). -/
noncomputable def delta2 (n : ℕ) : ℝ := (5 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2)

/-- Graph nodes P:main-proposition-region-ii#choice-delta1 and #choice-delta2
(arXiv v1 L.1476–1482, L.1654, L.1677): exact parameter relations and the source
bootstrap margins, for either sign of c. -/
theorem choiceDelta_parameters {n : ℕ} (hn : 4 ≤ n) {c : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) :
    2 - alphaC c = (6 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2) ∧
    2 - alphaC c < delta1 n ∧ 0 < delta2 n ∧
    delta1 n < 2 + (4 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2) ∧
    delta2 n < (5 * (n : ℝ) - 1) / (2 * (n : ℝ) ^ 2) := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hnne : (n : ℝ) ≠ 0 := hn0.ne'
  have hα : 2 - alphaC c = (6 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2) := by
    unfold alphaC
    rw [hc]
    field_simp [hnne]
    ring
  have hd1 : 0 < (4 * (n : ℝ) - 1) / (8 * (n : ℝ) ^ 2) :=
    div_pos (by linarith) (by positivity)
  have hd2 : 0 < delta2 n := div_pos (by linarith) (by positivity)
  refine ⟨hα, ?_, hd2, ?_, ?_⟩
  · rw [hα]
    unfold delta1
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * (n : ℝ) ^ 2)).2
    field_simp
    nlinarith [sq_nonneg ((n : ℝ) - 1)]
  · unfold delta1
    have he : (4 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2) =
        2 * ((4 * (n : ℝ) - 1) / (8 * (n : ℝ) ^ 2)) := by ring
    linarith
  · unfold delta2 at *
    have he : (5 * (n : ℝ) - 1) / (2 * (n : ℝ) ^ 2) =
        2 * ((5 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2)) := by ring
    linarith

/-- Graph node P:main-proposition-region-ii#improve-A1-dV-energy
(arXiv v1 L.1691–1711): every one of the seven displayed bulk exponents strictly
exceeds the chosen δ₁. This is the exact arithmetic needed for bootstrap improvement. -/
theorem improveA1DV_energy_exponent_margins {n : ℕ} (hn : 4 ≤ n) {c : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) :
    delta1 n < (delta1 n + delta2 n + c ^ 2 + 5 - alphaC c) / 2 ∧
    delta1 n < (delta1 n + delta2 n + c ^ 2 + 1 + alphaC c) / 2 ∧
    delta1 n < delta1 n / 2 + 1 + (4 * (n : ℝ) - 1) / (8 * (n : ℝ) ^ 2) ∧
    delta1 n < delta1 n + c ^ 2 + 1 ∧
    delta1 n < (delta1 n + 3 * c ^ 2 + alphaC c + 1) / 2 ∧
    delta1 n < (delta1 n + delta2 n + c ^ 2 + 5 - alphaC c) / 2 ∧
    delta1 n < (delta1 n + 4 + 2 * c ^ 2 - alphaC c) / 2 := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hqlo : 7 / 8 ≤ c ^ 2 := by rw [hc, le_div_iff₀ (by positivity)]; linarith
  have hqhi : c ^ 2 < 1 := by rw [hc, div_lt_one (by positivity)]; linarith
  have hαlo : 3 / 2 < alphaC c := by unfold alphaC; nlinarith
  have hαhi : alphaC c < 2 := by unfold alphaC; nlinarith [sq_nonneg (c ^ 2 - 1)]
  have hd1lo : 2 < delta1 n := by
    unfold delta1
    exact lt_add_of_pos_right _ (div_pos (by linarith) (by positivity))
  have hd1hi : delta1 n < 9 / 4 := by
    unfold delta1
    have hf : (4 * (n : ℝ) - 1) / (8 * (n : ℝ) ^ 2) < 1 / 4 := by
      apply (div_lt_iff₀ (by positivity : (0 : ℝ) < 8 * (n : ℝ) ^ 2)).2
      nlinarith [sq_nonneg ((n : ℝ) - 1)]
    linarith
  have hd2 := (choiceDelta_parameters hn hc).2.2.1
  dsimp [delta1] at hd1lo ⊢
  change 0 < delta2 n at hd2
  dsimp [delta1] at hd1hi
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

/-- Graph node P:main-proposition-region-ii#improve-A2-du-energy
(arXiv v1 L.1716–1734): all six displayed bulk exponents strictly exceed δ₂. -/
theorem improveA2Du_energy_exponent_margins {n : ℕ} (hn : 4 ≤ n) {c : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) :
    delta2 n < (delta1 n + delta2 n + c ^ 2 + 1 - alphaC c) / 2 ∧
    delta2 n < delta2 n / 2 + c ^ 2 + 2 - alphaC c ∧
    delta2 n < delta2 n / 2 + 2 * c ^ 2 + 1 ∧
    delta2 n < (delta1 n + delta2 n + 3 * c ^ 2 + 3 - alphaC c) / 2 ∧
    delta2 n < delta2 n + 3 - alphaC c + c ^ 2 ∧
    delta2 n < (delta2 n + 3 * c ^ 2 + 5 - 2 * alphaC c) / 2 := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hqlo : 7 / 8 ≤ c ^ 2 := by rw [hc, le_div_iff₀ (by positivity)]; linarith
  have hqhi : c ^ 2 < 1 := by rw [hc, div_lt_one (by positivity)]; linarith
  have hαhi : alphaC c < 2 := by unfold alphaC; nlinarith [sq_nonneg (c ^ 2 - 1)]
  have hd1 : 2 < delta1 n := by
    unfold delta1
    exact lt_add_of_pos_right _ (div_pos (by linarith) (by positivity))
  have hd2 : delta2 n < 1 / 2 := by
    unfold delta2
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * (n : ℝ) ^ 2)).2
    nlinarith [sq_nonneg ((n : ℝ) - 2)]
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

end CriticalCollapse.Riia291

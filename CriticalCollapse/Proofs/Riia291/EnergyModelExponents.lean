module

public import CriticalCollapse.Proofs.Rii283.BulkPowers

@[expose] public section

namespace CriticalCollapse.Riia291

open Rii283.Bulk

/-- Graph nodes P:main-proposition-region-ii#improve-A1-dV-energy and
#improve-A2-du-energy (arXiv v1 L.1700–1734): the exact powers from the model
integrals in the Fa, approximate-scalar, and radius-error terms. -/
theorem energy_model_exponents {n : ℕ} (hn : 4 ≤ n) {c : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) :
    (2 - alphaC c) * (2 * (n : ℝ) - 1) = alphaC c + c ^ 2 ∧
    3 - (c ^ 2) ^ 2 = 2 + (4 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2) ∧
    (2 - 2 * alphaC c) + (2 - alphaC c) * (2 * (n : ℝ) - 1) + 1 =
      2 + (4 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2) ∧
    (2 * c ^ 2) + (2 - alphaC c) * (2 * (n : ℝ) - 1) + 1 =
      3 * c ^ 2 + alphaC c + 1 ∧
    (2 - alphaC c) + (c ^ 2 + 2 - 2 * alphaC c +
        (2 - alphaC c) * (2 * (n : ℝ) - 1)) = 2 * c ^ 2 + 4 - 2 * alphaC c ∧
    (2 - alphaC c) + (3 * c ^ 2 + (2 - alphaC c) * (2 * (n : ℝ) - 1)) =
      4 * c ^ 2 + 2 ∧
    (2 - alphaC c) + (c ^ 2 - 2 * alphaC c +
        (2 - alphaC c) * (4 * (n : ℝ) - 1) + 1) = 3 * c ^ 2 + 5 - 2 * alphaC c := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hnne : (n : ℝ) ≠ 0 := by linarith
  have hrel := (model_exponents hn hc).2.1
  have hα : alphaC c = c ^ 2 * (c ^ 2 + 1) := rfl
  have hbd : 3 - (c ^ 2) ^ 2 = 2 + (4 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2) := by
    rw [hc]
    field_simp [hnne]
    ring
  refine ⟨hrel, hbd, ?_, ?_, ?_, ?_, ?_⟩
  · nlinarith only [hrel, hα, hbd]
  · linarith only [hrel]
  · linarith only [hrel]
  · linarith only [hrel]
  · have hfirst := (model_exponents hn hc).1
    nlinarith only [hfirst]

/-- Graph node P:main-proposition-region-ii#choice-delta1
(arXiv v1 L.1702, L.1654): the displayed Fa bulk exponent is strictly below the
boundary exponent, while still being strictly above δ₁. This records the precise
reading of the source's assertion that the first term determines δ₁. -/
theorem choiceDelta1_fa_power_position {n : ℕ} (hn : 4 ≤ n) :
    let m : ℝ := (4 * (n : ℝ) - 1) / (8 * (n : ℝ) ^ 2)
    2 + m < (2 + m) / 2 + 1 + m ∧
    (2 + m) / 2 + 1 + m < 2 + (4 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2) := by
  intro m
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hm : 0 < m := div_pos (by linarith) (by positivity)
  have he : (4 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2) = 2 * m := by dsimp [m]; ring
  rw [he]
  constructor <;> linarith

end CriticalCollapse.Riia291

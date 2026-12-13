module

public import CriticalCollapse.Proofs.Mgi284.Algebra

@[expose] public section
namespace CriticalCollapse.Mgapp295
open Mgi284

/-- Graph node `MG-H2#h2bc`: the positive mass-gap
factor δ^(3/2) equals δ sqrt δ, identifying the two exact forms of eta. -/
theorem mgH2_eta_denominator {δ : ℝ} (hδ : 0 < δ) :
    δ ^ (3 / 2 : ℝ) = δ * Real.sqrt δ := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
    Real.rpow_add hδ,Real.rpow_one,← Real.sqrt_eq_rpow]

/-- Graph node `MG-H2#h2bc`: optimize the
positive Young parameter to recover the exact squared sum of the two norms. -/
theorem mgH2_young_optimize {S a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ ε : ℝ, 0 < ε → S ≤ (1 + ε) * a ^ 2 + (1 + 1 / ε) * b ^ 2) :
    S ≤ (a + b) ^ 2 := by
  rcases eq_or_lt_of_le ha with ha0 | ha0
  · have haz : a = 0 := ha0.symm
    subst a
    rcases eq_or_lt_of_le hb with hb0 | hb0
    · have hbz : b = 0 := hb0.symm
      subst b
      simpa using h 1 (by norm_num)
    · apply le_of_forall_pos_le_add
      intro e he
      have hh := h (b ^ 2 / e) (div_pos (sq_pos_of_pos hb0) he)
      have hid : (1 + b ^ 2 / e) * (0 : ℝ) ^ 2 + (1 + 1 / (b ^ 2 / e)) * b ^ 2 = (0 + b) ^ 2 + e := by
        field_simp
        ring
      exact hid ▸ hh
  · rcases eq_or_lt_of_le hb with hb0 | hb0
    · have hbz : b = 0 := hb0.symm
      subst b
      apply le_of_forall_pos_le_add
      intro e he
      have hh := h (e / a ^ 2) (div_pos he (sq_pos_of_pos ha0))
      have hid : (1 + e / a ^ 2) * a ^ 2 + (1 + 1 / (e / a ^ 2)) * (0 : ℝ) ^ 2 = (a + 0) ^ 2 + e := by
        field_simp
        ring
      exact hid ▸ hh
    · have hh := h (b / a) (div_pos hb0 ha0)
      have hid : (1 + b / a) * a ^ 2 + (1 + 1 / (b / a)) * b ^ 2 = (a + b) ^ 2 := by
        field_simp
        ring
      exact hid ▸ hh

end CriticalCollapse.Mgapp295

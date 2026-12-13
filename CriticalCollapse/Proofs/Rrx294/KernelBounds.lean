module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.Rrx294

/-- Graph node RR-64-B-W, Corollary W(a):
the kernel upper comparison implies the source global simplified weight. -/
theorem rr64bW_globalUpper {X Xp Y t C W : ℝ} (hX : 0 < X) (hXp : 0 ≤ Xp)
    (hXpX : Xp ≤ X) (hY : 0 ≤ Y) (ht : 0 < t) (hC : 0 ≤ C)
    (hW : W ≤ C * (Xp + Y) * Xp / ((X + Y) ^ 2 * t)) :
    W ≤ C * Xp / ((X + Y) * t) := by
  have hsum : 0 < X + Y := by linarith
  calc
    W ≤ C * (Xp + Y) * Xp / ((X + Y) ^ 2 * t) := hW
    _ ≤ C * (X + Y) * Xp / ((X + Y) ^ 2 * t) := by gcongr
    _ = _ := by field_simp

/-- Graph node RR-64-B-W, Corollary W(a):
in the X-prime-dominant region the proof gives two, hence the stated four. -/
theorem rr64bW_dominantUpper {X Xp Y t C W : ℝ} (hX : 0 < X) (hXp : 0 ≤ Xp)
    (hY : 0 ≤ Y) (hYX : Y ≤ Xp) (ht : 0 < t) (hC : 0 ≤ C)
    (hW : W ≤ C * (Xp + Y) * Xp / ((X + Y) ^ 2 * t)) :
    W ≤ 2 * C * Xp ^ 2 / (X ^ 2 * t) ∧
    W ≤ 4 * C * Xp ^ 2 / (X ^ 2 * t) := by
  have hsum : 0 < X + Y := by linarith
  have hnum : C * (Xp + Y) * Xp ≤ 2 * C * Xp ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg hC hXp) (sub_nonneg.mpr hYX)]
  have hden : X ^ 2 * t ≤ (X + Y) ^ 2 * t := by gcongr; linarith
  have hh : W ≤ 2 * C * Xp ^ 2 / (X ^ 2 * t) := by
    calc
      W ≤ C * (Xp + Y) * Xp / ((X + Y) ^ 2 * t) := hW
      _ ≤ 2 * C * Xp ^ 2 / ((X + Y) ^ 2 * t) :=
        div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  refine ⟨hh, hh.trans ?_⟩
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith [mul_nonneg hC (sq_nonneg Xp)]

end CriticalCollapse.Rrx294

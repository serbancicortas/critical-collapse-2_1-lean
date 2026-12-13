module

public import CriticalCollapse.Proofs.P5a288.Characteristic

@[expose] public section
namespace CriticalCollapse.SealP52

/-- Graph node P:main-proposition-auxiliary-exterior-region (L1837–1842):
enlarging the background coefficient preserves every upper bound. -/
theorem upperBound_max_one {C X Y : ℝ} (hX : 0 ≤ X) (h : Y ≤ C * X) :
    Y ≤ max C 1 * X :=
  h.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) hX)

/-- Graph node P:main-proposition-auxiliary-exterior-region (L1837–1842):
enlarging a positive background coefficient preserves every inverse lower bound. -/
theorem lowerBound_max_one {C X Y : ℝ} (hC : 0 < C) (hX : 0 ≤ X)
    (h : C⁻¹ * X ≤ Y) : (max C 1)⁻¹ * X ≤ Y := by
  have hi : (max C 1)⁻¹ ≤ C⁻¹ :=
    (inv_le_inv₀ (hC.trans_le (le_max_left C 1)) hC).mpr (le_max_left C 1)
  exact (mul_le_mul_of_nonneg_right hi hX).trans h

end CriticalCollapse.SealP52

module

public import Mathlib
public import CriticalCollapse.Section4.DvRA
public import CriticalCollapse.Section4.CoordV

@[expose] public section

namespace CriticalCollapse.ReadyC178

/-- Graph node `P:main-proposition-region-ii#dvr-a-definition` (arXiv v1 L.1463-1473,
`formula for dv r a`, `formula for dV r a`): for `v < 0` and `V = coordV n v = -|v|^{1/(2n)}`
(so `∂_V = 2n|V|^{2n-1} ∂_v`), the approximate derivative `(∂_v r)_a` is
`1/2 + (1/2) 4^{-2c²-1/2} (|Λ|/(c²+2)) |v|^{-c²} |u|^{c²+2}`, and
`(∂_V r)_a = 2n|V|^{2n-1} (∂_v r)_a` equals
`n|V|^{2n-1} + n 4^{-2c²-1/2} (|Λ|/(c²+2)) |V|^{2n-1-2nc²} |u|^{c²+2}`. -/
theorem dvrADefinition_root (c Λ : ℝ) (n : ℕ) (hn : 1 ≤ n) (u v : ℝ) (hv : v < 0) :
    dvRA c Λ (u, v) = 1 / 2 + 1 / 2 * (4 : ℝ) ^ (-2 * c ^ 2 - 1 / 2) * (|Λ| / (c ^ 2 + 2)) *
        |v| ^ (-c ^ 2) * |u| ^ (c ^ 2 + 2) ∧
    2 * (n : ℝ) * |coordV n v| ^ (2 * (n : ℝ) - 1) * dvRA c Λ (u, v) =
      (n : ℝ) * |coordV n v| ^ (2 * (n : ℝ) - 1) +
        (n : ℝ) * (4 : ℝ) ^ (-2 * c ^ 2 - 1 / 2) * (|Λ| / (c ^ 2 + 2)) *
          |coordV n v| ^ (2 * (n : ℝ) - 1 - 2 * (n : ℝ) * c ^ 2) * |u| ^ (c ^ 2 + 2) := by
  refine ⟨rfl, ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hvpos : 0 < |v| := abs_pos.mpr hv.ne
  have hV : |coordV n v| = |v| ^ (1 / (2 * (n : ℝ))) := by
    unfold coordV
    rw [abs_neg, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg v) _)]
  have hVpos : 0 < |coordV n v| := by
    rw [hV]; exact Real.rpow_pos_of_pos hvpos _
  have hexp : |coordV n v| ^ (-(2 * (n : ℝ) * c ^ 2)) = |v| ^ (-c ^ 2) := by
    rw [hV, ← Real.rpow_mul hvpos.le]
    congr 1
    field_simp
  have hsplit : |coordV n v| ^ (2 * (n : ℝ) - 1 - 2 * (n : ℝ) * c ^ 2) =
      |coordV n v| ^ (2 * (n : ℝ) - 1) * |v| ^ (-c ^ 2) := by
    rw [← hexp, ← Real.rpow_add hVpos]
    ring_nf
  rw [hsplit]
  unfold dvRA
  simp only
  ring

end CriticalCollapse.ReadyC178

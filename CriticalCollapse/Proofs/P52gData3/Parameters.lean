module

public import CriticalCollapse.Proofs.Elem.B0Par
public import CriticalCollapse.Proofs.P52gData3.Smallness

@[expose] public section

namespace CriticalCollapse.P52gData

/-- Source L.1488: `kappa_(Lambda,n) = n 4^(-2c²) |Lambda| / (c²+2)`.
The existing B0-PAR carrier supplies c and alpha. This constant therefore
depends only on n and the absolute cosmological constant. -/
noncomputable def datarKappa (n : ℕ) (Λ : ℝ) : ℝ :=
  (n : ℝ) * (4 : ℝ) ^ (-2 * Elem.b0c n ^ 2) * |Λ| / (Elem.b0c n ^ 2 + 2)

/-- Graph node P52G-DATAR (source L.1488, L.1976): the source kappa is
positive in the standing range. -/
theorem datarKappa_pos {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    0 < datarKappa n Λ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hΛ0 : 0 < |Λ| := abs_pos.mpr hΛ.ne
  unfold datarKappa
  positivity

/-- Graph node P52G-DATAR (C-4, P52-GAPS L.37): the standing source
parameters give `0 < 2-alpha < w = c²+1`, with w positive. -/
theorem datar_parameter_range {n : ℕ} (hn : 4 ≤ n) :
    0 < Elem.b0c n ^ 2 + 1 ∧ 0 < 2 - Elem.b0alpha n ∧
      2 - Elem.b0alpha n < Elem.b0c n ^ 2 + 1 := by
  have hδ := (Elem.b0Par_two_sub_alpha n hn).2
  have hc := sq_nonneg (Elem.b0c n)
  exact ⟨by positivity, hδ.1, by linarith [hδ.2]⟩

end CriticalCollapse.P52gData

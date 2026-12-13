module

public import CriticalCollapse.Proofs.BondiConv2.Formulas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace CriticalCollapse.P66ExtB
open Set

/-- The common exterior rectangle at the same outgoing label, TeX L.2816–2842
and EXTE-CLOSE §1.3. Its width is fixed before epsilon. -/
def exteriorRectangle (a b W : ℝ) : Set (ℝ × ℝ) := Icc a b ×ˢ Icc 0 W

/-- Radial differentiation pulled back to a double-null chart, TeX L.896:
`d_r f = (d_V f)/(d_V r)`. Spacetime derivatives use the frozen domain. -/
noncomputable def radialV (D : Set (ℝ × ℝ)) (r f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun p => partialV D f p / partialV D r p

/-- The scalar in Bondi coordinates, TeX L.862 and L.2844–2847. The inverse
uses the actual fixed-u source slice, including its endpoints. -/
noncomputable def bondiScalar (D : Set (ℝ × ℝ)) (r φ : ℝ × ℝ → ℝ)
    (u ρ : ℝ) : ℝ :=
  φ (u, Function.invFunOn (fun v => r (u,v)) (BondiConv2.fixedUSlice D u) ρ)

/-- Graph nodes EXT-C1 and EXT-BD2 (EXTE-CLOSE §§3.6, 5.3): weakening a
positive eta loss on a negative cone of size at most one. -/
theorem loss_weaken {u η s : ℝ} (hu : u < 0) (hu1 : -1 ≤ u) (hη : 0 ≤ η) :
    |u|^(s-η) ≤ |u|^(s-2*η) := by
  apply Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr hu.ne)
  · rw [abs_of_neg hu]
    linarith
  · linarith

end CriticalCollapse.P66ExtB

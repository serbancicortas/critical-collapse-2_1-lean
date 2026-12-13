module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
namespace CriticalCollapse.RrChainD

/-- STRIP2-CLOSE section 4.1: the two-sided squared lapse and
radius-Jacobian bounds give both Bondi lapse bounds with coefficient
A squared. Positivity of the radius Jacobian is derived from its lower
bound, including at the closed outgoing zero edge. -/
theorem strip2G_lapseQuotientBounds {A X D d o : ℝ}
    (hA : 0 < A) (hX : 0 < X) (hD : 0 < D)
    (hdlo : A⁻¹*D ≤ d) (hdhi : d ≤ A*D)
    (holo : A⁻¹*X ≤ o) (hohi : o ≤ A*X) :
    0 < d ∧ (A^2)⁻¹*(X/D) ≤ o/d ∧ o/d ≤ A^2*(X/D) := by
  have hd : 0 < d := lt_of_lt_of_le (by positivity) hdlo
  have EL : (A^2)⁻¹*(X/D)*(A*D) = A⁻¹*X := by
    field_simp
  have EU : A^2*(X/D)*(A⁻¹*D) = A*X := by
    field_simp
  refine ⟨hd,?_,?_⟩
  · apply (le_div_iff₀ hd).mpr
    calc
      _ ≤ (A^2)⁻¹*(X/D)*(A*D) := by gcongr
      _ = A⁻¹*X := EL
      _ ≤ o := holo
  · apply (div_le_iff₀ hd).mpr
    calc
      o ≤ A*X := hohi
      _ = A^2*(X/D)*(A⁻¹*D) := EU.symm
      _ ≤ A^2*(X/D)*d := by gcongr

end CriticalCollapse.RrChainD

module

public import CriticalCollapse.Proofs.CovRootA.Elementary

@[expose] public section
namespace CriticalCollapse.CovRootA

/-- Graph node COV-RESTRICT-BG(e), the algebra
of the source renormalized lapse: comparable positive lapse and radial slope
with their common power factor give the reciprocal-weight comparison. -/
theorem covInteriorRatio {C x S Ω d : ℝ} (hC : 0 < C) (hx : 0 < x) (hS : 0 < S)
    (hΩ : C⁻¹*x ≤ Ω ∧ Ω ≤ C*x)
    (hd : C⁻¹*(x*S) ≤ d ∧ d ≤ C*(x*S)) :
    (C^2)⁻¹*S⁻¹ ≤ Ω/d ∧ Ω/d ≤ C^2*S⁻¹ := by
  have hdpos : 0 < d := (by positivity : 0 < C⁻¹*(x*S)).trans_le hd.1
  constructor
  · apply (le_div_iff₀ hdpos).2
    calc
      (C^2)⁻¹*S⁻¹*d ≤ (C^2)⁻¹*S⁻¹*(C*(x*S)) :=
        mul_le_mul_of_nonneg_left hd.2 (by positivity)
      _ = C⁻¹*x := by field_simp
      _ ≤ Ω := hΩ.1
  · apply (div_le_iff₀ hdpos).2
    calc
      Ω ≤ C*x := hΩ.2
      _ = C^2*S⁻¹*(C⁻¹*(x*S)) := by field_simp
      _ ≤ C^2*S⁻¹*d := mul_le_mul_of_nonneg_left hd.1 (by positivity)

end CriticalCollapse.CovRootA

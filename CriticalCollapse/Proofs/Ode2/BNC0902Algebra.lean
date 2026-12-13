module

public import CriticalCollapse.Proofs.Ode.BNC0902Low

@[expose] public section

/-!
# Algebraic order-three corner reduction for BNC09-02

The source identities are listed in L170-L175.  This file proves
that (J1), (J2), (J3a), (J3b), and (J3) reduce the displayed difference to a specific
expression.  It does not derive those order-three inputs from the C³ PDE hypotheses.
-/

namespace CriticalCollapse
namespace Ode

/-- Graph node BNC09-02 ( L170-L175): conditional algebraic reduction from
(J1), (J2a), (J3a), (J3b), and (J3) to `3A²(p₁₂-p₂₁)=(A p₂₀+p₁₀r₂₀)(r₂₀+r₀₂)`, with the amended
nonzero-centre-slope condition `A ≠ 0`. -/
theorem bnc0902_difference_reduction
    {A p10 p01 p11 p20 p02 p21 p12 p30 p03 r20 r02 r30 r03 Λ Ω0 : ℝ}
    (hA : A ≠ 0)
    (hJ1 : p10 = p01)
    (hJ2a : 3 * A * p11 = A * p20 + r20 * p10)
    (hJ2b : A * p02 = A * p20 + (r20 + r02) * p10)
    (hJ3a : 5 * A * p21 = A * p30 + 4 * r20 * p11 + r30 * p01 - (Λ * Ω0 * A / 2) * p10)
    (hJ3b : 5 * A * p12 = A * p03 - 4 * r02 * p11 - r03 * p10 - (Λ * Ω0 * A / 2) * p01)
    (hJ3 : A ^ 2 * (p03 - p30) = A * p10 * (r03 + r30) +
      3 * (A * p20 + p10 * r20) * (r20 + r02)) :
    3 * A ^ 2 * (p12 - p21) = (A * p20 + p10 * r20) * (r20 + r02) := by
  subst p01
  have hdiv : A * (p03 - p30) = p10 * (r03 + r30) +
      3 * (A * p20 + p10 * r20) * (r20 + r02) / A := by
    have hh := hJ3
    field_simp [hA] at hh ⊢
    nlinarith
  have hJ3a' := hJ3a
  have hJ3b' := hJ3b
  have hJ2a' := hJ2a
  have hJ2b' := hJ2b
  have hdiv' := hdiv
  field_simp [hA] at hJ3a' hJ3b' hJ2a' hdiv' ⊢
  linear_combination (3 * A / 10) * hJ3b' - (3 * A / 10) * hJ3a' +
    (3 / 5 : ℝ) * hdiv' - (4 / 5 : ℝ) * (r20 + r02) * hJ2a'

end Ode
end CriticalCollapse

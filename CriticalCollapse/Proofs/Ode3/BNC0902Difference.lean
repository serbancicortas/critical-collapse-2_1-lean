module

public import CriticalCollapse.Proofs.Ode2.BNC0902Algebra

@[expose] public section

/-!
Algebraic dependencies among the mixed and pure third-order corner relations in BNC09-02.
The order-three PDE/difference-quotient identities remain separate obligations.
-/

namespace CriticalCollapse
namespace Ode

/-- Graph node BNC09-02 (BNC09 L170-L175), proof step: the fifth displayed relation follows
from the conditional difference reduction, (J2b), 's nonzero slope. -/
theorem bnc0902_mixed_difference_of_reduction
    {A p10 p20 p02 p21 p12 r20 r02 : ℝ}
    (hA : A ≠ 0)
    (hJ2b : A * p02 = A * p20 + (r20 + r02) * p10)
    (hred : 3 * A ^ 2 * (p12 - p21) =
      (A * p20 + p10 * r20) * (r20 + r02)) :
    3 * A * (p12 - p21) = r20 * p02 + r02 * p20 := by
  have hm := congrArg (fun x : ℝ => r20 * x) hJ2b
  have hmul : A * (3 * A * (p12 - p21)) =
      A * (r20 * p02 + r02 * p20) := by
    nlinarith [hred, hm]
  exact (mul_left_cancel₀ hA hmul)

/-- Graph node BNC09-02 (BNC09 L170-L175), conditional algebraic form of the fifth clause: the lower-order
relations and (J3a), (J3b), (J3), together with 's `A ≠ 0`, imply
`3A(p₁₂-p₂₁)=r₂₀p₀₂+r₀₂p₂₀`. -/
theorem bnc0902_mixed_difference_of_order3
    {A p10 p01 p11 p20 p02 p21 p12 p30 p03 r20 r02 r30 r03 Λ Ω0 : ℝ}
    (hA : A ≠ 0)
    (hJ1 : p10 = p01)
    (hJ2a : 3 * A * p11 = A * p20 + r20 * p10)
    (hJ2b : A * p02 = A * p20 + (r20 + r02) * p10)
    (hJ3a : 5 * A * p21 = A * p30 + 4 * r20 * p11 + r30 * p01 -
      (Λ * Ω0 * A / 2) * p10)
    (hJ3b : 5 * A * p12 = A * p03 - 4 * r02 * p11 - r03 * p10 -
      (Λ * Ω0 * A / 2) * p01)
    (hJ3 : A ^ 2 * (p03 - p30) = A * p10 * (r03 + r30) +
      3 * (A * p20 + p10 * r20) * (r20 + r02)) :
    3 * A * (p12 - p21) = r20 * p02 + r02 * p20 := by
  apply bnc0902_mixed_difference_of_reduction hA hJ2b
  exact bnc0902_difference_reduction hA hJ1 hJ2a hJ2b hJ3a hJ3b hJ3

/-- Graph node BNC09-02 (BNC09 L170-L175), algebraic dependency reduction: (J3) follows from
(J1), (J2), (J3a), (J3b), and the displayed mixed-difference clause. -/
theorem bnc0902_J3_of_other_order3
    {A p10 p01 p11 p20 p02 p21 p12 p30 p03 r20 r02 r30 r03 Λ Ω0 : ℝ}
    (hJ1 : p10 = p01)
    (hJ2a : 3 * A * p11 = A * p20 + r20 * p10)
    (hJ2b : A * p02 = A * p20 + (r20 + r02) * p10)
    (hJ3a : 5 * A * p21 = A * p30 + 4 * r20 * p11 + r30 * p01 -
      (Λ * Ω0 * A / 2) * p10)
    (hJ3b : 5 * A * p12 = A * p03 - 4 * r02 * p11 - r03 * p10 -
      (Λ * Ω0 * A / 2) * p01)
    (hDiff : 3 * A * (p12 - p21) = r20 * p02 + r02 * p20) :
    A ^ 2 * (p03 - p30) = A * p10 * (r03 + r30) +
      3 * (A * p20 + p10 * r20) * (r20 + r02) := by
  subst p01
  have hmul2a := congrArg (fun x : ℝ => (r20 + r02) * x) hJ2a
  have hmul2b := congrArg (fun x : ℝ => r20 * x) hJ2b
  have hdiffA := congrArg (fun x : ℝ => A * x) hDiff
  have hj3aA := congrArg (fun x : ℝ => A * x) hJ3a
  have hj3bA := congrArg (fun x : ℝ => A * x) hJ3b
  nlinarith [hJ2a, hJ2b, hJ3a, hJ3b, hDiff, hdiffA, hmul2a, hmul2b, hj3aA, hj3bA]

/-- Graph node BNC09-02 (BNC09 L175), conditional regular-centre algebra step: when the centre
radius jets satisfy `r₂₀=r₀₂=0` and `r₃₀=-r₀₃=Lambda*Omega₀*A/2`, (J1), (J3a), (J3b), and
(J3) give `p₀₃=p₃₀` and `p₂₁=p₁₂=p₃₀/5`. The normalized values `A=1/2`, `Omega₀=1` are the
special case recorded in §3.1. -/
theorem bnc0902_regular_centre_algebra
    {A Ω0 p10 p01 p11 p20 p21 p12 p30 p03 r20 r02 r30 r03 Λ : ℝ}
    (hA : A ≠ 0)
    (hcenterR20 : r20 = 0) (hcenterR02 : r02 = 0)
    (hcenterR30 : r30 = Λ * Ω0 * A / 2) (hcenterR03 : r03 = -(Λ * Ω0 * A / 2))
    (hJ1 : p10 = p01)
    (hJ3a : 5 * A * p21 = A * p30 + 4 * r20 * p11 + r30 * p01 -
      (Λ * Ω0 * A / 2) * p10)
    (hJ3b : 5 * A * p12 = A * p03 - 4 * r02 * p11 - r03 * p10 -
      (Λ * Ω0 * A / 2) * p01)
    (hJ3 : A ^ 2 * (p03 - p30) = A * p10 * (r03 + r30) +
      3 * (A * p20 + p10 * r20) * (r20 + r02)) :
    p03 = p30 ∧ p21 = p30 / 5 ∧ p12 = p30 / 5 := by
  subst r20 r02 r30 r03
  field_simp at hJ3a hJ3b hJ3
  have hA2 : 0 < A ^ 2 := sq_pos_of_ne_zero hA
  have hp : p03 = p30 := by nlinarith [hJ3]
  have hcancel := congrArg (fun x : ℝ => Λ * Ω0 * A * x) hJ1
  have hmul21 : A * (5 * p21) = A * p30 := by nlinarith [hcancel, hJ3a]
  have hmul12 : A * (5 * p12) = A * p30 := by nlinarith [hcancel, hJ3b, hp]
  have hp21 : p21 = p30 / 5 := by
    have h21 : 5 * p21 = p30 := mul_left_cancel₀ hA hmul21
    nlinarith
  have hp12 : p12 = p30 / 5 := by
    have h12 : 5 * p12 = p30 := mul_left_cancel₀ hA hmul12
    nlinarith
  exact ⟨hp, hp21, hp12⟩

/-- BNC09-02 (BNC09 L175), regular-centre corollary from the displayed mixed-difference clause.
The centre radius jets make its right-hand side zero; then (J1), (J3a), and (J3b) give the
third-order scalar-field centre jets without separately assuming (J3). -/
theorem bnc0902_regular_centre_of_mixed_difference
    {A Ω0 p10 p01 p11 p02 p20 p21 p12 p30 p03 r20 r02 r30 r03 Λ : ℝ}
    (hA : A ≠ 0)
    (hcenterR20 : r20 = 0) (hcenterR02 : r02 = 0)
    (hcenterR30 : r30 = Λ * Ω0 * A / 2) (hcenterR03 : r03 = -(Λ * Ω0 * A / 2))
    (hJ1 : p10 = p01)
    (hJ3a : 5 * A * p21 = A * p30 + 4 * r20 * p11 + r30 * p01 -
      (Λ * Ω0 * A / 2) * p10)
    (hJ3b : 5 * A * p12 = A * p03 - 4 * r02 * p11 - r03 * p10 -
      (Λ * Ω0 * A / 2) * p01)
    (hDiff : 3 * A * (p12 - p21) = r20 * p02 + r02 * p20) :
    p03 = p30 ∧ p21 = p30 / 5 ∧ p12 = p30 / 5 := by
  subst r20 r02 r30 r03
  subst p01
  have hdiffA : A * (p12 - p21) = 0 := by nlinarith [hDiff]
  have hdiff : p12 = p21 := by
    have hcancel := mul_left_cancel₀ hA (by simpa using hdiffA : A * (p12 - p21) = A * 0)
    linarith
  have hpA : A * (p03 - p30) = 0 := by nlinarith [hJ3a, hJ3b, hdiff]
  have hp : p03 = p30 := by
    have hcancel := mul_left_cancel₀ hA (by simpa using hpA : A * (p03 - p30) = A * 0)
    linarith
  have hmul21 : A * (5 * p21) = A * p30 := by nlinarith [hJ3a]
  have hmul12 : A * (5 * p12) = A * p30 := by nlinarith [hJ3b, hp]
  have hp21 : p21 = p30 / 5 := by
    have h21 : 5 * p21 = p30 := mul_left_cancel₀ hA hmul21
    nlinarith
  have hp12 : p12 = p30 / 5 := by
    have h12 : 5 * p12 = p30 := mul_left_cancel₀ hA hmul12
    nlinarith
  exact ⟨hp, hp21, hp12⟩

end Ode
end CriticalCollapse

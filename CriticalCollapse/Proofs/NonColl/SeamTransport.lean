module

public import Mathlib

@[expose] public section

namespace CriticalCollapse.NonColl

open Set

/-- Graph node SEAM-C3-RI (RR64B-CLOSE §2.3(a),(c)), transport helper:
a jump with zero within-ray derivative and one regular zero is identically
zero on a connected ray interval. This does not supply the PDE jump identity. -/
theorem seamC3RI_constantJump {I : Set ℝ} {J : ℝ → ℝ}
    (hI : Convex ℝ I)
    (hJ : DifferentiableOn ℝ J I)
    (htransport : ∀ u ∈ I, derivWithin J I u = 0)
    {u0 : ℝ} (hu0 : u0 ∈ I) (hzero : J u0 = 0) : ∀ u ∈ I, J u = 0 := by
  have hfd : ∀ u ∈ I, fderivWithin ℝ J I u = 0 := by
    intro u hu
    rw [← toSpanSingleton_derivWithin, htransport u hu]
    simp
  intro u hu
  rw [← hI.is_const_of_fderivWithin_eq_zero hJ hfd hu0 hu]
  exact hzero

/-- Graph node SEAM-C3-RI (RR64B-CLOSE §2.3(b)), transport helper:
the actual triangular scalar jump equation makes sqrt(r)J constant;
positivity and initialization on a regular segment force J=0.
All derivatives are within the ray; no singular-corner argument is used. -/
theorem seamC3RI_scalarJump {I : Set ℝ} {r J : ℝ → ℝ}
    (hI : Convex ℝ I) (huniq : UniqueDiffOn ℝ I)
    (hr : DifferentiableOn ℝ r I) (hJ : DifferentiableOn ℝ J I)
    (hrpos : ∀ u ∈ I, 0 < r u)
    (htransport : ∀ u ∈ I,
      2 * r u * derivWithin J I u + derivWithin r I u * J u = 0)
    {u0 : ℝ} (hu0 : u0 ∈ I) (hzero : J u0 = 0) : ∀ u ∈ I, J u = 0 := by
  have hweight : DifferentiableOn ℝ (fun u => Real.sqrt (r u) * J u) I :=
    (hr.sqrt (fun u hu => ne_of_gt (hrpos u hu))).mul hJ
  have hder : ∀ u ∈ I, derivWithin (fun u => Real.sqrt (r u) * J u) I u = 0 := by
    intro u hu
    have hspos : 0 < Real.sqrt (r u) := Real.sqrt_pos.2 (hrpos u hu)
    have hs : Real.sqrt (r u) ^ 2 = r u := Real.sq_sqrt (hrpos u hu).le
    have hd := ((hr u hu).hasDerivWithinAt.sqrt (ne_of_gt (hrpos u hu))).mul
      (hJ u hu).hasDerivWithinAt
    change derivWithin ((fun u => Real.sqrt (r u)) * J) I u = 0
    rw [hd.derivWithin (huniq u hu)]
    have hmul : (derivWithin r I u / (2 * Real.sqrt (r u)) * J u +
        Real.sqrt (r u) * derivWithin J I u) * (2 * Real.sqrt (r u)) = 0 := by
      calc
        _ = 2 * (Real.sqrt (r u) ^ 2) * derivWithin J I u +
            derivWithin r I u * J u := by
          field_simp
          ring
        _ = 0 := by rw [hs]; exact htransport u hu
    exact (mul_eq_zero.mp hmul).resolve_right (by positivity)
  have hz : Real.sqrt (r u0) * J u0 = 0 := by rw [hzero, mul_zero]
  have hall := seamC3RI_constantJump hI hweight hder hu0 hz
  intro u hu
  exact (mul_eq_zero.mp (hall u hu)).resolve_left
    (ne_of_gt (Real.sqrt_pos.2 (hrpos u hu)))

/-- Graph node P:non-collapsing-data-definition#jet-compatibility
(BRANCH-NEGATIVE §3.4, BN-06(iv)), algebra helper: the fifth outgoing
radius jets computed by the centre recursion have the printed mismatch.
Connecting these formulas to the actual cone jets remains a separate task. -/
theorem nonCollapsingData_fifthRadiusMismatch (L c ε u : ℝ) :
    (2 * L * (3 * (c / u) ^ 2 + 8 * L)) / 32 -
        (2 * L * (3 * (((1 - ε) * c) / u) ^ 2 + 8 * L)) / 32 =
      (3 * L / 16) * ε * (2 - ε) * c ^ 2 / u ^ 2 := by
  ring

/-- Graph node P:non-collapsing-data-definition#jet-compatibility
(BN-06(iv)): the displayed mismatch is nonzero in the source parameter
range, so equality of these fifth-radius jets is impossible. -/
theorem nonCollapsingData_fifthRadiusMismatch_pos {L c ε u : ℝ}
    (hL : 0 < L) (hc : c ≠ 0) (hε : 0 < ε) (hε2 : ε < 2) (hu : u ≠ 0) :
    0 < (3 * L / 16) * ε * (2 - ε) * c ^ 2 / u ^ 2 := by
  exact div_pos
    (mul_pos (mul_pos (mul_pos (by positivity) hε) (by linarith))
      (sq_pos_of_ne_zero hc)) (sq_pos_of_ne_zero hu)

end CriticalCollapse.NonColl

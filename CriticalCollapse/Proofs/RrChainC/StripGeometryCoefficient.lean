module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.RrChainC

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.4): the two Z0 radius
errors give the small coefficient of the scalar transport, rather than
the separate large terms r_u/(2r) and 1/(2U). The cancellation retains
the exact source power U^a. -/
theorem strip2B_geometryCoefficient {U r ru C a : ℝ}
    (hU : 0 < U) (hr : U/4 ≤ r) (hC : 0 ≤ C)
    (hR : |r-U/2| ≤ C*U^(a+2)) (hRu : |ru+1/2| ≤ C*U^(a+1)) :
    |ru/(2*r)+(2*U)⁻¹| ≤ 4*C*U^a := by
  have hrp : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hden : 0 < 2*r*U := by positivity
  have heq : ru/(2*r)+(2*U)⁻¹ = (U*ru+r)/(2*r*U) := by
    field_simp
  have hp1 : U*U^(a+1) = U^(a+2) := by
    rw [Real.rpow_add hU,Real.rpow_add hU,Real.rpow_one,Real.rpow_two]
    ring
  have hnum : |U*ru+r| ≤ 2*C*U^(a+2) := by
    calc
      _ = |U*(ru+1/2)+(r-U/2)| := by congr 1; ring
      _ ≤ |U*(ru+1/2)|+|r-U/2| := abs_add_le _ _
      _ ≤ U*(C*U^(a+1))+C*U^(a+2) := by
        rw [abs_mul,abs_of_pos hU]
        exact add_le_add (mul_le_mul_of_nonneg_left hRu hU.le) hR
      _ = 2*C*U^(a+2) := by rw [← mul_assoc, mul_comm U C,mul_assoc,hp1]; ring
  rw [heq,abs_div,abs_of_pos hden]
  apply (div_le_iff₀ hden).mpr
  refine hnum.trans ?_
  have hprod : 2*U^2 ≤ 8*r*U := by
    nlinarith [mul_le_mul_of_nonneg_right hr hU.le]
  calc
    2*C*U^(a+2) = (2*U^2)*(C*U^a) := by
      rw [Real.rpow_add hU,Real.rpow_two]
      ring
    _ ≤ (8*r*U)*(C*U^a) :=
      mul_le_mul_of_nonneg_right hprod (mul_nonneg hC (Real.rpow_nonneg hU.le _))
    _ = 4*C*U^a*(2*r*U) := by ring

end CriticalCollapse.RrChainC

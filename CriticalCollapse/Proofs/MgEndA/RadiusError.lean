module

public import CriticalCollapse.Proofs.Mgapp295.AsymptoticProduct

@[expose] public section
namespace CriticalCollapse.MgEndA
open Set Filter Topology Elem CextO

/-- The exact relative radius error in,
R_eps = |u_eps|/2 (1+er_eps), for the actual forward cone endpoint. -/
noncomputable def radiusError (r : ℝ × ℝ → ℝ) (V0 ε : ℝ) : ℝ :=
  2 * forwardRadius r V0 ε / |uEps ε| - 1

/-- Graph node MG-APP-MASS#constant-estimate:
the absolute H5 radius error gives the relative error, with its factor two
and its correct exponent c squared plus one. -/
theorem mgAppMass_radiusRelative {u R c C : ℝ} (hu : u < 0)
    (hbound : |R + u/2| ≤ C * |u|^(c^2+2)) :
    R = |u|/2 * (1+(2*R/|u|-1)) ∧
    |2*R/|u|-1| ≤ (2*C) * |u|^(c^2+1) := by
  have hu0 := abs_pos.mpr hu.ne
  have he : 2*R/|u|-1 = (2/|u|)*(R+u/2) := by
    rw [abs_of_neg hu]
    field_simp [hu.ne]
    ring
  refine ⟨?_,?_⟩
  · field_simp [hu.ne] <;> ring
  · rw [he,abs_mul,abs_of_pos (div_pos (by norm_num) hu0)]
    calc
      (2/|u|)*|R+u/2| ≤ (2/|u|)*(C*|u|^(c^2+2)) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = (2*C)*|u|^(c^2+1) := by
        rw [show c^2+2 = (c^2+1)+1 by ring,Real.rpow_add hu0,Real.rpow_one]
        field_simp

end CriticalCollapse.MgEndA

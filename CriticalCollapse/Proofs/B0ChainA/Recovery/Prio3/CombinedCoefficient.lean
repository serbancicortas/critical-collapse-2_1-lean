module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.B0ChainARecovery.Prio3

/-- Small top coefficient in the combined lapse transport at arXiv v1 L.1860:
the already proved incoming-scalar and radius asymptotics cancel their 1/|u|
terms. This is a scalar inequality for the actual jets, not a node premise. -/
theorem combinedThird_smallCoefficient {X r ru pu c κ Cr Cu Cp q β : ℝ}
    (hX : 0 < X) (hX1 : X ≤ 1) (hκ : 0 < κ)
    (hCr : 0 ≤ Cr) (hCu : 0 ≤ Cu) (hCp : 0 ≤ Cp)
    (hc : |c| ≤ 1) (hq : β-1 ≤ q) (hβ : β-1 ≤ 1)
    (hr : κ*X ≤ r) (hrerr : |r-X/2| ≤ Cr*X^(q+2))
    (hru : |ru+1/2| ≤ Cu*X^2) (hpu : |pu-c/X| ≤ Cp*X^(β-1)) :
    |pu+c*ru/r| ≤ (Cp+κ⁻¹*(Cu+Cr))*X^(β-1) := by
  have hrpos : 0 < r := (mul_pos hκ hX).trans_le hr
  have hi : r⁻¹ ≤ κ⁻¹*X⁻¹ := by
    simpa only [mul_inv_rev,mul_comm] using inv_anti₀ (mul_pos hκ hX) hr
  have hdecomp : ru/r+1/X=(ru+1/2)*r⁻¹+(r-X/2)*r⁻¹*X⁻¹ := by
    field_simp
    ring
  have HX : X ≤ X^(β-1) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hX hX1 hβ
  have HQ : X^q ≤ X^(β-1) := Real.rpow_le_rpow_of_exponent_ge hX hX1 hq
  have H : |ru/r+1/X| ≤ κ⁻¹*(Cu+Cr)*X^(β-1) := by
    rw [hdecomp]
    calc
      _ ≤ |(ru+1/2)*r⁻¹|+|(r-X/2)*r⁻¹*X⁻¹| := abs_add_le _ _
      _ = |ru+1/2| *r⁻¹+|r-X/2| *r⁻¹*X⁻¹ := by
        simp only [abs_mul,abs_inv,abs_of_pos hrpos,abs_of_pos hX]
      _ ≤ (Cu*X^2)*(κ⁻¹*X⁻¹)+(Cr*X^(q+2))*(κ⁻¹*X⁻¹)*X⁻¹ := by gcongr
      _ = κ⁻¹*(Cu*X+Cr*X^q) := by
        have hp : X^(q+2)=X^q*X^2 := by rw [Real.rpow_add hX,Real.rpow_two]
        rw [hp]
        field_simp <;> ring
      _ ≤ κ⁻¹*(Cu*X^(β-1)+Cr*X^(β-1)) := by gcongr
      _ = _ := by ring
  have he : pu+c*ru/r=(pu-c/X)+c*(ru/r+1/X) := by ring
  rw [he]
  calc
    _ ≤ |pu-c/X|+|c| *|ru/r+1/X| := by simpa only [abs_mul] using abs_add_le (pu-c/X) (c*(ru/r+1/X))
    _ ≤ Cp*X^(β-1)+1*(κ⁻¹*(Cu+Cr)*X^(β-1)) :=
      add_le_add hpu (mul_le_mul hc H (abs_nonneg _) zero_le_one)
    _ = _ := by ring

end CriticalCollapse.B0ChainARecovery.Prio3

module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.Remainder

/-- EXTE-CLOSE §3.1 and P51E3 H7/H9: choose the radius and
outgoing-slope cutoff before the cone. Both positive lower bounds follow
from the actual leading asymptotics, with no extra denominator premise. -/
theorem exterior_size_lower {CE κ q α : ℝ} (hCE : 0 ≤ CE) (hκ : 0 < κ)
    (hq : 0 ≤ q) (hα : α < 2) :
    ∃ U > 0, U ≤ 1 ∧ ∀ x : ℝ, 0 < x → x ≤ U → ∀ r rv : ℝ,
      |r-x/2| ≤ CE*x^(q+2) →
      |rv-κ/2*x^(q+2)| ≤ CE*x^(q+2)*x^(2-α) →
      x/4 ≤ r ∧ κ/4*x^(q+2) ≤ rv := by
  let A := min 1 (1/(4*(CE+1)))
  let B := (κ/(4*(CE+1)))^((2-α)⁻¹)
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨min A B,lt_min hA hB,(min_le_left _ _).trans (min_le_left _ _),?_⟩
  intro x hx hxU r rv hr hrv
  have hxA : x ≤ A := hxU.trans (min_le_left _ _)
  have hx1 : x ≤ 1 := hxA.trans (min_le_left _ _)
  have hCEsmall : CE*x ≤ 1/4 := by
    have hh := (le_div_iff₀ (show 0 < 4*(CE+1) by positivity)).mp
      (hxA.trans (min_le_right _ _))
    nlinarith only [hh,hCE,hx.le]
  have hpower : x^(q+1) ≤ x := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hx hx1
      (show (1:ℝ) ≤ q+1 by linarith only [hq])
  have hsmall : CE*x^(q+1) ≤ 1/4 :=
    (mul_le_mul_of_nonneg_left hpower hCE).trans hCEsmall
  have hsmallV : CE*x^(2-α) ≤ κ/4 := by
    have hh := Real.rpow_le_rpow hx.le (hxU.trans (min_le_right _ _))
      (show 0 ≤ 2-α by linarith only [hα])
    rw [Real.rpow_inv_rpow (by positivity : 0 ≤ κ/(4*(CE+1)))
      (by linarith only [hα] : 2-α ≠ 0)] at hh
    have hCEfrac : CE*(κ/(4*(CE+1))) ≤ κ/4 := by
      calc
        _ = κ/4*(CE/(CE+1)) := by field_simp
        _ ≤ κ/4*1 := mul_le_mul_of_nonneg_left
          ((div_le_one (by positivity : 0 < CE+1)).mpr (by linarith)) (by positivity)
        _ = _ := mul_one _
    exact (mul_le_mul_of_nonneg_left hh hCE).trans hCEfrac
  constructor
  · have ht := mul_le_mul_of_nonneg_right hsmall hx.le
    rw [show q+2 = (q+1)+1 by ring,Real.rpow_add hx,Real.rpow_one] at hr
    nlinarith only [(abs_le.mp hr).1,ht]
  · have ht := mul_le_mul_of_nonneg_right hsmallV (Real.rpow_nonneg hx.le (q+2))
    nlinarith only [(abs_le.mp hrv).1,ht]

end CriticalCollapse.Remainder

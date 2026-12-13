module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace CriticalCollapse.RrChainB

/-- RR-64-B1 (B1-C0), RR64B-CLOSE §4.1. A uniform shrink of the
incoming cutoff turns the two asymptotic radius rows into the absolute
radius and incoming slope bounds used in scalar transport. -/
theorem rr64B1_pointwiseRadiusComparisons {Cr Cu : ℝ} (hCr : 0 ≤ Cr) (hCu : 0 ≤ Cu) :
    ∃ U > 0, U ≤ 1 ∧
    ∀ {x a r ν : ℝ}, 0 < x → x ≤ U → 0 ≤ a →
      |r-x/2| ≤ Cr*x^(a+2) → |ν+1/2| ≤ Cu*x^2 →
      x/4 ≤ r ∧ r ≤ x ∧ |ν| ≤ 1 := by
  let U := min 1 (min (1/(4*(Cr+1))) (1/(2*(Cu+1))))
  have hU₁ : U ≤ 1 := min_le_left _ _
  refine ⟨U,lt_min zero_lt_one (lt_min (by positivity) (by positivity)),hU₁,?_⟩
  intro x a r ν hx hxU ha hr hν
  have hx₁ := hxU.trans hU₁
  have hrU := hxU.trans ((min_le_right _ _).trans (min_le_left _ _))
  have huU := hxU.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hCrx : Cr*x ≤ 1/4 := by
    have h := (le_div_iff₀ (show 0 < 4*(Cr+1) by positivity)).1 hrU
    nlinarith only [h,hx]
  have hCux : Cu*x ≤ 1/2 := by
    have h := (le_div_iff₀ (show 0 < 2*(Cu+1) by positivity)).1 huU
    nlinarith only [h,hx]
  have hPow : x^(a+2) ≤ x^2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge hx hx₁ (by linarith)
  have hr' : |r-x/2| ≤ x/4 := by
    apply hr.trans ((mul_le_mul_of_nonneg_left hPow hCr).trans ?_)
    nlinarith only [mul_le_mul_of_nonneg_right hCrx hx.le]
  have hu' : |ν+1/2| ≤ 1/2 := by
    apply hν.trans
    have hxx : x^2 ≤ x := by nlinarith only [mul_le_mul_of_nonneg_left hx₁ hx.le]
    exact (mul_le_mul_of_nonneg_left hxx hCu).trans hCux
  have hBounds := abs_le.mp hr'
  have hSlope := abs_le.mp hu'
  exact ⟨by linarith only [hBounds.1],by linarith only [hBounds.2,hx],
    abs_le.mpr ⟨by linarith only [hSlope.1],by linarith only [hSlope.2]⟩⟩

end CriticalCollapse.RrChainB

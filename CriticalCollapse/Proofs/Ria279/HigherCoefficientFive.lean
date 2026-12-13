module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
namespace CriticalCollapse.Ria279

/-- Graph node P:main-proposition-region-i#c3-r-bound, uniform positive
coefficient enlargement (arXiv v1 L.1253). -/
theorem regionI_higherCoefficient_enlarge {W A x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h : |W| ≤ A*x*y) :
    |W| ≤ (1+|A|)*x*y := by
  have ha : A ≤ 1+|A| := by linarith only [le_abs_self A]
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha hx) hy)

/-- Graph node P:main-proposition-region-i#c2-lapse-estimates, a single
positive coefficient dominates both lapse-source constants (arXiv v1 L.1244). -/
theorem regionI_higherCoefficient_pair (A B : ℝ) :
    0 < 1+|A|+|B| ∧ A ≤ 1+|A|+|B| ∧ B ≤ 1+|A|+|B| := by
  refine ⟨by positivity,?_,?_⟩
  · linarith only [le_abs_self A,abs_nonneg B]
  · linarith only [le_abs_self B,abs_nonneg A]

/-- Graph node P:main-proposition-region-i#c2-lapse-estimates, multiplying
a source bound by a larger coefficient preserves its nonnegative weight. -/
theorem regionI_higherCoefficient_transfer {W A B x y : ℝ}
    (hAB : A ≤ B) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : |W| ≤ A*x*y) :
    |W| ≤ B*x*y :=
  h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAB hx) hy)

end CriticalCollapse.Ria279

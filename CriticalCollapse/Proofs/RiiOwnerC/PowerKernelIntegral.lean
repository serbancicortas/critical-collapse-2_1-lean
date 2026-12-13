module

public import CriticalCollapse.Proofs.RiiOwnerC.MonomialComparison
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

namespace CriticalCollapse.RiiOwnerC

open Set MeasureTheory

/-- Auxiliary power integration for RII-D3PHI (RII-MAIN-GAPS 7.4):
positive exponents of the primitive are controlled at the upper endpoint. -/
theorem powerKernel_integral_upper {m X a : ℝ} (hm : 0 < m) (hmX : m ≤ X)
    (ha : (1/8 : ℝ) ≤ a+1) :
    ∫ x in m..X, x ^ a ≤ 8 * X ^ (a+1) := by
  rw [integral_rpow (Or.inl (by linarith : -1 < a))]
  have hden : 0 < a+1 := by linarith
  calc
    (X^(a+1)-m^(a+1))/(a+1) ≤ X^(a+1)/(a+1) := by
      gcongr
      exact sub_le_self _ (Real.rpow_nonneg hm.le _)
    _ ≤ 8 * X^(a+1) := by
      apply (div_le_iff₀ hden).2
      nlinarith only [mul_nonneg (Real.rpow_nonneg (hm.trans_le hmX).le (a+1))
        (by linarith : 0 ≤ 8*(a+1)-1)]

/-- Auxiliary power integration for RII-D3PHI (RII-MAIN-GAPS 7.4):
negative exponents of the primitive are controlled at the matching endpoint. -/
theorem powerKernel_integral_lower {m X a : ℝ} (hm : 0 < m) (hmX : m ≤ X)
    (ha : (1/8 : ℝ) ≤ -(a+1)) :
    ∫ x in m..X, x ^ a ≤ 8 * m ^ (a+1) := by
  have hden : 0 < -(a+1) := by linarith
  have hne : a ≠ -1 := by linarith
  have hn : (0 : ℝ) ∉ uIcc m X := by
    rw [uIcc_of_le hmX]
    intro h
    linarith [h.1]
  rw [integral_rpow (Or.inr ⟨hne, hn⟩)]
  have he : (X^(a+1)-m^(a+1))/(a+1) =
      (m^(a+1)-X^(a+1))/(-(a+1)) := by
    rw [div_neg]
    ring
  rw [he]
  calc
    (m^(a+1)-X^(a+1))/(-(a+1)) ≤ m^(a+1)/(-(a+1)) := by
      gcongr
      exact sub_le_self _ (Real.rpow_nonneg (hm.trans_le hmX).le _)
    _ ≤ 8 * m^(a+1) := by
      apply (div_le_iff₀ hden).2
      nlinarith only [mul_nonneg (Real.rpow_nonneg hm.le (a+1))
        (by linarith : 0 ≤ 8*(-(a+1))-1)]

/-- Auxiliary integration for RII-D3PHI: fixed outgoing and matching weights
factor out of each monomial, with the primitive evaluated at the correct edge. -/
theorem monomial_integral_upper {m X Y a b d : ℝ} (hm : 0 < m) (hmX : m ≤ X)
    (hY : 0 ≤ Y) (ha : (1/8 : ℝ) ≤ a+1) :
    ∫ x in m..X, x^a * Y^b * m^d ≤ 8 * (X^(a+1) * Y^b * m^d) := by
  simp only [intervalIntegral.integral_mul_const]
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (powerKernel_integral_upper hm hmX ha)
      (Real.rpow_nonneg hY b)) (Real.rpow_nonneg hm.le d)
  convert h using 1
  ring

/-- Auxiliary integration for RII-D3PHI: a singular incoming monomial is
integrated at the matching edge before the curve comparison is applied. -/
theorem monomial_integral_lower {m X Y a b d : ℝ} (hm : 0 < m) (hmX : m ≤ X)
    (hY : 0 ≤ Y) (ha : (1/8 : ℝ) ≤ -(a+1)) :
    ∫ x in m..X, x^a * Y^b * m^d ≤ 8 * (Y^b * m^(a+1+d)) := by
  simp only [intervalIntegral.integral_mul_const]
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (powerKernel_integral_lower hm hmX ha)
      (Real.rpow_nonneg hY b)) (Real.rpow_nonneg hm.le d)
  apply h.trans_eq
  rw [Real.rpow_add hm (a+1) d]
  ring

end CriticalCollapse.RiiOwnerC

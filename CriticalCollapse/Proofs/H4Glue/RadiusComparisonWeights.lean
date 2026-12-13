module

public import CriticalCollapse.Proofs.H4Glue.PaperScalarWeights

@[expose] public section
namespace CriticalCollapse.H4Glue

/-- Graph nodes H4-R4II and H4-RII#exponent-bookkeeping,
source-row conversion (arXiv v1 L.1801,1787; H4MG-CLOSE L31–42).
A sqrt(r)-weighted source estimate gives the unweighted derivative
estimate using the full C0 comparison C⁻¹ U ≤ r and a uniform coefficient.
The auxiliary M is a nonnegative source expression, not a result bundle. -/
theorem h4R4II_remove_sqrt_comparison {U r x C B M : ℝ}
    (hU : 0 < U)
    (hB : 1 ≤ B) (hBC : C ≤ B) (hCp : 0 < C) (hr : C⁻¹*U ≤ r) (hx : |Real.sqrt r*x| ≤ C*M) :
    |x| ≤ B*C*(U^(-(1/2:ℝ))*M) := by
  have hr0 : 0 < r := (mul_pos (inv_pos.mpr hCp) hU).trans_le hr
  have hsU : 0 < Real.sqrt U := Real.sqrt_pos.mpr hU
  have hsr : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr0
  have hBp : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hUr : U ≤ C*r := by
    have hh := mul_le_mul_of_nonneg_left hr hCp.le
    simpa only [← mul_assoc,mul_inv_cancel₀ hCp.ne',one_mul] using hh
  have hCB : C ≤ B^2 := by nlinarith only [hBC,hB]
  have hUr' : U ≤ B^2*r := hUr.trans (mul_le_mul_of_nonneg_right hCB hr0.le)
  have hs : Real.sqrt U ≤ B*Real.sqrt r := by
    nlinarith only [Real.sq_sqrt hU.le,Real.sq_sqrt hr0.le,
      Real.sqrt_nonneg U,mul_pos hBp hsr,hUr']
  have hi : |(Real.sqrt r)⁻¹| ≤ B*U^(-(1/2:ℝ)) := by
    rw [abs_of_pos (inv_pos.mpr hsr),Real.rpow_neg hU.le,← Real.sqrt_eq_rpow]
    rw [inv_eq_one_div,inv_eq_one_div,mul_one_div]
    exact (div_le_div_iff₀ hsr hsU).2 (by simpa only [one_mul] using hs)
  calc |x| = |(Real.sqrt r)⁻¹| *|Real.sqrt r*x| := by
        rw [← abs_mul]; congr 1; field_simp
    _ ≤ (B*U^(-(1/2:ℝ)))*(C*M) :=
      mul_le_mul hi hx (abs_nonneg _) (by positivity)
    _ = _ := by ring

/-- Graph nodes H4-R4II and H4-RII#exponent-bookkeeping,
source scalar second-row conversion (arXiv v1 L.1801).
The printed sqrt(r) bound produces exactly the monomials in the
source factor table, without assuming an unweighted second derivative. -/
theorem h4R4II_second_scalar_comparison {n c U V W r x C B : ℝ}
    (hU : 0 < U)
    (hB : 1 ≤ B) (hBC : C ≤ B) (hCp : 0 < C) (hr : C⁻¹*U ≤ r)
    (hx : |Real.sqrt r*x| ≤ C*(V^(n-2)+U^(2*c+5/2))) :
    |x| ≤ B*C*(sourceMonomial U V W (-1/2,n-2,0)+
      sourceMonomial U V W (2*c+2,0,0)) := by
  have hh := h4R4II_remove_sqrt_comparison hU hB hBC hCp hr hx
  have he : U^(-(1/2:ℝ))*(V^(n-2)+U^(2*c+5/2)) =
      sourceMonomial U V W (-1/2,n-2,0)+sourceMonomial U V W (2*c+2,0,0) := by
    simp only [sourceMonomial, Real.rpow_zero, mul_one, mul_add]
    rw [← Real.rpow_add hU]
    norm_num [show -(1/2:ℝ)+(2*c+5/2)=2*c+2 by ring]
  simpa only [he] using hh

/-- Graph nodes H4-R4II and H4-RII#exponent-bookkeeping,
source scalar third-row conversion (arXiv v1 L.1846).
All three printed monomials and their multiplicative curve factor are
retained, with an explicit uniform coefficient. -/
theorem h4R4II_third_scalar_comparison {n c U V W r x C B : ℝ}
    (hU : 0 < U)
    (hB : 1 ≤ B) (hBC : C ≤ B) (hCp : 0 < C) (hr : C⁻¹*U ≤ r)
    (hx : |Real.sqrt r*x| ≤
      C*(U^(3*c+7/2)+V^(n-3)+V^(n-2)*W^(-(1/2:ℝ))*U^(c+3/2))) :
    |x| ≤ B*C*(sourceMonomial U V W (3*c+3,0,0)+
      sourceMonomial U V W (-1/2,n-3,0)+sourceMonomial U V W (c+1,n-2,-1/2)) := by
  have hh := h4R4II_remove_sqrt_comparison hU hB hBC hCp hr hx
  have he : U^(-(1/2:ℝ))*(U^(3*c+7/2)+V^(n-3)+V^(n-2)*W^(-(1/2:ℝ))*U^(c+3/2)) =
      sourceMonomial U V W (3*c+3,0,0)+sourceMonomial U V W (-1/2,n-3,0)+
        sourceMonomial U V W (c+1,n-2,-1/2) := by
    simp only [sourceMonomial, Real.rpow_zero, mul_one, mul_add]
    have h1 : U^(-(1/2:ℝ))*U^(3*c+7/2) = U^(3*c+3) := by
      rw [← Real.rpow_add hU]; congr 1; ring
    have h2 : U^(-(1/2:ℝ))*U^(c+3/2) = U^(c+1) := by
      rw [← Real.rpow_add hU]; congr 1; ring
    calc _ = U^(-(1/2:ℝ))*U^(3*c+7/2)+U^(-(1/2:ℝ))*V^(n-3)+
          (U^(-(1/2:ℝ))*U^(c+3/2))*V^(n-2)*W^(-(1/2:ℝ)) := by ring
      _ = _ := by rw [h1,h2]; norm_num
  simpa only [he] using hh

end CriticalCollapse.H4Glue

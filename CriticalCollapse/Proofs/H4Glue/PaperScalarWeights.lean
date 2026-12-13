module

public import CriticalCollapse.Proofs.H4Glue.SqrtBound
public import CriticalCollapse.Proofs.H4Glue.Monomial

@[expose] public section
namespace CriticalCollapse.H4Glue

/-- Graph nodes H4-R4II and H4-RII#exponent-bookkeeping,
source-row conversion (arXiv v1 L.1801,1787; H4MG-CLOSE L31–42).
A sqrt(r)-weighted source estimate gives the unweighted derivative
estimate with the explicit factor 2, using the source radius lower bound.
The auxiliary M is a nonnegative source expression, not a result bundle. -/
theorem h4Rii_remove_sqrt_weight {U r x C M : ℝ}
    (hU : 0 < U) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hr : U/4 ≤ r) (hx : |Real.sqrt r*x| ≤ C*M) :
    |x| ≤ 2*C*(U^(-(1/2:ℝ))*M) := by
  have hr0 : 0 < r := (div_pos hU (by norm_num : (0:ℝ)<4)).trans_le hr
  have hs : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr0).ne'
  have hi := h4Rii_invSqrt_bound hU (by norm_num : (2:ℝ) ≤ 2) hr
  calc |x| = |(Real.sqrt r)⁻¹| *|Real.sqrt r*x| := by
        rw [← abs_mul]; congr 1; field_simp
    _ ≤ (2*U^(-(1/2:ℝ)))*(C*M) := mul_le_mul hi hx (abs_nonneg _) (by positivity)
    _ = _ := by ring

/-- Graph nodes H4-R4II and H4-RII#exponent-bookkeeping,
source scalar second-row conversion (arXiv v1 L.1801).
The printed sqrt(r) bound produces exactly the monomials in the
source factor table, without assuming an unweighted second derivative. -/
theorem h4Rii_second_scalar_weight {n c U V W r x C : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hW : 0 < W) (hC : 0 ≤ C)
    (hr : U/4 ≤ r)
    (hx : |Real.sqrt r*x| ≤ C*(V^(n-2)+U^(2*c+5/2))) :
    |x| ≤ 2*C*(sourceMonomial U V W (-1/2,n-2,0)+
      sourceMonomial U V W (2*c+2,0,0)) := by
  have hh := h4Rii_remove_sqrt_weight hU hC
    (show 0 ≤ V^(n-2)+U^(2*c+5/2) by positivity) hr hx
  have he : U^(-(1/2:ℝ))*(V^(n-2)+U^(2*c+5/2)) =
      sourceMonomial U V W (-1/2,n-2,0)+sourceMonomial U V W (2*c+2,0,0) := by
    simp only [sourceMonomial, Real.rpow_zero, Real.rpow_one, mul_one, one_mul,
      Prod.fst, Prod.snd, mul_add]
    rw [← Real.rpow_add hU]
    norm_num [show -(1/2:ℝ)+(2*c+5/2)=2*c+2 by ring]
  simpa only [he] using hh

/-- Graph nodes H4-R4II and H4-RII#exponent-bookkeeping,
source scalar third-row conversion (arXiv v1 L.1846).
All three printed monomials and their multiplicative curve factor are
retained, with an explicit uniform coefficient. -/
theorem h4Rii_third_scalar_weight {n c U V W r x C : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hW : 0 < W) (hC : 0 ≤ C)
    (hr : U/4 ≤ r)
    (hx : |Real.sqrt r*x| ≤
      C*(U^(3*c+7/2)+V^(n-3)+V^(n-2)*W^(-(1/2:ℝ))*U^(c+3/2))) :
    |x| ≤ 2*C*(sourceMonomial U V W (3*c+3,0,0)+
      sourceMonomial U V W (-1/2,n-3,0)+sourceMonomial U V W (c+1,n-2,-1/2)) := by
  have hh := h4Rii_remove_sqrt_weight hU hC
    (show 0 ≤ U^(3*c+7/2)+V^(n-3)+V^(n-2)*W^(-(1/2:ℝ))*U^(c+3/2) by positivity) hr hx
  have he : U^(-(1/2:ℝ))*(U^(3*c+7/2)+V^(n-3)+V^(n-2)*W^(-(1/2:ℝ))*U^(c+3/2)) =
      sourceMonomial U V W (3*c+3,0,0)+sourceMonomial U V W (-1/2,n-3,0)+
        sourceMonomial U V W (c+1,n-2,-1/2) := by
    simp only [sourceMonomial, Real.rpow_zero, Real.rpow_one, mul_one, one_mul,
      Prod.fst, Prod.snd, mul_add]
    have h1 : U^(-(1/2:ℝ))*U^(3*c+7/2) = U^(3*c+3) := by
      rw [← Real.rpow_add hU]; congr 1; ring
    have h2 : U^(-(1/2:ℝ))*U^(c+3/2) = U^(c+1) := by
      rw [← Real.rpow_add hU]; congr 1; ring
    calc _ = U^(-(1/2:ℝ))*U^(3*c+7/2)+U^(-(1/2:ℝ))*V^(n-3)+
          (U^(-(1/2:ℝ))*U^(c+3/2))*V^(n-2)*W^(-(1/2:ℝ)) := by ring
      _ = _ := by rw [h1,h2]; norm_num
  simpa only [he] using hh

end CriticalCollapse.H4Glue

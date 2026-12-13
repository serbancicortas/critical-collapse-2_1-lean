module

public import CriticalCollapse.Proofs.Rrx294.Parameters

@[expose] public section
namespace CriticalCollapse.Rrx294
open Set

/-- Graph node RR-P, item P7 / P:region-ii-epsilon-part-2-proposition#jacobian-derivatives
: the exact derivative of the source inverse
Jacobian `J=exp(epsilon(2-epsilon)(ell-ell0))`, within its source interval. -/
theorem rrP_inverseJacobian_derivative {S : Set ℝ} {w eps ell0 ell1 : ℝ}
    {ell : ℝ → ℝ} (hell : HasDerivWithinAt ell ell1 S w) :
    HasDerivWithinAt (fun x => Real.exp (eps * (2-eps) * (ell x-ell0)))
      (eps * (2-eps) * Real.exp (eps * (2-eps) * (ell w-ell0)) * ell1) S w := by
  convert ((hell.sub_const ell0).const_mul (eps * (2-eps))).exp using 1
  ring

/-- Graph node RR-P, item P7 / P:region-ii-epsilon-part-2-proposition#jacobian-derivatives
: differentiating the first inverse-Jacobian
formula gives the source third-coordinate-derivative identity. -/
theorem rrP_inverseJacobian_second {S : Set ℝ} {w eps ell0 ell2 : ℝ}
    {ell ell1 : ℝ → ℝ} (hell : HasDerivWithinAt ell (ell1 w) S w)
    (hell1 : HasDerivWithinAt ell1 ell2 S w) :
    HasDerivWithinAt
      (fun x => eps * (2-eps) * Real.exp (eps * (2-eps) * (ell x-ell0)) * ell1 x)
      (eps * (2-eps) * Real.exp (eps * (2-eps) * (ell w-ell0)) *
        (eps * (2-eps) * (ell1 w) ^ 2 + ell2)) S w := by
  have hJ := rrP_inverseJacobian_derivative (eps := eps) (ell0 := ell0) hell
  convert (hJ.const_mul (eps*(2-eps))).mul hell1 using 1
  ring

/-- Graph node P:region-ii-epsilon-part-2-proposition#jacobian-derivatives
: both source bounds with their distinct
epsilon and epsilon-squared factors follow from the exact identities. -/
theorem rrP_inverseJacobian_bounds {eps J K ell1 ell2 : ℝ}
    (he0 : 0 ≤ eps) (he1 : eps ≤ 1) (hJ0 : 0 ≤ J) (hJK : J ≤ K) (hell1 : 0 ≤ ell1) :
    |eps * (2-eps) * J * ell1| ≤ 2 * K * eps * ell1 ∧
    |eps * (2-eps) * J * (eps * (2-eps) * ell1 ^ 2 + ell2)| ≤
      2 * K * (eps * |ell2| + 2 * eps ^ 2 * ell1 ^ 2) := by
  have hs0 : 0 ≤ eps * (2-eps) := mul_nonneg he0 (by linarith)
  have hs1 : eps * (2-eps) ≤ 2 * eps := by nlinarith [sq_nonneg eps]
  have hK0 : 0 ≤ K := hJ0.trans hJK
  have hcoef : eps * (2-eps) * J ≤ 2 * K * eps := by
    have hh := mul_le_mul hs1 hJK hJ0 (by positivity : 0 ≤ 2 * eps)
    nlinarith only [hh]
  constructor
  · rw [abs_of_nonneg (mul_nonneg (mul_nonneg hs0 hJ0) hell1)]
    exact mul_le_mul_of_nonneg_right hcoef hell1
  · have htri := abs_add_le (eps * (2-eps) * ell1 ^ 2) ell2
    rw [abs_of_nonneg (mul_nonneg hs0 (sq_nonneg ell1))] at htri
    rw [abs_mul, abs_of_nonneg (mul_nonneg hs0 hJ0)]
    calc
      _ ≤ (2 * K * eps) * (2 * eps * ell1 ^ 2 + |ell2|) := by
        apply mul_le_mul hcoef _ (abs_nonneg _) (by positivity)
        nlinarith [mul_le_mul_of_nonneg_right hs1 (sq_nonneg ell1)]
      _ = _ := by ring

end CriticalCollapse.Rrx294

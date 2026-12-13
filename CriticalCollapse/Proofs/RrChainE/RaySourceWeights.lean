module

public import CriticalCollapse.Proofs.RrChainE.RayRemainder
public import CriticalCollapse.Proofs.RrChainE.RayIntegration

@[expose] public section
namespace CriticalCollapse.RrChainE

/-- Graph node RM61-omega (EXTE-CLOSE §6.1, Integrand): the actual
source powers imply the common normalized error weight, and hence the
Ray-u remainder with power 1-alpha-eta. The source radius, incoming-radius
and scalar errors all remain separate inputs; no remainder is assumed.
This analytic lemma leaves their full graph supplier instantiation open. -/
theorem rm61omega_sourceRemainder {A B U eps c a alpha eta r rE p pE d dE : ℝ}
    (hA : 2 ≤ A) (hB : 0 ≤ B) (hU : 0 < U) (hU1 : U ≤ 1)
    (halpha : 0 ≤ alpha) (heta : 0 ≤ eta) (hrho : 0 ≤ 2-alpha-eta)
    (hmargin : 2-alpha ≤ a+1)
    (he0 : 0 ≤ eps) (he1 : eps ≤ 1) (hc : |c| ≤ 1)
    (hr : |r-U/2| ≤ A*U^(a+2)) (hp : |p-c/U| ≤ A*U^(1-alpha))
    (hd : |d-1/2| ≤ A*U^(a+1)) (hd0 : A⁻¹ ≤ d) (hdE0 : A⁻¹ ≤ dE)
    (hrdiff : |rE-r| ≤ B*eps*U^(3-eta))
    (hpdiff : |pE-(1-eps)*p| ≤ B*eps*U^(1-alpha-eta))
    (hddiff : |dE-d| ≤ B*eps*U^(2-eta)) :
    |rE*pE^2/dE-r*p^2/d+eps*(2-eps)*c^2/U| ≤
      (3*(2*A+B+2)^3+(2*A+B+2)^5)*(B+2*A)*eps*U^(1-alpha-eta) := by
  have hA0 : 0 ≤ A := by linarith only [hA]
  have hpw (s t : ℝ) (hst : t ≤ s) : U^s ≤ U^t :=
    Real.rpow_le_rpow_of_exponent_ge hU hU1 hst
  have hdiv (t : ℝ) : U^t/U = U^(t-1) := by
    rw [Real.rpow_sub hU,Real.rpow_one]
  have hmul (t : ℝ) : U*U^t = U^(t+1) := by
    rw [Real.rpow_add hU,Real.rpow_one]
    ring
  have hrn : |r/U-1/2| ≤ A*U^(2-alpha-eta) := by
    have heq : r/U-1/2 = (r-U/2)/U := by field_simp
    rw [heq,abs_div,abs_of_pos hU]
    calc
      _ ≤ (A*U^(a+2))/U := div_le_div_of_nonneg_right hr hU.le
      _ = A*U^(a+1) := by rw [mul_div_assoc,hdiv]; congr 2; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hpw _ _ (by linarith only [hmargin,heta])) hA0
  have hpn : |U*p-c| ≤ A*U^(2-alpha-eta) := by
    have heq : U*p-c = U*(p-c/U) := by field_simp
    rw [heq,abs_mul,abs_of_pos hU]
    calc
      _ ≤ U*(A*U^(1-alpha)) := mul_le_mul_of_nonneg_left hp hU.le
      _ = A*U^(2-alpha) := by rw [mul_left_comm,hmul]; congr 2; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hpw _ _ (by linarith only [heta])) hA0
  have hdn : |d-1/2| ≤ A*U^(2-alpha-eta) := hd.trans
    (mul_le_mul_of_nonneg_left (hpw _ _ (by linarith only [hmargin,heta])) hA0)
  have hrEn : |rE/U-r/U| ≤ B*eps*U^(2-alpha-eta) := by
    rw [← sub_div,abs_div,abs_of_pos hU]
    calc
      _ ≤ (B*eps*U^(3-eta))/U := div_le_div_of_nonneg_right hrdiff hU.le
      _ = B*eps*U^(2-eta) := by rw [mul_div_assoc,hdiv]; congr 2; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hpw _ _ (by linarith only [halpha]))
        (mul_nonneg hB he0)
  have hpEn : |U*pE-(1-eps)*(U*p)| ≤ B*eps*U^(2-alpha-eta) := by
    rw [show U*pE-(1-eps)*(U*p) = U*(pE-(1-eps)*p) by ring,abs_mul,abs_of_pos hU]
    calc
      _ ≤ U*(B*eps*U^(1-alpha-eta)) := mul_le_mul_of_nonneg_left hpdiff hU.le
      _ = B*eps*U^(2-alpha-eta) := by rw [mul_left_comm,hmul]; congr 2; ring
  have hdEn : |dE-d| ≤ B*eps*U^(2-alpha-eta) := hddiff.trans
    (mul_le_mul_of_nonneg_left (hpw _ _ (by linarith only [halpha])) (mul_nonneg hB he0))
  have h := rm61omega_scaledRemainder hA hB hU (Real.rpow_nonneg hU.le _)
    (Real.rpow_le_one hU.le hU1 hrho) he0 he1 hc hrn hpn hdn hd0 hdE0 hrEn hpEn hdEn
  have hid : U^(2-alpha-eta)/U = U^(1-alpha-eta) := by
    rw [hdiv]; congr 1; ring
  simpa only [mul_div_assoc,hid] using h

end CriticalCollapse.RrChainE

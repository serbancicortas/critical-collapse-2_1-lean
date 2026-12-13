module

public import CriticalCollapse.Proofs.RiEps.Bondi
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
namespace CriticalCollapse.RiEps

/-- Graph node RIE-B01 (RIEPS-CLOSE §5.4, I-j for j=1): the improved-r
I4 weight implies the precise Bondi scalar target. The factor r/U is retained
until the last inequality, so the bound also holds at the centre r=0. -/
theorem scalarDifference_weight_conversion {r U V X s theta : ℝ}
    (hr : 0 ≤ r) (hrU : r ≤ U) (hU : 0 < U) (hV : 0 < V)
    (hX : 1 ≤ X) (hXV : X = U/V) (ht : 0 ≤ theta) :
    r^2*U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2)*X^(s+theta) ≤
      r*X^(s+(1:ℝ)/2+4*theta) := by
  have hx : 0 < X := by linarith
  have hu : U^(-(1:ℝ)/2) = U^((1:ℝ)/2)/U := by
    convert Real.rpow_sub_one hU.ne' ((1:ℝ)/2) using 1
    norm_num
  have hv : V^(-(1:ℝ)/2) = (V^((1:ℝ)/2))⁻¹ := by
    convert Real.rpow_neg hV.le ((1:ℝ)/2) using 1
    norm_num
  have hweight : U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2) = X^((1:ℝ)/2)/U := by
    rw [hXV, Real.div_rpow hU.le hV.le, hu, hv]
    ring
  have hpower : X^((1:ℝ)/2)*X^(s+theta) = X^(s+(1:ℝ)/2+theta) := by
    rw [← Real.rpow_add hx]
    congr 1
    ring
  have hrad : r^2/U ≤ r := by
    apply (div_le_iff₀ hU).2
    nlinarith [mul_le_mul_of_nonneg_left hrU hr]
  calc
    _ = (r^2/U)*X^(s+(1:ℝ)/2+theta) := by
      calc
        _ = r^2*(U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2))*X^(s+theta) := by ring
        _ = r^2*(X^((1:ℝ)/2)/U)*X^(s+theta) := by rw [hweight]
        _ = (r^2/U)*(X^((1:ℝ)/2)*X^(s+theta)) := by ring
        _ = _ := by rw [hpower]
    _ ≤ r*X^(s+(1:ℝ)/2+theta) := mul_le_mul_of_nonneg_right hrad (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hX (by linarith)) hr

/-- Graph node RIE-B01 (RIEPS-CLOSE §5.4, I-j for j=1): the paired radial
scalar difference follows from I4, the first-radius difference and the
background scalar jet. This auxiliary algebra theorem preserves the
vanishing factor r and the source theta loss. -/
theorem bondiScalarFirstDifference_weighted
    {a ae p pe r U V X s theta eps B M : ℝ}
    (hp : 1/4 ≤ p) (hpe : 1/4 ≤ pe)
    (hr : 0 ≤ r) (hrU : r ≤ U) (hU : 0 < U) (hV : 0 < V)
    (hX : 1 ≤ X) (hXV : X = U/V) (ht : 0 < theta) (ht1 : theta ≤ 1)
    (he0 : 0 ≤ eps) (he1 : eps ≤ 1) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (ha : |a| ≤ B*U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2))
    (hA : |ae-(1-eps)*a| ≤
      M*eps*theta⁻¹*r^2*U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2)*X^(s+theta))
    (hpDiff : |pe-p| ≤ B*eps*r^2*X^(s+theta)) :
    |ae/pe-(1-eps)*(a/p)| ≤
      (4*M+16*B^2)*eps*theta⁻¹*r*X^(s+(1:ℝ)/2+4*theta) := by
  have hti : 1 ≤ theta⁻¹ := (one_le_inv₀ ht).2 ht1
  have heabs : |1-eps| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
  have has : |(1-eps)*a| ≤ B*U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2) := by
    rw [abs_mul]
    calc
      _ ≤ 1*|a| := mul_le_mul_of_nonneg_right heabs (abs_nonneg a)
      _ ≤ _ := by simpa using ha
  have h := (bondiQuotientDifference (a := (1-eps)*a) (ae := ae) hp hpe).2
  have hw := scalarDifference_weight_conversion (s := s) hr hrU hU hV hX hXV ht.le
  calc
    _ = |ae/pe-((1-eps)*a)/p| := by congr 1; ring
    _ ≤ 4*|ae-(1-eps)*a|+16*|(1-eps)*a| *|pe-p| := h
    _ ≤ 4*(M*eps*theta⁻¹*r^2*U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2)*X^(s+theta)) +
        16*(B*U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2))*(B*eps*r^2*X^(s+theta)) := by gcongr
    _ ≤ 4*(M*eps*theta⁻¹*r^2*U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2)*X^(s+theta)) +
        16*(B*U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2))*(B*eps*r^2*X^(s+theta))*theta⁻¹ :=
      add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hti)
    _ = (4*M+16*B^2)*eps*theta⁻¹*
        (r^2*U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2)*X^(s+theta)) := by ring
    _ ≤ _ := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hw
        (by positivity : 0 ≤ (4*M+16*B^2)*eps*theta⁻¹)

end CriticalCollapse.RiEps

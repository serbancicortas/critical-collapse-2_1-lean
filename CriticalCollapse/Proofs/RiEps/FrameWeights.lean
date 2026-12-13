module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.RiEps

/-- Graph node RIE-BCU ( §4): the exact cubic
normal form has a uniform cubic majorant. Here K=Tb-bA and
J=TK-KA-b²DA are the coefficients in the source frame conversion. -/
theorem bondiFrame_cubic_bound
    {M b K J f1 f2 f3 f4 f5 f6 f7 : ℝ}
    (hM : 1 ≤ M) (hb : |b| ≤ 1) (hK : |K| ≤ 3*M)
    (hJ : |J| ≤ 15*M^2)
    (h1 : |f1| ≤ M) (h2 : |f2| ≤ M) (h3 : |f3| ≤ M)
    (h4 : |f4| ≤ M) (h5 : |f5| ≤ M) (h6 : |f6| ≤ M) (h7 : |f7| ≤ M) :
    |f1+3*b*f2+3*b^2*f3+b^3*f4+3*K*f5+3*b*K*f6+J*f7| ≤ 41*M^3 := by
  have hM0 : 0 ≤ M := by linarith only [hM]
  have hMsq : M ≤ M^2 := by nlinarith only [mul_nonneg hM0 (sub_nonneg.mpr hM)]
  have hMcube : M^2 ≤ M^3 := by
    nlinarith only [mul_nonneg (sq_nonneg M) (sub_nonneg.mpr hM)]
  calc
    _ ≤ |f1|+3*|b| *|f2|+3*|b|^2*|f3|+|b|^3*|f4|+
        3*|K| *|f5|+3*|b| *|K| *|f6|+|J| *|f7| := by
      have ha := abs_add_le (f1+3*b*f2+3*b^2*f3+b^3*f4+3*K*f5+3*b*K*f6) (J*f7)
      have hc := abs_add_le (f1+3*b*f2+3*b^2*f3+b^3*f4+3*K*f5) (3*b*K*f6)
      have hd := abs_add_le (f1+3*b*f2+3*b^2*f3+b^3*f4) (3*K*f5)
      have he := abs_add_le (f1+3*b*f2+3*b^2*f3) (b^3*f4)
      have hf := abs_add_le (f1+3*b*f2) (3*b^2*f3)
      have hg := abs_add_le f1 (3*b*f2)
      simp only [abs_mul,abs_pow,show |(3:ℝ)| = 3 by norm_num] at ha hc hd he hf hg
      linarith only [ha,hc,hd,he,hf,hg]
    _ ≤ M+3*1*M+3*1^2*M+1^3*M+3*(3*M)*M+3*1*(3*M)*M+(15*M^2)*M := by gcongr
    _ = 8*M+18*M^2+15*M^3 := by ring
    _ ≤ 41*M^3 := by nlinarith only [hMsq,hMcube]

/-- Graph node RIE-BCU ( §4): cubing the common
frame majorant gives exactly the registered coarse coordinate weight. -/
theorem bondiFrame_cubic_weight {C U X s : ℝ} (hU : 0 < U) (hX : 0 < X) :
    (C*U^(-3 : ℝ)*X^(s+3))^3 = C^3*U^(-9 : ℝ)*X^(3*s+9) := by
  rw [mul_pow,mul_pow,← Real.rpow_mul_natCast hU.le,← Real.rpow_mul_natCast hX.le]
  congr 2 <;> ring

end CriticalCollapse.RiEps

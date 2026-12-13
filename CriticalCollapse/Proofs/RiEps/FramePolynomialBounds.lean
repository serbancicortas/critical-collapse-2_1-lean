module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.RiEps

/-- Graph node RIE-BCU ( §4): simultaneous
numerical bounds for all six coordinate conversion polynomials of
positive u-order through total order three. The differentiated variable
coefficients, including DK and J, remain in the polynomials. -/
theorem bondiFrame_coordinate_polynomials_bound
    {M b d e K DK J f10 f20 f30 f01 f11 f21 f02 f12 f03 : ℝ}
    (hM : 1 ≤ M) (hb : |b| ≤ 1) (hd : |d| ≤ M) (he : |e| ≤ M)
    (hK : |K| ≤ 3*M) (hDK : |DK| ≤ 5*M^2) (hJ : |J| ≤ 16*M^2)
    (h10 : |f10| ≤ M) (h20 : |f20| ≤ M) (h30 : |f30| ≤ M)
    (h01 : |f01| ≤ M) (h11 : |f11| ≤ M) (h21 : |f21| ≤ M)
    (h02 : |f02| ≤ M) (h12 : |f12| ≤ M) (h03 : |f03| ≤ M) :
    |f01+b*f10| ≤ 64*M^3 ∧
    |f11+d*f10+b*f20| ≤ 64*M^3 ∧
    |f21+e*f10+2*d*f20+b*f30| ≤ 64*M^3 ∧
    |f02+2*b*f11+b^(2:ℕ)*f20+K*f10| ≤ 64*M^3 ∧
    |f12+2*d*f11+2*b*f21+2*b*d*f20+b^(2:ℕ)*f30+DK*f10+K*f20| ≤ 64*M^3 ∧
    |f03+3*b*f12+3*b^(2:ℕ)*f21+b^(3:ℕ)*f30+3*K*f11+3*b*K*f20+J*f10| ≤ 64*M^3 := by
  have hM0 : 0 ≤ M := by linarith only [hM]
  have hM2 : M ≤ M^2 := by nlinarith only [mul_nonneg hM0 (sub_nonneg.mpr hM)]
  have hM3 : M^2 ≤ M^3 := by
    nlinarith only [mul_nonneg (sq_nonneg M) (sub_nonneg.mpr hM)]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · calc
      _ ≤ |f01|+|b| *|f10| := by
        simpa only [abs_mul,abs_pow,show |(2:ℝ)| = 2 by norm_num,
          show |(3:ℝ)| = 3 by norm_num] using ((abs_add_le (f01) (b*f10)).trans (add_le_add (le_refl |f01|) (le_refl |b*f10|)))
      _ ≤ M+1*M := by gcongr
      _ ≤ _ := by nlinarith only [hM2,hM3,show 0 ≤ M^3 by positivity]
  · calc
      _ ≤ |f11|+|d| *|f10|+|b| *|f20| := by
        simpa only [abs_mul,abs_pow,show |(2:ℝ)| = 2 by norm_num,
          show |(3:ℝ)| = 3 by norm_num] using ((abs_add_le (f11+d*f10) (b*f20)).trans (add_le_add ((abs_add_le (f11) (d*f10)).trans (add_le_add (le_refl |f11|) (le_refl |d*f10|))) (le_refl |b*f20|)))
      _ ≤ M+M*M+1*M := by gcongr
      _ ≤ _ := by nlinarith only [hM2,hM3,show 0 ≤ M^3 by positivity]
  · calc
      _ ≤ |f21|+|e| *|f10|+2*|d| *|f20|+|b| *|f30| := by
        simpa only [abs_mul,abs_pow,show |(2:ℝ)| = 2 by norm_num,
          show |(3:ℝ)| = 3 by norm_num] using ((abs_add_le (f21+e*f10+2*d*f20) (b*f30)).trans (add_le_add ((abs_add_le (f21+e*f10) (2*d*f20)).trans (add_le_add ((abs_add_le (f21) (e*f10)).trans (add_le_add (le_refl |f21|) (le_refl |e*f10|))) (le_refl |2*d*f20|))) (le_refl |b*f30|)))
      _ ≤ M+M*M+2*M*M+1*M := by gcongr
      _ ≤ _ := by nlinarith only [hM2,hM3,show 0 ≤ M^3 by positivity]
  · calc
      _ ≤ |f02|+2*|b| *|f11|+|b|^2*|f20|+|K| *|f10| := by
        simpa only [abs_mul,abs_pow,show |(2:ℝ)| = 2 by norm_num,
          show |(3:ℝ)| = 3 by norm_num] using ((abs_add_le (f02+2*b*f11+b^(2:ℕ)*f20) (K*f10)).trans (add_le_add ((abs_add_le (f02+2*b*f11) (b^(2:ℕ)*f20)).trans (add_le_add ((abs_add_le (f02) (2*b*f11)).trans (add_le_add (le_refl |f02|) (le_refl |2*b*f11|))) (le_refl |b^(2:ℕ)*f20|))) (le_refl |K*f10|)))
      _ ≤ M+2*1*M+1^2*M+(3*M)*M := by gcongr
      _ ≤ _ := by nlinarith only [hM2,hM3,show 0 ≤ M^3 by positivity]
  · calc
      _ ≤ |f12|+2*|d| *|f11|+2*|b| *|f21|+2*|b| *|d| *|f20|+|b|^2*|f30|+|DK| *|f10|+|K| *|f20| := by
        simpa only [abs_mul,abs_pow,show |(2:ℝ)| = 2 by norm_num,
          show |(3:ℝ)| = 3 by norm_num] using ((abs_add_le (f12+2*d*f11+2*b*f21+2*b*d*f20+b^(2:ℕ)*f30+DK*f10) (K*f20)).trans (add_le_add ((abs_add_le (f12+2*d*f11+2*b*f21+2*b*d*f20+b^(2:ℕ)*f30) (DK*f10)).trans (add_le_add ((abs_add_le (f12+2*d*f11+2*b*f21+2*b*d*f20) (b^(2:ℕ)*f30)).trans (add_le_add ((abs_add_le (f12+2*d*f11+2*b*f21) (2*b*d*f20)).trans (add_le_add ((abs_add_le (f12+2*d*f11) (2*b*f21)).trans (add_le_add ((abs_add_le (f12) (2*d*f11)).trans (add_le_add (le_refl |f12|) (le_refl |2*d*f11|))) (le_refl |2*b*f21|))) (le_refl |2*b*d*f20|))) (le_refl |b^(2:ℕ)*f30|))) (le_refl |DK*f10|))) (le_refl |K*f20|)))
      _ ≤ M+2*M*M+2*1*M+2*1*M*M+1^2*M+(5*M^2)*M+(3*M)*M := by gcongr
      _ ≤ _ := by nlinarith only [hM2,hM3,show 0 ≤ M^3 by positivity]
  · calc
      _ ≤ |f03|+3*|b| *|f12|+3*|b|^2*|f21|+|b|^3*|f30|+3*|K| *|f11|+3*|b| *|K| *|f20|+|J| *|f10| := by
        simpa only [abs_mul,abs_pow,show |(2:ℝ)| = 2 by norm_num,
          show |(3:ℝ)| = 3 by norm_num] using ((abs_add_le (f03+3*b*f12+3*b^(2:ℕ)*f21+b^(3:ℕ)*f30+3*K*f11+3*b*K*f20) (J*f10)).trans (add_le_add ((abs_add_le (f03+3*b*f12+3*b^(2:ℕ)*f21+b^(3:ℕ)*f30+3*K*f11) (3*b*K*f20)).trans (add_le_add ((abs_add_le (f03+3*b*f12+3*b^(2:ℕ)*f21+b^(3:ℕ)*f30) (3*K*f11)).trans (add_le_add ((abs_add_le (f03+3*b*f12+3*b^(2:ℕ)*f21) (b^(3:ℕ)*f30)).trans (add_le_add ((abs_add_le (f03+3*b*f12) (3*b^(2:ℕ)*f21)).trans (add_le_add ((abs_add_le (f03) (3*b*f12)).trans (add_le_add (le_refl |f03|) (le_refl |3*b*f12|))) (le_refl |3*b^(2:ℕ)*f21|))) (le_refl |b^(3:ℕ)*f30|))) (le_refl |3*K*f11|))) (le_refl |3*b*K*f20|))) (le_refl |J*f10|)))
      _ ≤ M+3*1*M+3*1^2*M+1^3*M+3*(3*M)*M+3*1*(3*M)*M+(16*M^2)*M := by gcongr
      _ ≤ _ := by nlinarith only [hM2,hM3,show 0 ≤ M^3 by positivity]

end CriticalCollapse.RiEps

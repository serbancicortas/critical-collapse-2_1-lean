module

public import CriticalCollapse.Proofs.Remainder.ExteriorQuotients
public import CriticalCollapse.Proofs.Remainder.ChartWeights

@[expose] public section
namespace CriticalCollapse.Remainder

/-- EXT-BOOT, EXTE-CLOSE §3.3, d5–d7: the normalized
first-order scalar forcing has exactly one unsuppressed radius-slope
coupling. Here x is the positive incoming scale, t=x^(q+1), and
w=epsilon*x^(-eta). This purely algebraic helper assumes no small
relative radius error and retains the same coordinate label. -/
theorem exterior_boot_scalar_source {x t w σ S AR AU X4 r rE u uE v vE fU fV k : ℝ}
    (hx : 0 < x) (hS : 0 < S) (ht : 0 ≤ t) (hw : 0 ≤ w) (hσ : 0 ≤ σ)
    (hAR : 0 ≤ AR) (hAU : 0 ≤ AU) (hX4 : 0 ≤ X4)
    (hr : x/S ≤ r) (hrE : x/S ≤ rE)
    (hu : |u| ≤ S) (hv : |v| ≤ S*x*t)
    (hfU : |fU| ≤ S/x) (hfV : |fV| ≤ S*t) (hk : |k| ≤ 1)
    (hR : |rE-r| ≤ AR*σ*w*x) (hU : |uE-u| ≤ AU*σ*w)
    (hV : |vE-v| ≤ X4*w*x*t) :
    |(-k)*((uE/rE-u/r)*fV+(vE/rE-v/r)*fU)| ≤
      (S^2*X4+σ*(S^2*AU+2*S^4*AR))*w*t/x := by
  have hL : 0 < x/S := div_pos hx hS
  have ha := exterior_quotient_difference hL hr hrE
    (show |(1:ℝ)| ≤ 1 by norm_num) hS.le
    (show 0 ≤ AU*σ*w by positivity) (show 0 ≤ AR*σ*w*x by positivity) hu
    (by simpa only [one_mul] using hU) hR
  simp only [one_mul] at ha
  have hb := exterior_quotient_difference hL hr hrE
    (show |(1:ℝ)| ≤ 1 by norm_num) (show 0 ≤ S*x*t by positivity)
    (show 0 ≤ X4*w*x*t by positivity) (show 0 ≤ AR*σ*w*x by positivity) hv
    (by simpa only [one_mul] using hV) hR
  simp only [one_mul] at hb
  have ha' : |uE/rE-u/r| ≤ (S*AU+S^3*AR)*σ*w/x := by
    apply ha.trans_eq
    field_simp <;> ring
  have hb' : |vE/rE-v/r| ≤ (S*X4+S^3*AR*σ)*w*t := by
    apply hb.trans_eq
    field_simp <;> ring
  have h1 := mul_le_mul ha' hfV (abs_nonneg fV)
    (show 0 ≤ (S*AU+S^3*AR)*σ*w/x by positivity)
  have h2 := mul_le_mul hb' hfU (abs_nonneg fU)
    (show 0 ≤ (S*X4+S^3*AR*σ)*w*t by positivity)
  rw [← abs_mul] at h1 h2
  have H : |(uE/rE-u/r)*fV+(vE/rE-v/r)*fU| ≤
      (S^2*X4+σ*(S^2*AU+2*S^4*AR))*w*t/x := by
    apply (abs_add_le _ _).trans
    apply (add_le_add h1 h2).trans_eq
    ring
  rw [abs_mul,abs_neg]
  exact (mul_le_mul_of_nonneg_right hk (abs_nonneg _)).trans (by simpa only [one_mul] using H)

/-- EXT-BOOT, EXTE-CLOSE §3.4, b1/b2: the two square-root
transport sources retain their different scalar couplings. The
incoming source gains sigma on the u-scalar term; the outgoing
source retains its V-scalar term until the final weight conversion. -/
theorem exterior_boot_scalar_factor_sources
    {x t w σ S AR AU X1 X2 X4 r rE u uE v vE fU fV k dU dV F : ℝ}
    (hx : 0 < x) (hS : 0 < S) (ht : 0 ≤ t) (hw : 0 ≤ w) (hσ : 0 ≤ σ)
    (hAR : 0 ≤ AR) (hAU : 0 ≤ AU) (hX4 : 0 ≤ X4)
    (hr : x/S ≤ r) (hrE : x/S ≤ rE)
    (hu : |u| ≤ S) (huE : |uE| ≤ S) (hv : |v| ≤ S*x*t) (hvE : |vE| ≤ S*x*t)
    (hfU : |fU| ≤ S/x) (hfV : |fV| ≤ S*t) (hk : |k| ≤ 1)
    (hR : |rE-r| ≤ AR*σ*w*x) (hU : |uE-u| ≤ AU*σ*w)
    (hV : |vE-v| ≤ X4*w*x*t)
    (hdU : |dU| ≤ X2*σ*w/x) (hdV : |dV| ≤ X1*w*t)
    (hF : F = (-k)*((uE/rE-u/r)*fV+(vE/rE-v/r)*fU)) :
    |F-(vE/rE)*dU| ≤
      (S^2*X4+σ*(S^2*AU+2*S^4*AR+S^2*X2))*w*t/x ∧
    |F-(uE/rE)*dV| ≤
      (S^2*X4+σ*(S^2*AU+2*S^4*AR)+S^2*X1)*w*t/x := by
  have hF' := exterior_boot_scalar_source hx hS ht hw hσ hAR hAU hX4
    hr hrE hu hv hfU hfV hk hR hU hV
  rw [← hF] at hF'
  have hrE0 : 0 < rE := (div_pos hx hS).trans_le hrE
  have hvRatio : |vE/rE| ≤ S^2*t := by
    rw [abs_div,abs_of_pos hrE0]
    apply (div_le_div₀ (show 0 ≤ S*x*t by positivity) hvE (div_pos hx hS) hrE).trans_eq
    field_simp <;> ring
  have huRatio : |uE/rE| ≤ S^2/x := by
    rw [abs_div,abs_of_pos hrE0]
    apply (div_le_div₀ hS.le huE (div_pos hx hS) hrE).trans_eq
    field_simp <;> ring
  have h1 := mul_le_mul hvRatio hdU (abs_nonneg dU) (show 0 ≤ S^2*t by positivity)
  have h2 := mul_le_mul huRatio hdV (abs_nonneg dV) (show 0 ≤ S^2/x by positivity)
  rw [← abs_mul] at h1 h2
  constructor
  · apply (abs_sub _ _).trans
    apply (add_le_add hF' h1).trans_eq
    ring
  · apply (abs_sub _ _).trans
    apply (add_le_add hF' h2).trans_eq
    ring

end CriticalCollapse.Remainder

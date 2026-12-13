module

public import CriticalCollapse.Proofs.Znorm186.H3Arithmetic

@[expose] public section
namespace CriticalCollapse.Znorm186

/-- Graph node C3X-H3: the exact three
operator rows close with the displayed Z3 coefficients. This is the
numerical step after the three actual source product estimates. -/
theorem c3xH3_rows_arithmetic {L l T Z : ℝ} (hL : 0 ≤ L) (hl : 16 ≤ l)
    (hLl : L ≤ l) (hT : 0 ≤ T) (hZ : 0 ≤ Z) :
    (6*(8*L*T+400*L^4)+270*l^5*(l+T+3*Z))+
      (3*(8*L*T+400*L^4)+108*l^3*(l+T+3*Z))+
      4*(3*(8*L*T+400*L^4)+162*l^2*(l+T+3*Z)) ≤
      1100*l^6+1100*l^5*T+3100*l^5*Z := by
  have hl0 : 0 ≤ l := by linarith
  have hl1 : 1 ≤ l := by linarith
  have hL4 : L^4 ≤ l^4 := pow_le_pow_left₀ hL hLl 4
  have hl25 : l^2 ≤ l^5 := by
    calc l^2 = l^2*1 := by ring
      _ ≤ l^2*l^3 := mul_le_mul_of_nonneg_left (one_le_pow₀ hl1) (sq_nonneg l)
      _ = l^5 := by ring
  have hl35 : l^3 ≤ l^5 := by
    calc l^3 = l^3*1 := by ring
      _ ≤ l^3*l^2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hl1) (pow_nonneg hl0 3)
      _ = l^5 := by ring
  have hc : 270*l^5+108*l^3+648*l^2 ≤ 1026*l^5 := by linarith
  have hsmall : 8400*L^4 ≤ 74*l^6 := by
    have hl2 : 256 ≤ l^2 := by nlinarith
    have hh := mul_nonneg (pow_nonneg hl0 4) (show 0 ≤ 74*l^2-8400 by linarith)
    nlinarith
  have ht : 168*L ≤ 74*l^5 := by
    have hl4 : (16:ℝ)^4 ≤ l^4 := pow_le_pow_left₀ (by norm_num) hl 4
    norm_num at hl4
    have hh := mul_nonneg hl0 (show 0 ≤ 74*l^4-168 by linarith)
    nlinarith
  have hprod := mul_le_mul_of_nonneg_right hc (show 0 ≤ l+T+3*Z by positivity)
  have htop := mul_le_mul_of_nonneg_right ht hT
  nlinarith [mul_nonneg (pow_nonneg hl0 5) hZ]

end CriticalCollapse.Znorm186

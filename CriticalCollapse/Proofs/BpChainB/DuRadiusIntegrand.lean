module

public import CriticalCollapse.Proofs.BpChainB.RadiusConeProducts

@[expose] public section
namespace CriticalCollapse.BpChainB

/-- BP-PERT-a#du-r,: telescope the actual
radius-wave integrand, using the positive perturbed derivative and the
background radius/lapse bounds. -/
theorem radius_wave_integrand_le {rl gl vl r g v e z gamma : ℝ}
    (hvl : 0 ≤ vl) (hvle : vl ≤ e/2) (hr : 0 ≤ r) (hrz : r ≤ z)
    (hg : 0 ≤ g) (hgG : g ≤ Real.exp (1/2)*gamma) (hz : 0 ≤ z) :
    |rl*gl*vl-r*g*v| ≤ (e*|rl*gl-r*g|)/2+
      Real.exp (1/2)*z*gamma*|vl-v| := by
  have hp : r*g ≤ z*(Real.exp (1/2)*gamma) := mul_le_mul hrz hgG hg hz
  have hh := abs_add_le ((rl*gl-r*g)*vl) (r*g*(vl-v))
  have hid : rl*gl*vl-r*g*v = (rl*gl-r*g)*vl+r*g*(vl-v) := by ring
  rw [← hid,abs_mul,abs_mul,abs_of_nonneg hvl,abs_of_nonneg (mul_nonneg hr hg)] at hh
  have h1 := mul_le_mul_of_nonneg_left hvle (abs_nonneg (rl*gl-r*g))
  have h2 := mul_le_mul_of_nonneg_right hp (abs_nonneg (vl-v))
  nlinarith only [hh,h1,h2]

/-- BP-PERT-a#du-r,: the six actual
integrand contributions converted to the a4 cone weight. The hypotheses
are scalar evaluations of a1, a6 and F3/F8b/F8c; this is an algebraic helper. -/
theorem radius_six_integrand_bound {p : ℕ} {L U A z gamma b s x lam t F D P : ℝ}
    (hL : 0 < L) (hU : 0 < U) (hA : 0 ≤ A) (hz : 0 < z) (hzU : z ≤ U)
    (hg : 0 ≤ gamma) (hx : 0 ≤ x) (hs : 0 ≤ s) (ht : 0 ≤ t) (hb : 0 ≤ b)
    (hF3 : Real.exp (-b) ≤ z^2/U^2)
    (hF8b : z*gamma*Real.exp (-b)*x ≤
      (16*Real.sqrt (2*A)/L)*s*z^(1/2 : ℝ)*gamma*Real.exp (-b/2))
    (hF8c : Real.exp (-b)*(z*gamma)^(3/2 : ℝ) ≤
      U*Real.sqrt (2*A)*Real.exp (-b/2)*z^(1/2 : ℝ)*gamma)
    (hF : F ≤ P/2+Real.exp (1/2)*z*gamma*D)
    (hD : D ≤ M1 L*|lam| *t^(p+1)*Real.exp (-b)*x+200*lam^2*t^(2*p+1))
    (hP : P ≤ 2*M1 L*|lam| *t^(p+2)*gamma*Real.exp (-2*b)*x +
      400*lam^2*t^(2*p+2)*gamma*Real.exp (-b) +
      4200*Real.sqrt L*|lam| *t^(p+1)*Real.exp (-b)*(z*gamma)^(3/2 : ℝ) +
      200*lam^2*t^(2*p+1)*z*gamma) :
    let H := Real.exp (-b/2)*z^(1/2 : ℝ)*gamma
    F ≤ (16*Real.sqrt (2*A)*M1 L/(L*U)*s*|lam| *H)*t^(p+2) +
      (200*lam^2*gamma)*t^(2*p+2) +
      (2100*Real.sqrt L*U*Real.sqrt (2*A)*|lam| *H)*t^(p+1) +
      (100*U*lam^2*gamma)*t^(2*p+1) +
      (16*Real.exp (1/2)*Real.sqrt (2*A)*M1 L/L*s*|lam| *H)*t^(p+1) +
      (200*Real.exp (1/2)*U*lam^2*gamma)*t^(2*p+1) := by
  dsimp only
  have hM : 0 ≤ M1 L := by unfold M1; positivity
  have hfirst := radius_cone_first_term hL hU hA hz hzU hg hx hs hF3 hF8b
  have he : Real.exp (-b) ≤ 1 := by simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (neg_nonpos.mpr hb)
  have h1 := mul_le_mul_of_nonneg_left hfirst (show 0 ≤ M1 L*|lam| *t^(p+2) by positivity)
  have h2 := mul_le_mul_of_nonneg_left he (show 0 ≤ 200*lam^2*gamma*t^(2*p+2) by positivity)
  have h3 := mul_le_mul_of_nonneg_left hF8c (show 0 ≤ 2100*Real.sqrt L*|lam| *t^(p+1) by positivity)
  have h4 := mul_le_mul_of_nonneg_right hzU (show 0 ≤ 100*lam^2*gamma*t^(2*p+1) by positivity)
  have h5 := mul_le_mul_of_nonneg_left hF8b (show 0 ≤ Real.exp (1/2)*M1 L*|lam| *t^(p+1) by positivity)
  have h6 := mul_le_mul_of_nonneg_right hzU (show 0 ≤ 200*Real.exp (1/2)*lam^2*gamma*t^(2*p+1) by positivity)
  have hd := mul_le_mul_of_nonneg_left hD (show 0 ≤ Real.exp (1/2)*z*gamma by positivity)
  simp only [div_eq_mul_inv] at *
  norm_num at *
  nlinarith only [hF,hP,hd,h1,h2,h3,h4,h5,h6]

end CriticalCollapse.BpChainB

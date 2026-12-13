module

public import CriticalCollapse.Proofs.BpChainB.RadiusConeProducts
public import CriticalCollapse.Proofs.BpChainB.RegionEnergy

@[expose] public section
namespace CriticalCollapse.BpChainB

/-- BP-PERT-a#du-phi,:
the small cone power is bounded by the source U-plus power. -/
theorem scalar_small_cone_power {p : ℕ} (hp : 2 ≤ p) {z U : ℝ}
    (hz : 0 < z) (hzU : z ≤ U) :
    z^(1/(10*p) : ℝ) ≤ (max 1 U)^(1/20 : ℝ) := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have ha : (1/(10*p) : ℝ) ≤ 1/20 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 10*p)).mpr
    linarith
  exact (Real.rpow_le_rpow hz.le (hzU.trans (le_max_right _ _)) (by positivity)).trans
    (Real.rpow_le_rpow_of_exponent_le (le_max_left 1 U) ha)

/-- BP-PERT-a#du-phi,:
one use of P2 and F1 converts the quadratic scalar weight into the source
linear lambda weight. The factor v^(3/4) is bounded by one. -/
theorem scalar_quadratic_weight {p : ℕ} (hp : 2 ≤ p)
    {U A z gamma b lam v : ℝ}
    (hz : 0 < z) (hzU : z ≤ U) (hg : 0 ≤ gamma) (hA : 0 ≤ A)
    (hv : 0 ≤ v) (hv1 : v ≤ 1)
    (hP2 : |lam| *v^(p+1/4 : ℝ) ≤
      Real.exp (-b)*z^(1/2+1/(10*p) : ℝ)*Real.sqrt gamma)
    (hF1 : Real.exp (-b)*gamma ≤ 2*A) :
    lam^2*v^(2*p+2)*Real.sqrt (z*gamma)/z ≤
      2*A*U*(max 1 U)^(1/20 : ℝ)*(|lam| *v^(p+1)/z) := by
  have hsq : Real.sqrt z*Real.sqrt z = z := Real.mul_self_sqrt hz.le
  have hpow : z^(1/2+1/(10*p) : ℝ)*Real.sqrt (z*gamma) =
      z*z^(1/(10*p) : ℝ)*Real.sqrt gamma := by
    rw [Real.rpow_add hz,← Real.sqrt_eq_rpow,Real.sqrt_mul hz.le]
    calc
      _ = (Real.sqrt z*Real.sqrt z)*z^(1/(10*p) : ℝ)*Real.sqrt gamma := by ring
      _ = _ := by rw [hsq]
  have hvpow : v^(p+1/4 : ℝ)*v^(p+7/4 : ℝ) = v^(2*p+2) := by
    rw [← Real.rpow_add' hv (by positivity : (p+1/4 : ℝ)+(p+7/4 : ℝ) ≠ 0)]
    rw [show (p+1/4 : ℝ)+(p+7/4 : ℝ) = (2*p+2 : ℕ) by push_cast; ring,Real.rpow_natCast]
  have hvsplit : v^(p+7/4 : ℝ) = v^(p+1)*v^(3/4 : ℝ) := by
    rw [← Real.rpow_natCast v (p+1),← Real.rpow_add' hv (by positivity : ((p+1 : ℕ) : ℝ)+(3/4 : ℝ) ≠ 0)]
    congr 1
    push_cast
    ring
  have hh := mul_le_mul_of_nonneg_right hP2
    (show 0 ≤ |lam| *v^(p+7/4 : ℝ)*Real.sqrt (z*gamma)/z by positivity)
  have hleft : (|lam| *v^(p+1/4 : ℝ))*(|lam| *v^(p+7/4 : ℝ)*Real.sqrt (z*gamma)/z) =
      lam^2*v^(2*p+2)*Real.sqrt (z*gamma)/z := by
    calc
      _ = |lam|^2*(v^(p+1/4 : ℝ)*v^(p+7/4 : ℝ))*Real.sqrt (z*gamma)/z := by ring
      _ = _ := by rw [sq_abs,hvpow]
  rw [hleft] at hh
  have hright : (Real.exp (-b)*z^(1/2+1/(10*p) : ℝ)*Real.sqrt gamma)*
      (|lam| *v^(p+7/4 : ℝ)*Real.sqrt (z*gamma)/z) =
      (Real.exp (-b)*gamma)*z^(1/(10*p) : ℝ)*|lam| *v^(p+7/4 : ℝ) := by
    have hs := Real.sq_sqrt hg
    calc
      _ = Real.exp (-b)*(z^(1/2+1/(10*p) : ℝ)*Real.sqrt (z*gamma))*Real.sqrt gamma*|lam| *v^(p+7/4 : ℝ)/z := by ring
      _ = Real.exp (-b)*z*z^(1/(10*p) : ℝ)*(Real.sqrt gamma)^2*|lam| *v^(p+7/4 : ℝ)/z := by rw [hpow]; ring
      _ = _ := by rw [hs]; field_simp
  rw [hright,hvsplit] at hh
  have hupper : z^(1/(10*p) : ℝ)*v^(3/4 : ℝ)*z ≤ U*(max 1 U)^(1/20 : ℝ) := by
    have h1 := mul_le_mul (scalar_small_cone_power hp hz hzU)
      (Real.rpow_le_one hv hv1 (by norm_num : (0 : ℝ) ≤ 3/4))
      (Real.rpow_nonneg hv _) (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ max 1 U) _)
    have h2 := mul_le_mul h1 hzU hz.le (by positivity : 0 ≤ (max 1 U)^(1/20 : ℝ)*1)
    nlinarith only [h2]
  have hF := mul_le_mul_of_nonneg_right hF1
    (show 0 ≤ z^(1/(10*p) : ℝ)*|lam| *(v^(p+1)*v^(3/4 : ℝ)) by positivity)
  have hU := mul_le_mul_of_nonneg_left hupper
    (show 0 ≤ 2*A*(|lam| *v^(p+1)/z) by positivity)
  have heq : 2*A*(|lam| *v^(p+1)/z)*(z^(1/(10*p) : ℝ)*v^(3/4 : ℝ)*z) =
      2*A*z^(1/(10*p) : ℝ)*|lam| *(v^(p+1)*v^(3/4 : ℝ)) := by field_simp
  rw [heq] at hU
  nlinarith only [hh,hF,hU]

end CriticalCollapse.BpChainB

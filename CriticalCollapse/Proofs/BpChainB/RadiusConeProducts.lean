module

public import CriticalCollapse.Proofs.BpChainB.RefinedConstants
public import CriticalCollapse.Proofs.BpChainB.ConeEstimates

@[expose] public section
namespace CriticalCollapse.BpChainB

/-- BP-PERT-a#du-r,: the first radius
integrand is converted to the a4 weight using F3 and F8b. -/
theorem radius_cone_first_term {L U A z gamma b s x : ℝ}
    (hL : 0 < L) (hU : 0 < U) (hA : 0 ≤ A) (hz : 0 < z) (hzU : z ≤ U)
    (hg : 0 ≤ gamma) (hx : 0 ≤ x) (hs : 0 ≤ s)
    (hF3 : Real.exp (-b) ≤ z^2/U^2)
    (hF8b : z*gamma*Real.exp (-b)*x ≤
      (16*Real.sqrt (2*A)/L)*s*z^(1/2 : ℝ)*gamma*Real.exp (-b/2)) :
    gamma*Real.exp (-2*b)*x ≤
      (16*Real.sqrt (2*A)/(L*U))*s*(Real.exp (-b/2)*z^(1/2 : ℝ)*gamma) := by
  have hratio : Real.exp (-b)/z ≤ 1/U := by
    apply (div_le_iff₀ hz).mpr
    calc
      Real.exp (-b) ≤ z^2/U^2 := hF3
      _ ≤ (1/U)*z := by
        apply (div_le_iff₀ (sq_pos_of_pos hU)).mpr
        have hz2 := mul_le_mul_of_nonneg_left hzU hz.le
        field_simp
        nlinarith only [hz2,hzU]
  have hh := mul_le_mul hF8b hratio (div_nonneg (Real.exp_pos _).le hz.le) (by positivity)
  have he : Real.exp (-2*b) = Real.exp (-b)*Real.exp (-b) := by
    rw [← Real.exp_add]; congr 1; ring
  calc
    _ = (z*gamma*Real.exp (-b)*x)*(Real.exp (-b)/z) := by rw [he]; field_simp
    _ ≤ ((16*Real.sqrt (2*A)/L)*s*z^(1/2 : ℝ)*gamma*Real.exp (-b/2))*(1/U) := hh
    _ = _ := by ring

/--: the source half-integer power
is L times sqrt(L), including L=0. -/
theorem radius_L_three_halves {L : ℝ} (hL : 0 ≤ L) :
    L^(3/2 : ℝ) = L*Real.sqrt L := by
  rw [show (3/2 : ℝ) = 1 + 1/2 by norm_num,
    Real.rpow_add' hL (by norm_num : (1 : ℝ)+1/2 ≠ 0), Real.rpow_one,
    ← Real.sqrt_eq_rpow]

end CriticalCollapse.BpChainB

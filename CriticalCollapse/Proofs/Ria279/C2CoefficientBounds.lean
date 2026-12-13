module

public import CriticalCollapse.Proofs.Ria279.C2ForcingAlgebra

@[expose] public section
namespace CriticalCollapse.Ria279

/-- Graph node C2PHI-MAIN, E5 coefficient bounds (C2PHI-I L308–321):
H-r and the radius comparison control P,Q and the derivative of the
radius quotient. Both minimum forms are retained at their distinct uses. -/
theorem c2phiMain_coefficientBounds {R RG U X C e p q : ℝ}
    (hR : 0 < R) (hRG : 0 < RG) (hRGlo : 2*R/3 ≤ RG)
    (hU : 0 ≤ U) (hX : 0 ≤ X) (hC : 0 ≤ C)
    (hp : |p| ≤ C*R^2*X)
    (hq : |q| ≤ C*min (R^2*X) (R*U))
    (he : |e| ≤ C*min (R^3*X) (R^2*U)) :
    |e/(2*RG)+q| ≤ 2*C*R*U ∧
    |e/(2*RG)-p| ≤ 2*C*R^2*X ∧
    |p/(2*RG)-e/(4*RG^2)| ≤ 2*C*R*X := by
  have heX := he.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hC)
  have heU := he.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC)
  have hqU := hq.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC)
  have he1 : |e/(2*RG)| ≤ (3/4)*C*R^2*X := by
    rw [abs_div,abs_of_pos (by positivity : 0 < 2*RG)]
    apply (div_le_iff₀ (by positivity : 0 < 2*RG)).2
    have hm := mul_le_mul_of_nonneg_left hRGlo (show 0 ≤ (3/2)*C*R^2*X by positivity)
    nlinarith only [heX,hm]
  have he2 : |e/(2*RG)| ≤ (3/4)*C*R*U := by
    rw [abs_div,abs_of_pos (by positivity : 0 < 2*RG)]
    apply (div_le_iff₀ (by positivity : 0 < 2*RG)).2
    have hm := mul_le_mul_of_nonneg_left hRGlo (show 0 ≤ (3/2)*C*R*U by positivity)
    nlinarith only [heU,hm]
  have hp1 : |p/(2*RG)| ≤ (3/4)*C*R*X := by
    rw [abs_div,abs_of_pos (by positivity : 0 < 2*RG)]
    apply (div_le_iff₀ (by positivity : 0 < 2*RG)).2
    have hm := mul_le_mul_of_nonneg_left hRGlo (show 0 ≤ (3/2)*C*R*X by positivity)
    nlinarith only [hp,hm]
  have he3 : |e/(4*RG^2)| ≤ (9/16)*C*R*X := by
    rw [abs_div,abs_of_pos (by positivity : 0 < 4*RG^2)]
    apply (div_le_iff₀ (by positivity : 0 < 4*RG^2)).2
    have hs := pow_le_pow_left₀ (show 0 ≤ 2*R/3 by positivity) hRGlo 2
    have hm := mul_le_mul_of_nonneg_left hs (show 0 ≤ (9/4)*C*R*X by positivity)
    nlinarith only [heX,hm]
  refine ⟨?_,?_,?_⟩
  · have hh := (abs_add_le (e/(2*RG)) q).trans (add_le_add he2 hqU)
    have hn : 0 ≤ C*R*U := by positivity
    nlinarith only [hh,hn]
  · have hh := (abs_sub (e/(2*RG)) p).trans (add_le_add he1 hp)
    have hn : 0 ≤ C*R^2*X := by positivity
    nlinarith only [hh,hn]
  · have hh := (abs_sub (p/(2*RG)) (e/(4*RG^2))).trans (add_le_add hp1 he3)
    have hn : 0 ≤ C*R*X := by positivity
    nlinarith only [hh,hn]

end CriticalCollapse.Ria279

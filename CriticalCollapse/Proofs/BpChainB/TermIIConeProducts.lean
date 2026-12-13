module

public import CriticalCollapse.Proofs.BpChainB.TermIIIConeProducts

@[expose] public section
namespace CriticalCollapse.BpChainB

/-- BP-PERT-b#terms,: square the actual a3
radius estimate, preserving both source coefficients. -/
theorem termII_radius_square {d m w x n : ℝ}
    (hd : |d| ≤ m*w*x + 200*n) :
    d^2 ≤ 2*m^2*w^2*x^2 + 80000*n^2 := by
  have hh := pow_le_pow_left₀ (abs_nonneg d) hd 2
  rw [sq_abs] at hh
  nlinarith only [hh, sq_nonneg (m*w*x-200*n)]

/-- BP-PERT-b#terms,: the complete
Piece A cone product from F1, F3 and squared F7. -/
theorem termIIA_cone_product {r U L A w g x s m : ℝ}
    (hr : 0 < r) (hU : 0 < U) (hL : 0 < L)
    (hA : 0 ≤ A) (hw : 0 ≤ w) (hg : 0 ≤ g)
    (hF1 : w*g ≤ 2*A) (hF3 : w ≤ r^2/U^2)
    (hF7 : w*x^2 ≤ (512*A/L^2)*r⁻¹*s^2) :
    8*m^2*r⁻¹^4*g*w^4*x^2 ≤
      8192*m^2*A^2/(L^2*U^4)*r⁻¹*s^2 := by
  have hsq := pow_le_pow_left₀ hw hF3 2
  calc
    _ = 8*m^2*r⁻¹^4*(w*g)*w^2*(w*x^2) := by ring
    _ ≤ 8*m^2*r⁻¹^4*(2*A)*(r^2/U^2)^2*
        ((512*A/L^2)*r⁻¹*s^2) := by
      apply mul_le_mul
      · exact mul_le_mul (mul_le_mul_of_nonneg_left hF1 (by positivity)) hsq
          (by positivity) (by positivity)
      · exact hF7
      · positivity
      · positivity
    _ = _ := by field_simp; ring

/-- BP-PERT-b#terms,: Piece B uses
P2 exactly once and F3 twice. N*F is the squared quadratic height factor. -/
theorem termIIB_cone_product {r U A w g q Q N F : ℝ}
    (hr : 0 < r) (hU : 0 < U) (hA : 0 ≤ A)
    (hw : 0 ≤ w) (hg : 0 ≤ g) (hq : 0 ≤ q) (hqQ : q ≤ Q)
    (hF : 0 ≤ F) (hF1 : w*g ≤ 2*A) (hF3 : w ≤ r^2/U^2)
    (hP2 : N ≤ w^2*r*q*g) :
    320000*N*F*r⁻¹^4*g*w^2 ≤ 1280000*A^2/U^4*F*r*Q := by
  have hsq := pow_le_pow_left₀ (mul_nonneg hw hg) hF1 2
  have hw2 := pow_le_pow_left₀ hw hF3 2
  calc
    _ ≤ 320000*(w^2*r*q*g)*F*r⁻¹^4*g*w^2 := by gcongr
    _ = 320000*F*r⁻¹^3*q*(w*g)^2*w^2 := by field_simp
    _ ≤ 320000*F*r⁻¹^3*Q*(2*A)^2*(r^2/U^2)^2 := by
      apply mul_le_mul
      · exact mul_le_mul (mul_le_mul_of_nonneg_left hqQ (by positivity)) hsq
          (by positivity) (by have := hq.trans hqQ; positivity)
      · exact hw2
      · positivity
      · have := hq.trans hqQ
        positivity
    _ = _ := by field_simp; ring

/-- BP-PERT-b#terms, and L.430: bound
the small cone power uniformly by U-plus to the one-tenth power. -/
theorem termII_small_cone_power {p : ℕ} (hp : 2 ≤ p) {r U : ℝ}
    (hr : 0 < r) (hrU : r ≤ U) :
    r^(1/(5*p) : ℝ) ≤ (max 1 U)^(1/10 : ℝ) := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have ha : (1/(5*p) : ℝ) ≤ 1/10 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ)<5*p)).mpr
    linarith only [hpR]
  exact (Real.rpow_le_rpow hr.le (hrU.trans (le_max_right 1 U)) (by positivity)).trans
    (Real.rpow_le_rpow_of_exponent_le (le_max_left 1 U) ha)

end CriticalCollapse.BpChainB

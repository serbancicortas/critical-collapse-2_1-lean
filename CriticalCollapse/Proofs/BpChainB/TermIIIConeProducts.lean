module

public import CriticalCollapse.Proofs.BpChainB.ConeEstimates

@[expose] public section
namespace CriticalCollapse.BpChainB

/-- BP-PERT-b#terms,: the pointwise J1
cone product, using F1, F3 and squared F7. Here m is the first refined radius
coefficient at the fixed height. -/
theorem termIII_first_cone_square {r U L A w g x s m : ℝ}
    (hr : 0 < r) (hU : 0 < U) (hL : 0 < L)
    (hA : 0 ≤ A) (hw : 0 ≤ w) (hg : 0 ≤ g)
    (hF1 : w*g ≤ 2*A) (hF3 : w ≤ r^2/U^2)
    (hF7 : w*x^2 ≤ (512*A/L^2)*r⁻¹*s^2) :
    r⁻¹*(2*m*g*w^2*x)^2 ≤ 8192*m^2*A^3/(L^2*U^2)*s^2 := by
  have hsq := pow_le_pow_left₀ (mul_nonneg hw hg) hF1 2
  calc
    _ = 4*m^2*r⁻¹*(w*g)^2*w*(w*x^2) := by ring
    _ ≤ 4*m^2*r⁻¹*(2*A)^2*(r^2/U^2)*((512*A/L^2)*r⁻¹*s^2) := by
      apply mul_le_mul
      · apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hsq (by positivity)
        · exact hF3
        · exact hw
        · positivity
      · exact hF7
      · positivity
      · positivity
    _ = _ := by field_simp; ring

/-- BP-PERT-b#terms,: the pointwise J3
cone product, before integrating the exact F4 density r² gamma. -/
theorem termIII_third_cone_square {r A w g n : ℝ}
    (hr : 0 < r) (hA : 0 ≤ A) (hw : 0 ≤ w) (hg : 0 ≤ g)
    (hF1 : w*g ≤ 2*A) :
    r⁻¹*(2*n*w*(r*g)^(3/2 : ℝ))^2 ≤ 16*A^2*n^2*r^2*g := by
  have hsq := pow_le_pow_left₀ (mul_nonneg hw hg) hF1 2
  have hpow : ((r*g)^(3/2 : ℝ))^2 = (r*g)^3 := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (mul_nonneg hr.le hg)]
    norm_num
  calc
    _ = 4*n^2*r^2*g*(w*g)^2 := by
      rw [mul_pow,mul_pow,mul_pow,hpow]
      field_simp
      ring
    _ ≤ 4*n^2*r^2*g*(2*A)^2 := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = _ := by ring

/-- BP-PERT-b#terms, and L.438-440:
one squared P2 input gives both quadratic J2/J4 products. N and F denote
the corresponding source lambda/height powers; q is the small cone power. -/
theorem termIII_quadratic_cone_squares {r A w g q Q N F : ℝ}
    (hr : 0 < r) (hA : 0 ≤ A) (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (hg : 0 ≤ g) (hq : 0 ≤ q) (hqQ : q ≤ Q) (hF : 0 ≤ F)
    (hF1 : w*g ≤ 2*A) (hP2 : N ≤ w^2*r*q*g) :
    160000*N*F/r*g^2*w^2 ≤ 1280000*A^3*Q*F ∧
    40000*N*F*r*g^2 ≤ 160000*A^2*Q*F*r^2*g := by
  have hsq := pow_le_pow_left₀ (mul_nonneg hw hg) hF1 2
  have hcube := pow_le_pow_left₀ (mul_nonneg hw hg) hF1 3
  constructor
  · calc
      _ ≤ 160000*(w^2*r*q*g)*F/r*g^2*w^2 := by gcongr
      _ = 160000*F*q*(w*g)^3*w := by field_simp
      _ ≤ 160000*F*Q*(2*A)^3*1 := by
        apply mul_le_mul
        · exact mul_le_mul (mul_le_mul_of_nonneg_left hqQ (by positivity)) hcube
            (by positivity) (by have := hq.trans hqQ; positivity)
        · exact hw1
        · exact hw
        · have := hq.trans hqQ
          positivity
      _ = _ := by ring
  · calc
      _ ≤ 40000*(w^2*r*q*g)*F*r*g^2 := by gcongr
      _ = 40000*F*r^2*g*q*(w*g)^2 := by ring
      _ ≤ 40000*F*r^2*g*Q*(2*A)^2 := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hqQ (by positivity)) hsq
          (by positivity) (by have := hq.trans hqQ; positivity)
      _ = _ := by ring

end CriticalCollapse.BpChainB

module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.RrChainC

/-- Graph node STRIP2-DT (source L.1013,L.1242): the three
logarithmic leading jets obey uniform monomial bounds. The identities
are precisely the power-chart monomial identities, with the positive
logarithm argument kept in every denominator. -/
theorem strip2Dt_logJetMajorants {m x y1 y2 y3 : ℝ}
    (hm : 3 ≤ m) (hx : 0 ≤ x) (hy1 : 0 ≤ y1) (hy2 : 0 ≤ y2) (hy3 : 0 ≤ y3)
    (h2 : y1^2 = y2*x) (h12 : y1*y2 = y3*x) (h3 : y1^3 = y3*x^2) :
    |(-m*y1)/(1+x)| ≤ m*y1 ∧
    |m*(m-1)*y2/(1+x)-(m*y1)^2/(1+x)^2| ≤ (m*(m-1)+m^2)*y2 ∧
    |-m*(m-1)*(m-2)*y3/(1+x)+3*m^2*(m-1)*y1*y2/(1+x)^2-
      2*(m*y1)^3/(1+x)^3| ≤
      (m*(m-1)*(m-2)+3*m^2*(m-1)+2*m^3)*y3 := by
  have hm0 : 0 ≤ m := by linarith only [hm]
  have hm1 : 0 ≤ m-1 := by linarith only [hm]
  have hm2 : 0 ≤ m-2 := by linarith only [hm]
  have hf : 0 < 1+x := by linarith only [hx]
  have one {z : ℝ} (hz : 0 ≤ z) : z/(1+x) ≤ z := by
    apply (div_le_iff₀ hf).mpr
    nlinarith only [mul_nonneg hz hx]
  have sqbound : (m*y1)^2/(1+x)^2 ≤ m^2*y2 := by
    rw [mul_pow,h2]
    apply (div_le_iff₀ (sq_pos_of_pos hf)).mpr
    have hd : x ≤ (1+x)^2 := by nlinarith only [sq_nonneg x,hx]
    have H := mul_le_mul_of_nonneg_left hd (show 0 ≤ m^2*y2 by positivity)
    nlinarith only [H]
  have crossbound : 3*m^2*(m-1)*y1*y2/(1+x)^2 ≤ 3*m^2*(m-1)*y3 := by
    have he : 3*m^2*(m-1)*y1*y2 = 3*m^2*(m-1)*y3*x := by rw [mul_assoc _ y1 y2,h12]; ring
    rw [he]
    apply (div_le_iff₀ (sq_pos_of_pos hf)).mpr
    have hd : x ≤ (1+x)^2 := by nlinarith only [sq_nonneg x,hx]
    exact mul_le_mul_of_nonneg_left hd (by positivity)
  have cubebound : 2*(m*y1)^3/(1+x)^3 ≤ 2*m^3*y3 := by
    rw [mul_pow,h3]
    apply (div_le_iff₀ (pow_pos hf 3)).mpr
    have hd : x^2 ≤ (1+x)^3 := by nlinarith only [hx,sq_nonneg x,mul_nonneg (sq_nonneg x) hx]
    have H := mul_le_mul_of_nonneg_left hd (show 0 ≤ 2*m^3*y3 by positivity)
    nlinarith only [H]
  refine ⟨?_,?_,?_⟩
  · rw [abs_div,abs_mul,abs_neg,abs_of_nonneg hm0,abs_of_nonneg hy1,abs_of_pos hf]
    exact one (mul_nonneg hm0 hy1)
  · calc
      _ ≤ |m*(m-1)*y2/(1+x)|+|(m*y1)^2/(1+x)^2| := abs_sub _ _
      _ = m*(m-1)*y2/(1+x)+(m*y1)^2/(1+x)^2 := by
        rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
      _ ≤ m*(m-1)*y2+m^2*y2 := add_le_add (one (by positivity)) sqbound
      _ = _ := by ring
  · calc
      _ ≤ |-m*(m-1)*(m-2)*y3/(1+x)|+
          |3*m^2*(m-1)*y1*y2/(1+x)^2|+|2*(m*y1)^3/(1+x)^3| :=
        (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ = m*(m-1)*(m-2)*y3/(1+x)+3*m^2*(m-1)*y1*y2/(1+x)^2+
          2*(m*y1)^3/(1+x)^3 := by
        rw [abs_div,abs_of_pos hf]
        rw [show -m*(m-1)*(m-2)*y3 = -(m*(m-1)*(m-2)*y3) by ring,
          abs_neg,abs_of_nonneg (by positivity),abs_of_nonneg (by positivity),
          abs_of_nonneg (by positivity)]
      _ ≤ m*(m-1)*(m-2)*y3+3*m^2*(m-1)*y3+2*m^3*y3 :=
        add_le_add (add_le_add (one (by positivity)) crossbound) cubebound
      _ = _ := by ring

end CriticalCollapse.RrChainC

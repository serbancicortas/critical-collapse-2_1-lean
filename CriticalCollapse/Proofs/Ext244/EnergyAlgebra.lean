module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.Ext244

/-- Graph node P:energy-estimate-dv-ext#energy-multiplier-argument
(STATEMENTS-S5-S6 L345): the weighted Young inequality, with the source
blueshift weight c/(4|u|). -/
theorem energy_weighted_young {x c : ℝ} (hx : 0 < x) (hc : 0 < c) (A B : ℝ) :
    A*B ≤ c/(4*x)*B^2+x/c*A^2 := by
  have he : (c/(4*x)*B^2+x/c*A^2-A*B)*(4*x*c) = (c*B-2*x*A)^2 := by
    field_simp
    ring
  have hp : 0 < 4*x*c := by positivity
  nlinarith [sq_nonneg (c*B-2*x*A)]

/-- Graph node P:energy-estimate-dv-ext#energy-multiplier-argument
(STATEMENTS-S5-S6 L345): multiply by the outgoing derivative and absorb
both errors. The positive term c/(2|u|) is retained. -/
theorem energy_multiplier_dV {x c C w a b X Y H F : ℝ}
    (hx : 0 < x) (hc : 0 < c) (_hC : 0 ≤ C)
    (ha : a ≤ -c/x) (hb0 : 0 ≤ b) (hb : b ≤ C*x^w)
    (heq : 2*H+a*Y+b*X = F) :
    -2*Y*H+(c/2)*(x⁻¹*Y^2) ≤
      ((C^2+1)/c)*(x^(2*w+1)*X^2+x*F^2) := by
  have hy1 := energy_weighted_young hx hc (b*X) Y
  have hy2 := energy_weighted_young hx hc (-F) Y
  have haY := mul_le_mul_of_nonneg_right ha (sq_nonneg Y)
  have hbs : b^2 ≤ C^2*(x^w)^2 := by nlinarith [mul_nonneg hb0 (sub_nonneg.mpr hb)]
  have hpow : x*(x^w)^2 = x^(2*w+1) := by
    calc
      _ = x^(1:ℝ)*x^(w+w) := by rw [Real.rpow_one,pow_two,Real.rpow_add hx]
      _ = _ := by rw [← Real.rpow_add hx]; congr 1; ring
  have hbp : x/c*(b*X)^2 ≤ (C^2/c)*x^(2*w+1)*X^2 := by
    have hh := mul_le_mul_of_nonneg_left hbs (show 0 ≤ x/c*X^2 by positivity)
    calc
      _ ≤ (x/c*X^2)*(C^2*(x^w)^2) := by nlinarith only [hh]
      _ = _ := by rw [← hpow]; ring
  have hbase : -2*Y*H+(c/2)*(x⁻¹*Y^2) ≤
      (C^2/c)*x^(2*w+1)*X^2+(1/c)*x*F^2 := by
    have he : -2*Y*H = a*Y^2+(b*X)*Y+(-F)*Y := by linear_combination -Y*heq
    rw [he]
    calc
      _ ≤ (-c/x)*Y^2+(c/(4*x)*Y^2+x/c*(b*X)^2)+
          (c/(4*x)*Y^2+x/c*F^2)+(c/2)*(x⁻¹*Y^2) := by
        nlinarith only [hy1,hy2,haY]
      _ = x/c*(b*X)^2+x/c*F^2 := by field_simp; ring
      _ ≤ (C^2/c)*x^(2*w+1)*X^2+(1/c)*x*F^2 := by
        calc
          _ ≤ (C^2/c)*x^(2*w+1)*X^2+x/c*F^2 := add_le_add hbp le_rfl
          _ = _ := by ring
  have hp : 0 ≤ x^(2*w+1)*X^2 := by positivity
  have hq : 0 ≤ x*F^2 := by positivity
  have hc1 : C^2/c ≤ (C^2+1)/c := by gcongr; linarith
  have hc2 : 1/c ≤ (C^2+1)/c := by gcongr; nlinarith
  calc
    _ ≤ (C^2/c)*(x^(2*w+1)*X^2)+(1/c)*(x*F^2) := by simpa only [mul_assoc] using hbase
    _ ≤ ((C^2+1)/c)*(x^(2*w+1)*X^2)+((C^2+1)/c)*(x*F^2) :=
      add_le_add (mul_le_mul_of_nonneg_right hc1 hp) (mul_le_mul_of_nonneg_right hc2 hq)
    _ = _ := by ring

/-- Graph node P:energy-estimate-dv-ext#energy-multiplier-argument
(STATEMENTS-S5-S6 L346): the incoming multiplier discards the positive
b term, leaving exactly the two source integrands. -/
theorem energy_multiplier_du {x C a b X Y H F : ℝ}
    (hx : 0 < x) (_hC : 0 ≤ C) (ha : -C/x ≤ a) (ha0 : a ≤ 0)
    (hb : 0 ≤ b) (heq : 2*H+a*Y+b*X = F) :
    2*x*X*H ≤ max C 1*(|X*Y|+x*|F*X|) := by
  have haabs : |a| ≤ C/x := by
    rw [abs_of_nonpos ha0]
    rw [neg_div] at ha
    linarith only [ha]
  have haX : -(x*a)*(X*Y) ≤ C*|X*Y| := by
    calc
      _ ≤ |-(x*a)*(X*Y)| := le_abs_self _
      _ = x*|a| *|X*Y| := by rw [abs_mul,abs_neg,abs_mul,abs_of_pos hx]
      _ ≤ x*(C/x)*|X*Y| := by gcongr
      _ = _ := by field_simp
  have hFX : x*(F*X) ≤ x*|F*X| := mul_le_mul_of_nonneg_left (le_abs_self _) hx.le
  have hB : 0 ≤ x*b*X^2 := by positivity
  have he : 2*x*X*H = -(x*a)*(X*Y)+x*(F*X)-x*b*X^2 := by linear_combination x*X*heq
  rw [he]
  have h1 := mul_le_mul_of_nonneg_right (le_max_left C 1) (abs_nonneg (X*Y))
  have h2 := mul_le_mul_of_nonneg_right (le_max_right C 1) (show 0 ≤ x*|F*X| by positivity)
  nlinarith only [haX,hFX,hB,h1,h2]

end CriticalCollapse.Ext244

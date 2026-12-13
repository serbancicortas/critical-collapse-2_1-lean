module

public import CriticalCollapse.Proofs.Remainder.ChartWeights

@[expose] public section
namespace CriticalCollapse.Remainder
open Set

/-- EXT-D2, EXTE-CLOSE §5.1: normalize the eight lower scalar/radius
coordinates for the commuted source. The second scalar coordinate is
shared; the input contains no second scalar difference. Both scaled
scalar differences are converted using only the background size rows. -/
theorem scalar_normalized_lower_differences {S D x β α V ε w : ℝ}
    (hS : 0 ≤ S) (hD : 0 ≤ D) (hx : 0 < x) (hx1 : x ≤ 1)
    (hβ : 0 ≤ β) (hα : α ≤ 2) (hV : V ∈ Icc (0:ℝ) 1)
    (hε : ε ∈ Icc (0:ℝ) 1) (hew : ε ≤ w)
    (y yE : Fin 8 → ℝ) :
    let s : Fin 8 → ℝ := ![x,1,x^(β+1),x^β,x^(2*β+1),x^β,x^(2*β),x^(-1:ℝ)]
    (∀ i, |y i| ≤ S*s i) →
    (|yE 0-y 0| ≤ D*w*x^(β+1) ∧
      |yE 1-y 1| ≤ D*w*(x^2+V*x^β) ∧
      |yE 2-y 2| ≤ D*w*x^(β+1) ∧
      |yE 3-y 3| ≤ D*w*x^β ∧
      |yE 4-y 4| ≤ D*w*x^(2*β+1) ∧
      |yE 5-(1-ε)*y 5| ≤ D*w*x^β ∧
      yE 6 = y 6 ∧
      |yE 7-(1-ε)*y 7| ≤ D*w*x^(1-α)) →
    ∀ i, |yE i/s i-y i/s i| ≤ (2*D+S)*w := by
  intro s hsize hd i
  have hw : 0 ≤ w := hε.1.trans hew
  have hsp (i : Fin 8) : 0 < s i := by fin_cases i <;> dsimp [s] <;> positivity
  have hD2 : D ≤ 2*D+S := by linarith
  have hDS : D+S ≤ 2*D+S := by linarith
  have ht : x^β ≤ 1 := Real.rpow_le_one hx.le hx1 hβ
  have hx2 : x^2 ≤ 1 := by nlinarith only [hx.le,hx1,sq_nonneg (x-1)]
  have hnorm {j : Fin 8} (h : |yE j-y j| ≤ (2*D+S)*w*s j) :
      |yE j/s j-y j/s j| ≤ (2*D+S)*w := by
    rw [← sub_div,abs_div,abs_of_pos (hsp j)]
    exact (div_le_iff₀ (hsp j)).mpr h
  apply hnorm
  fin_cases i
  · change |yE 0-y 0| ≤ (2*D+S)*w*x
    have hpow : x^(β+1) ≤ x := by
      rw [Real.rpow_add hx,Real.rpow_one]
      nlinarith only [ht,hx.le]
    exact hd.1.trans (mul_le_mul (mul_le_mul_of_nonneg_right hD2 hw) hpow
      (by positivity) (by positivity))
  · change |yE 1-y 1| ≤ (2*D+S)*w*1
    have hh : x^2+V*x^β ≤ 2 := by
      have := mul_le_mul hV.2 ht (by positivity) (by norm_num : (0:ℝ) ≤ 1)
      linarith
    have hh' := mul_le_mul_of_nonneg_left hh (mul_nonneg hD hw)
    have hh'' := mul_le_mul_of_nonneg_right (show 2*D ≤ 2*D+S by linarith) hw
    nlinarith only [hd.2.1,hh',hh'']
  · exact hd.2.2.1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hD2 hw) (by positivity))
  · exact hd.2.2.2.1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hD2 hw) (by positivity))
  · exact hd.2.2.2.2.1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hD2 hw) (by positivity))
  · have hs5 : |y 5| ≤ S*x^β := hsize 5
    have hh : |yE 5-y 5| ≤ (D+S)*w*x^β := by
      have htri := abs_add_le (yE 5-(1-ε)*y 5) (-ε*y 5)
      have he : yE 5-(1-ε)*y 5+-ε*y 5 = yE 5-y 5 := by ring
      rw [he,abs_mul,abs_neg,abs_of_nonneg hε.1] at htri
      have hp := mul_le_mul hew hs5 (abs_nonneg _) hw
      nlinarith only [hd.2.2.2.2.2.1,htri,hp]
    exact hh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hDS hw) (by positivity))
  · change |yE 6-y 6| ≤ (2*D+S)*w*s 6
    rw [hd.2.2.2.2.2.2.1,sub_self,abs_zero]
    dsimp [s]
    positivity
  · have hs7 : |y 7| ≤ S*x^(-1:ℝ) := hsize 7
    have hp : x^(1-α) ≤ x^(-1:ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith)
    have hh : |yE 7-y 7| ≤ (D+S)*w*x^(-1:ℝ) := by
      have htri := abs_add_le (yE 7-(1-ε)*y 7) (-ε*y 7)
      have he : yE 7-(1-ε)*y 7+-ε*y 7 = yE 7-y 7 := by ring
      rw [he,abs_mul,abs_neg,abs_of_nonneg hε.1] at htri
      have hA := hd.2.2.2.2.2.2.2.trans (mul_le_mul_of_nonneg_left hp (mul_nonneg hD hw))
      have hB := mul_le_mul hew hs7 (abs_nonneg _) hw
      nlinarith only [hA,htri,hB]
    exact hh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hDS hw) (by positivity))

end CriticalCollapse.Remainder

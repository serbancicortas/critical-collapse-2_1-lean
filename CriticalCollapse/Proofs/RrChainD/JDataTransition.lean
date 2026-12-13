module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.RrChainD

/-- STRIP2-J data loss (STRIP2-CLOSE section 5.2): the denominator
transition at W=T^(h/(2m-1)) gives exactly T^(-1/(4m-2)).
This inequality is valid for every positive W, with no width assumption. -/
theorem strip2J_dataTransition {T W h m : ℝ}
    (hT : 0 < T) (hW : 0 < W) (hh : 2 ≤ h) (hm : 4 ≤ m) :
    (W^(2*m-1)/(T^h+W^(2*m-1)))*
        (W^(m-m/h)) ≤
      T^(-(1/(4*m-2)))*(W^m*T^(-(1 : ℝ)/2)) := by
  have hh0 : 0 < h := by linarith only [hh]
  have hq : 0 < 2*m-1 := by linarith only [hm]
  have hb : 0 ≤ 2*m-1-m/h := by
    apply (sub_nonneg).mpr
    apply (div_le_iff₀ hh0).mpr
    nlinarith only [hh,hm]
  have hd : 0 < T^h+W^(2*m-1) := by positivity
  let Wc := T^(h/(2*m-1))
  have hWc : 0 < Wc := by dsimp [Wc]; positivity
  have scale (b : ℝ) : Wc^b = T^(h/(2*m-1)*b) := Real.rpow_mul hT.le _ _ |>.symm
  have hpower : h/(2*m-1)*(2*m-1-m/h)-h = -(1/(4*m-2))-(1 : ℝ)/2 := by
    rw [show 4*m-2 = 2*(2*m-1) by ring]
    field_simp
    ring
  have hpower' : h/(2*m-1)*(-m/h) = -(1/(4*m-2))-(1 : ℝ)/2 := by
    rw [show 4*m-2 = 2*(2*m-1) by ring]
    field_simp
    ring
  have goalRatio : (W^(2*m-1)/(T^h+W^(2*m-1)))*W^(-m/h) ≤
      T^(-(1/(4*m-2))-(1 : ℝ)/2) := by
    by_cases hw : W ≤ Wc
    · calc
        _ ≤ (W^(2*m-1)/T^h)*W^(-m/h) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact div_le_div_of_nonneg_left (by positivity) (by positivity)
            (le_add_of_nonneg_right (by positivity))
        _ = W^(2*m-1-m/h)/T^h := by
          rw [div_mul_eq_mul_div,← Real.rpow_add hW]
          congr 2
          ring
        _ ≤ Wc^(2*m-1-m/h)/T^h :=
          div_le_div_of_nonneg_right (Real.rpow_le_rpow hW.le hw hb) (by positivity)
        _ = _ := by rw [scale,← Real.rpow_sub hT,hpower]
    · have hw' : Wc ≤ W := le_of_not_ge hw
      have ht1 : W^(2*m-1)/(T^h+W^(2*m-1)) ≤ 1 := by
        apply (div_le_one hd).mpr
        exact le_add_of_nonneg_left (by positivity)
      calc
        _ ≤ 1*W^(-m/h) := mul_le_mul_of_nonneg_right ht1 (by positivity)
        _ ≤ Wc^(-m/h) := by
          rw [one_mul]
          exact Real.rpow_le_rpow_of_nonpos hWc hw' (by
            apply div_nonpos_of_nonpos_of_nonneg <;> linarith only [hm,hh])
        _ = _ := by rw [scale,hpower']
  have H := mul_le_mul_of_nonneg_right goalRatio (by positivity : 0 ≤ W^m)
  convert H using 1
  · rw [mul_assoc,← Real.rpow_add hW]
    congr 2
    ring
  · rw [show -(1/(4*m-2))-(1 : ℝ)/2 = -(1/(4*m-2))+(-(1 : ℝ)/2) by ring,
      Real.rpow_add hT]
    ring

end CriticalCollapse.RrChainD

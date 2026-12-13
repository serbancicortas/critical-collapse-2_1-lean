module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
namespace CriticalCollapse.P66ExtA
set_option autoImplicit false

/-- COV-KAPPA (COVERING L254–258): positive powers with exponent in
[0,1] lie between the source coefficient and one. -/
theorem positivePower_source_range {x s : ℝ} (hx : 0 < x)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) : min 1 x ≤ x^s ∧ x^s ≤ max 1 x := by
  by_cases hx1 : 1 ≤ x
  · rw [min_eq_left hx1,max_eq_right hx1]
    refine ⟨Real.one_le_rpow hx1 hs,?_⟩
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1 hs1
  · have hx1 : x ≤ 1 := (lt_of_not_ge hx1).le
    rw [min_eq_right hx1,max_eq_left hx1]
    constructor
    · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hx hx1 hs1
    · exact Real.rpow_le_one hx.le hx1 hs

/-- COV-KAPPA (COVERING L254–258): the exact epsilon cutoff gives
both explicit uniform forward coefficients from the source base bounds.
No cone-dependent infimum or changed width occurs in this calculation. -/
theorem forwardPower_source_range {ε q U G L H : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hq : 0 ≤ q+2)
    (hU : U = (2 : ℝ)^(-1/ε)) (hL : 0 < L) (hH : 0 < H)
    (hLo : L*U^(q+2) ≤ G) (hHi : G ≤ H*U^(q+2)) :
    min 1 L*(4 : ℝ)^(-(q+2)) ≤ G^(ε*(2-ε)) ∧
      G^(ε*(2-ε)) ≤ max 1 H*(2 : ℝ)^(-(q+2)) := by
  have hU0 : 0 < U := by rw [hU]; positivity
  let s := ε*(2-ε)
  let t := U^(q+2)
  let x := G/t
  have ht : 0 < t := Real.rpow_pos_of_pos hU0 _
  have hs : 0 ≤ s := by dsimp [s]; exact mul_nonneg hε.le (by linarith)
  have hs1 : s ≤ 1 := by dsimp [s]; nlinarith [sq_nonneg (ε-1)]
  have hxL : L ≤ x := (le_div_iff₀ ht).mpr hLo
  have hxH : x ≤ H := (div_le_iff₀ ht).mpr hHi
  have hx : 0 < x := hL.trans_le hxL
  have hlo : min 1 L ≤ x^s :=
    (positivePower_source_range hL hs hs1).1.trans
      (Real.rpow_le_rpow hL.le hxL hs)
  have hhi : x^s ≤ max 1 H :=
    (Real.rpow_le_rpow hx.le hxH hs).trans
      (positivePower_source_range hH hs hs1).2
  have hCut : U^(s*(q+2)) = (2 : ℝ)^(-(2-ε)*(q+2)) := by
    rw [hU,← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    dsimp [s]
    field_simp
  have hFactor : (4 : ℝ)^(-(q+2)) ≤ U^(s*(q+2)) ∧
      U^(s*(q+2)) ≤ (2 : ℝ)^(-(q+2)) := by
    rw [hCut]
    constructor
    · rw [show (4 : ℝ) = (2 : ℝ)^(2 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      nlinarith
    · apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      nlinarith
  have hEq : G^s = x^s*U^(s*(q+2)) := by
    have hG : G = x*t := by dsimp [x]; field_simp
    rw [hG,Real.mul_rpow hx.le ht.le]
    dsimp only [t]
    rw [← Real.rpow_mul hU0.le]
    congr 2
    ring
  change min 1 L*(4 : ℝ)^(-(q+2)) ≤ G^s ∧ _
  rw [hEq]
  constructor
  · exact mul_le_mul hlo hFactor.1 (by positivity) (Real.rpow_nonneg hx.le s)
  · exact mul_le_mul hhi hFactor.2 (by positivity) (by positivity)

end CriticalCollapse.P66ExtA

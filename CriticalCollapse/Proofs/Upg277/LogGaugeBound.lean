module

public import CriticalCollapse.Proofs.Upg277.LogGaugeThird

@[expose] public section
namespace CriticalCollapse.Upg277
open Set YClass ZClass Cxt273 CextO2
open scoped ENNReal

/-- Graph node C3-UPG(iv),,619–622: the additive log-gauge
third Holder size is affine in the chart's fourth supremum and Holder
size. The coefficient uses only the positive slope, low C3 cap, fixed
interval length and exponent. This controls the lapse summand omitted
by a composition-only estimate. -/
theorem c3Upg_logGauge_third_holder_le {b c H T E β : ℝ} {G : ℝ → ℝ}
    (hb : 0 < b) (hc : 0 < c) (hβ : 0 ≤ β ∧ β ≤ 1)
    (hH : 0 ≤ H) (hT : 0 ≤ T) (hE0 : 0 ≤ E)
    (hG : ContDiffOn ℝ 4 G (Icc 0 b))
    (hcap : ∀ x ∈ Icc 0 b, c ≤ derivWithin G (Icc 0 b) x ∧
      |iteratedDerivWithin 2 G (Icc 0 b) x| ≤ H ∧
      |iteratedDerivWithin 3 G (Icc 0 b) x| ≤ H ∧
      |iteratedDerivWithin 4 G (Icc 0 b) x| ≤ T)
    (hE : holderSemi1 β (Icc 0 b) (iteratedDerivWithin 4 G (Icc 0 b)) ≤ ENNReal.ofReal E) :
    holderSemi1 β (Icc 0 b)
      (iteratedDerivWithin 3 (fun x => Real.log (derivWithin G (Icc 0 b) x)) (Icc 0 b)) ≤
      ENNReal.ofReal (c⁻¹*E+(4*H*T*c⁻¹^2+3*H^2*c⁻¹^2+
        12*H^3*c⁻¹^3+6*H^4*c⁻¹^4)*b^(1-β)) := by
  let I := Icc 0 b
  let p := derivWithin G I
  let s := iteratedDerivWithin 2 G I
  let q := iteratedDerivWithin 3 G I
  let z := iteratedDerivWithin 4 G I
  let A := fun x => (p x)⁻¹
  let B := fun x => -3*s x*q x*(p x)⁻¹^2+2*(s x)^3*(p x)⁻¹^3
  let LA := H*c⁻¹^2
  let LB := 3*H^2*c⁻¹^2+3*H*T*c⁻¹^2+12*H^3*c⁻¹^3+6*H^4*c⁻¹^4
  have hci : 0 ≤ c⁻¹ := inv_nonneg.mpr hc.le
  have hLA : 0 ≤ LA := by dsimp [LA]; positivity
  have hLB : 0 ≤ LB := by dsimp [LB]; positivity
  have hp (x : ℝ) (hx : x ∈ I) : 0 < p x := hc.trans_le (hcap x hx).1
  have hpi (x : ℝ) (hx : x ∈ I) : (p x)⁻¹ ≤ c⁻¹ :=
    (inv_le_inv₀ (hp x hx) hc).mpr (hcap x hx).1
  have hs (x : ℝ) (hx : x ∈ I) : |s x| ≤ H := (hcap x hx).2.1
  have hq (x : ℝ) (hx : x ∈ I) : |q x| ≤ H := (hcap x hx).2.2.1
  have hz (x : ℝ) (hx : x ∈ I) : |z x| ≤ T := (hcap x hx).2.2.2
  have hder (x : ℝ) (hx : x ∈ I) :
      HasDerivWithinAt A (-s x*(p x)⁻¹^2) I x ∧
      HasDerivWithinAt B (-3*(q x)^2*(p x)⁻¹^2-3*s x*z x*(p x)⁻¹^2+
        12*(s x)^2*q x*(p x)⁻¹^3-6*(s x)^4*(p x)⁻¹^4) I x := by
    have dp : HasDerivWithinAt p (s x) I x := by
      simpa only [iteratedDerivWithin_one] using hasDerivWithinAt_iter hG hb (j := 1) (by norm_num) hx
    have ds : HasDerivWithinAt s (q x) I x := hasDerivWithinAt_iter hG hb (j := 2) (by norm_num) hx
    have dq : HasDerivWithinAt q (z x) I x := hasDerivWithinAt_iter hG hb (j := 3) (by norm_num) hx
    constructor
    · convert dp.inv (hp x hx).ne' using 1
      ring
    · convert ((((ds.const_mul (-3)).mul dq).mul ((dp.inv (hp x hx).ne').pow 2)).add
        (((ds.pow 3).const_mul 2).mul ((dp.inv (hp x hx).ne').pow 3))) using 1
      simp only [Pi.pow_apply,Pi.inv_apply,Pi.mul_apply]
      ring
  have hAb (x : ℝ) (hx : x ∈ I) : |A x| ≤ c⁻¹ := by
    simpa only [A,abs_inv,abs_of_pos (hp x hx)] using hpi x hx
  have hAd (x : ℝ) (hx : x ∈ I) : |-s x*(p x)⁻¹^2| ≤ LA := by
    simp only [abs_mul,abs_neg,abs_pow,abs_inv,abs_of_pos (hp x hx)]
    exact mul_le_mul (hs x hx) (pow_le_pow_left₀ (inv_nonneg.mpr (hp x hx).le) (hpi x hx) 2)
      (by positivity) hH
  have hBd (x : ℝ) (hx : x ∈ I) :
      |-3*(q x)^2*(p x)⁻¹^2-3*s x*z x*(p x)⁻¹^2+
        12*(s x)^2*q x*(p x)⁻¹^3-6*(s x)^4*(p x)⁻¹^4| ≤ LB := by
    calc _ ≤ |-3*(q x)^2*(p x)⁻¹^2|+|3*s x*z x*(p x)⁻¹^2|+
        |12*(s x)^2*q x*(p x)⁻¹^3|+|6*(s x)^4*(p x)⁻¹^4| :=
          (abs_sub _ _).trans (add_le_add
            ((abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)) le_rfl)
      _ = 3*|q x|^2*(p x)⁻¹^2+3*|s x| *|z x| *(p x)⁻¹^2+
          12*|s x|^2*|q x| *(p x)⁻¹^3+6*|s x|^4*(p x)⁻¹^4 := by
        simp only [abs_mul,abs_pow,abs_inv,abs_of_pos (hp x hx)]; norm_num
      _ ≤ 3*H^2*c⁻¹^2+3*H*T*c⁻¹^2+12*H^2*H*c⁻¹^3+6*H^4*c⁻¹^4 := by
        have hp0 := hp x hx
        gcongr <;> first | positivity | exact hq x hx | exact hs x hx | exact hz x hx | exact hpi x hx | exact (hcap x hx).1
      _ = LB := by dsimp [LB]; ring
  have hAH := CtxGs187.holderSemi1_le_of_deriv_bound hβ.2 hLA
    (fun x hx => (hder x hx).1) hAd
  have hBH := CtxGs187.holderSemi1_le_of_deriv_bound hβ.2 hLB
    (fun x hx => (hder x hx).2) hBd
  have hAR : (holderSemi1 β I A).toReal ≤ LA*b^(1-β) := by
    simpa only [sub_zero,ENNReal.toReal_ofReal (by positivity : 0 ≤ LA*b^(1-β))] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hAH
  have hBR : (holderSemi1 β I B).toReal ≤ LB*b^(1-β) := by
    simpa only [sub_zero,ENNReal.toReal_ofReal (by positivity : 0 ≤ LB*b^(1-β))] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hBH
  have hER : (holderSemi1 β I z).toReal ≤ E := by
    simpa only [ENNReal.toReal_ofReal hE0] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hE
  apply CextO2.holderSemi1_le_of_pair_bound
  intro x hx y hy _
  have hAxy := (abs_sub_le_holderSemi1 (hAH.trans_lt ENNReal.ofReal_lt_top).ne hx hy).trans
    (mul_le_mul_of_nonneg_right hAR (Real.rpow_nonneg (abs_nonneg _) _))
  have hBxy := (abs_sub_le_holderSemi1 (hBH.trans_lt ENNReal.ofReal_lt_top).ne hx hy).trans
    (mul_le_mul_of_nonneg_right hBR (Real.rpow_nonneg (abs_nonneg _) _))
  have hZxy := (abs_sub_le_holderSemi1 (hE.trans_lt ENNReal.ofReal_lt_top).ne hx hy).trans
    (mul_le_mul_of_nonneg_right hER (Real.rpow_nonneg (abs_nonneg _) _))
  have hprod := holder_product_pair (hz x hx) (hAb y hy) hZxy hAxy hT hci
  have he (t : ℝ) (ht : t ∈ I) :
      iteratedDerivWithin 3 (fun t => Real.log (derivWithin G I t)) I t = z t*A t+B t := by
    rw [c3Upg_logGauge_third_formula hb hG hp ht]
    dsimp [z,A,B,p,s,q]
    ring
  rw [he x hx,he y hy]
  calc _ = |(z x*A x-z y*A y)+(B x-B y)| := by congr 1; ring
    _ ≤ |z x*A x-z y*A y|+|B x-B y| := abs_add_le _ _
    _ ≤ (T*(LA*b^(1-β))+E*c⁻¹)*|x-y|^β+(LB*b^(1-β))*|x-y|^β := add_le_add hprod hBxy
    _ = _ := by dsimp [LA,LB]; ring

end CriticalCollapse.Upg277

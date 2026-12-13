module

public import CriticalCollapse.Proofs.Cxt273.InverseBound
public import CriticalCollapse.Proofs.Cext206.GaugeGeometry

@[expose] public section
namespace CriticalCollapse.Upg277
open Set DoubleNull YClass ZClass Cxt273 CextO2
open scoped ENNReal

/-- Graph node C3-UPG, quantitative inverse-gauge step in clause (iv)
: the fourth inverse-jet Holder bound
is affine in the original fourth-jet supremum T and Holder cap E.
All coefficients use only the low-order chart cap H, positive slope c,
image length d and exponent beta. Derivatives are within the intervals. -/
theorem inverse_fourth_holder_bound {b d c H T E β : ℝ} {f g : ℝ → ℝ}
    (hb : 0 < b) (hd : 0 < d) (hc : 0 < c) (hβ : 0 ≤ β ∧ β ≤ 1)
    (h : IsIncrDiffeoOn 4 f g (Icc 0 b) (Icc 0 d))
    (hcap : ∀ x ∈ Icc 0 b, c ≤ derivWithin f (Icc 0 b) x ∧
      |iteratedDerivWithin 2 f (Icc 0 b) x| ≤ H ∧
      |iteratedDerivWithin 3 f (Icc 0 b) x| ≤ H ∧
      |iteratedDerivWithin 4 f (Icc 0 b) x| ≤ T)
    (hE : holderSemi1 β (Icc 0 b) (iteratedDerivWithin 4 f (Icc 0 b)) ≤ ENNReal.ofReal E)
    (hE0 : 0 ≤ E) :
    holderSemi1 β (Icc 0 d) (iteratedDerivWithin 4 g (Icc 0 d)) ≤
      ENNReal.ofReal (c⁻¹^5*(E*(c⁻¹)^β) +
        (15*H*c⁻¹^7*T + 10*H^2*c⁻¹^7 +
          105*H^3*c⁻¹^8 + 105*H^4*c⁻¹^9)*d^(1-β)) := by
  let p := fun x => derivWithin f (Icc 0 b) (g x)
  let s := fun x => iteratedDerivWithin 2 f (Icc 0 b) (g x)
  let q := fun x => iteratedDerivWithin 3 f (Icc 0 b) (g x)
  let z := fun x => iteratedDerivWithin 4 f (Icc 0 b) (g x)
  let A := fun x => -(p x)⁻¹^5
  let B := fun x => 10*s x*q x*(p x)⁻¹^6-15*(s x)^3*(p x)⁻¹^7
  let LA := 5*H*c⁻¹^7
  let LB := 10*H^2*c⁻¹^7+10*H*T*c⁻¹^7+105*H^3*c⁻¹^8+105*H^4*c⁻¹^9
  have hH : 0 ≤ H := (abs_nonneg _).trans (hcap 0 ⟨le_rfl,hb.le⟩).2.1
  have hT : 0 ≤ T := (abs_nonneg _).trans (hcap 0 ⟨le_rfl,hb.le⟩).2.2.2
  have hci : 0 ≤ c⁻¹ := inv_nonneg.mpr hc.le
  have hLA : 0 ≤ LA := by dsimp [LA]; positivity
  have hLB : 0 ≤ LB := by dsimp [LB]; positivity
  have hp (x : ℝ) (hx : x ∈ Icc 0 d) : 0 < p x := hc.trans_le (hcap _ (h.mapsTo_inv hx)).1
  have hpi (x : ℝ) (hx : x ∈ Icc 0 d) : (p x)⁻¹ ≤ c⁻¹ :=
    (inv_le_inv₀ (hp x hx) hc).mpr (hcap _ (h.mapsTo_inv hx)).1
  have hps (x : ℝ) (hx : x ∈ Icc 0 d) : |s x| ≤ H := (hcap _ (h.mapsTo_inv hx)).2.1
  have hpq (x : ℝ) (hx : x ∈ Icc 0 d) : |q x| ≤ H := (hcap _ (h.mapsTo_inv hx)).2.2.1
  have hpz (x : ℝ) (hx : x ∈ Icc 0 d) : |z x| ≤ T := (hcap _ (h.mapsTo_inv hx)).2.2.2
  have hder (x : ℝ) (hx : x ∈ Icc 0 d) :
      HasDerivWithinAt A (5*s x*(p x)⁻¹^7) (Icc 0 d) x ∧
      HasDerivWithinAt B (10*(q x)^2*(p x)⁻¹^7+10*s x*z x*(p x)⁻¹^7-
        105*(s x)^2*q x*(p x)⁻¹^8+105*(s x)^4*(p x)⁻¹^9) (Icc 0 d) x := by
    have hgx := h.mapsTo_inv hx
    have dg : HasDerivWithinAt g (p x)⁻¹ (Icc 0 d) x := by
      convert h.symm.hasDerivWithinAt (by norm_num) hx using 1
      exact (h.derivWithin_inv_eq (by norm_num) hx).symm
    have dp : HasDerivWithinAt p (s x*(p x)⁻¹) (Icc 0 d) x := by
      simpa only [p,s,iteratedDerivWithin_one,Function.comp_def] using
        (hasDerivWithinAt_iter h.contDiffOn hb (j := 1) (by norm_num) hgx).comp x dg h.mapsTo_inv
    have ds : HasDerivWithinAt s (q x*(p x)⁻¹) (Icc 0 d) x :=
      (hasDerivWithinAt_iter h.contDiffOn hb (j := 2) (by norm_num) hgx).comp x dg h.mapsTo_inv
    have dq : HasDerivWithinAt q (z x*(p x)⁻¹) (Icc 0 d) x :=
      (hasDerivWithinAt_iter h.contDiffOn hb (j := 3) (by norm_num) hgx).comp x dg h.mapsTo_inv
    constructor
    · convert ((dp.inv (hp x hx).ne').pow 5).neg using 1
      dsimp [A]
      ring
    · convert (((ds.const_mul 10).mul dq).mul ((dp.inv (hp x hx).ne').pow 6)).sub
        (((ds.pow 3).const_mul 15).mul ((dp.inv (hp x hx).ne').pow 7)) using 1
      dsimp [B]
      ring
  have hAb : ∀ x ∈ Icc 0 d, |A x| ≤ c⁻¹^5 := by
    intro x hx
    dsimp [A]
    simp only [abs_neg,abs_pow,abs_inv,abs_of_pos (hp x hx)]
    exact pow_le_pow_left₀ (inv_nonneg.mpr (hp x hx).le) (hpi x hx) 5
  have hAd : ∀ x ∈ Icc 0 d, |5*s x*(p x)⁻¹^7| ≤ LA := by
    intro x hx
    dsimp [LA]
    simp only [abs_mul,abs_pow,abs_inv,abs_of_pos (hp x hx)]
    rw [abs_of_pos (by norm_num : (0:ℝ)<5)]
    have hp0 := hp x hx
    gcongr <;> first | positivity | exact hps x hx | exact hpi x hx | exact (hcap _ (h.mapsTo_inv hx)).1
  have hBd : ∀ x ∈ Icc 0 d,
      |10*(q x)^2*(p x)⁻¹^7+10*s x*z x*(p x)⁻¹^7-
        105*(s x)^2*q x*(p x)⁻¹^8+105*(s x)^4*(p x)⁻¹^9| ≤ LB := by
    intro x hx
    calc _ ≤ |10*(q x)^2*(p x)⁻¹^7|+|10*s x*z x*(p x)⁻¹^7|+
        |105*(s x)^2*q x*(p x)⁻¹^8|+|105*(s x)^4*(p x)⁻¹^9| := by
          exact (abs_add_le _ _).trans (add_le_add
            ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
      _ = 10*|q x|^2*(p x)⁻¹^7+10*|s x| *|z x| *(p x)⁻¹^7+
          105*|s x|^2*|q x| *(p x)⁻¹^8+105*|s x|^4*(p x)⁻¹^9 := by
        simp only [abs_mul,abs_pow,abs_inv,abs_of_pos (hp x hx)]; norm_num
      _ ≤ 10*H^2*c⁻¹^7+10*H*T*c⁻¹^7+105*H^2*H*c⁻¹^8+105*H^4*c⁻¹^9 := by
        have hp0 := hp x hx
        gcongr <;> first | positivity | exact hpq x hx | exact hps x hx | exact hpz x hx | exact hpi x hx | exact (hcap _ (h.mapsTo_inv hx)).1
      _ = LB := by dsimp [LB]; ring
  have hAH := CtxGs187.holderSemi1_le_of_deriv_bound hβ.2 hLA
    (fun x hx => (hder x hx).1) hAd
  have hBH := CtxGs187.holderSemi1_le_of_deriv_bound hβ.2 hLB
    (fun x hx => (hder x hx).2) hBd
  simp only [sub_zero] at hAH hBH
  have h3 : IsIncrDiffeoOn 3 f g (Icc 0 b) (Icc 0 d) :=
    { h with contDiffOn := h.contDiffOn.of_le (by norm_num)
             contDiffOn_inv := h.contDiffOn_inv.of_le (by norm_num) }
  have hglip : ∀ x ∈ Icc 0 d, ∀ y ∈ Icc 0 d, |g x-g y| ≤ c⁻¹*|x-y| :=
    Cext206.Gauge3.ctxGc_G_lipschitz h3.symm (fun x hx => by
      rw [h.derivWithin_inv_eq (by norm_num) hx]
      exact hpi x hx)
  have hzH : ∀ x ∈ Icc 0 d, ∀ y ∈ Icc 0 d,
      |z x-z y| ≤ (E*(c⁻¹)^β)*|x-y|^β := by
    intro x hx y hy
    have hEF := (hE.trans_lt ENNReal.ofReal_lt_top).ne
    have hER : (holderSemi1 β (Icc 0 b) (iteratedDerivWithin 4 f (Icc 0 b))).toReal ≤ E := by
      simpa only [ENNReal.toReal_ofReal hE0] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hE
    calc _ ≤ E*|g x-g y|^β :=
          (abs_sub_le_holderSemi1 hEF (h.mapsTo_inv hx) (h.mapsTo_inv hy)).trans
            (mul_le_mul_of_nonneg_right hER (Real.rpow_nonneg (abs_nonneg _) _))
      _ ≤ E*(c⁻¹*|x-y|)^β := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) (hglip x hx y hy) hβ.1) hE0
      _ = _ := by rw [Real.mul_rpow hci (abs_nonneg _)]; ring
  have hAR : (holderSemi1 β (Icc 0 d) A).toReal ≤ LA*d^(1-β) := by
    simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ LA*d^(1-β))] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hAH
  have hBR : (holderSemi1 β (Icc 0 d) B).toReal ≤ LB*d^(1-β) := by
    simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ LB*d^(1-β))] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hBH
  apply CextO2.holderSemi1_le_of_pair_bound
  intro x hx y hy _
  have hAxy : |A x-A y| ≤ (LA*d^(1-β))*|x-y|^β :=
    (abs_sub_le_holderSemi1 (hAH.trans_lt ENNReal.ofReal_lt_top).ne hx hy).trans (mul_le_mul_of_nonneg_right hAR (Real.rpow_nonneg (abs_nonneg _) _))
  have hBxy : |B x-B y| ≤ (LB*d^(1-β))*|x-y|^β :=
    (abs_sub_le_holderSemi1 (hBH.trans_lt ENNReal.ofReal_lt_top).ne hx hy).trans (mul_le_mul_of_nonneg_right hBR (Real.rpow_nonneg (abs_nonneg _) _))
  have hprod := holder_product_pair (hpz x hx) (hAb y hy) (hzH x hx y hy) hAxy hT (by positivity : 0 ≤ c⁻¹^5)
  have he (x : ℝ) (hx : x ∈ Icc 0 d) :
      iteratedDerivWithin 4 g (Icc 0 d) x = z x*A x+B x := by
    rw [inverse_fourth_formula hb hd h x hx]
    dsimp [z,A,B,p,s,q]
    ring
  rw [he x hx,he y hy]
  calc _ = |(z x*A x-z y*A y)+(B x-B y)| := by congr 1; ring
    _ ≤ |z x*A x-z y*A y|+|B x-B y| := abs_add_le _ _
    _ ≤ (T*(LA*d^(1-β))+(E*(c⁻¹)^β)*c⁻¹^5)*|x-y|^β+
        (LB*d^(1-β))*|x-y|^β := add_le_add hprod hBxy
    _ = _ := by dsimp [LA,LB]; ring

end CriticalCollapse.Upg277

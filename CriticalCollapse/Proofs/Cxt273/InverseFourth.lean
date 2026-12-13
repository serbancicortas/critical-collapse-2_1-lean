module

public import CriticalCollapse.Proofs.Cext206.InverseHolder

@[expose] public section
namespace CriticalCollapse.Cxt273
open Set DoubleNull YClass ZClass Cext206
open scoped ENNReal

/-- Graph node C3-UPG#base, inverse gauge calculus: the fourth derivative of an increasing C4 inverse is the
source chain-rule expression, with all derivatives within the intervals. -/
theorem inverse_fourth_formula {b d : ℝ} {f g : ℝ → ℝ}
    (hb : 0 < b) (hd : 0 < d)
    (h : IsIncrDiffeoOn 4 f g (Icc 0 b) (Icc 0 d)) :
    ∀ x ∈ Icc 0 d,
      iteratedDerivWithin 4 g (Icc 0 d) x =
        -iteratedDerivWithin 4 f (Icc 0 b) (g x)*(derivWithin f (Icc 0 b) (g x))⁻¹^5 +
        10*iteratedDerivWithin 2 f (Icc 0 b) (g x)*
          iteratedDerivWithin 3 f (Icc 0 b) (g x)*(derivWithin f (Icc 0 b) (g x))⁻¹^6 -
        15*(iteratedDerivWithin 2 f (Icc 0 b) (g x))^3*(derivWithin f (Icc 0 b) (g x))⁻¹^7 := by
  have h3 : IsIncrDiffeoOn 3 f g (Icc 0 b) (Icc 0 d) :=
    { h with contDiffOn := h.contDiffOn.of_le (by norm_num)
             contDiffOn_inv := h.contDiffOn_inv.of_le (by norm_num) }
  let p := fun x => derivWithin f (Icc 0 b) (g x)
  let s := fun x => iteratedDerivWithin 2 f (Icc 0 b) (g x)
  let q := fun x => iteratedDerivWithin 3 f (Icc 0 b) (g x)
  have he : EqOn (iteratedDerivWithin 3 g (Icc 0 d))
      (fun x => -(q x)*(p x)⁻¹^4+3*(s x)^2*(p x)⁻¹^5) (Icc 0 d) := by
    intro x hx
    have hh := (Inv.gtCtInvp_inverseDerivativeFormulas h3 (g x) (h.mapsTo_inv hx)).2
    rw [h.rightInvOn hx] at hh
    simpa only [p,s,q,div_eq_mul_inv,inv_pow,neg_mul] using hh
  intro x hx
  have hgx := h.mapsTo_inv hx
  have hpn : p x ≠ 0 := (h.derivWithin_pos (by norm_num) hgx).ne'
  have dg : HasDerivWithinAt g (p x)⁻¹ (Icc 0 d) x := by
    convert h.symm.hasDerivWithinAt (by norm_num) hx using 1
    exact (h.derivWithin_inv_eq (by norm_num) hx).symm
  have dp : HasDerivWithinAt p (s x*(p x)⁻¹) (Icc 0 d) x := by
    have hh := (hasDerivWithinAt_iter h.contDiffOn hb (j := 1) (by norm_num) hgx).comp x dg h.mapsTo_inv
    simpa only [iteratedDerivWithin_one,p,s,Function.comp_def] using hh
  have ds : HasDerivWithinAt s (q x*(p x)⁻¹) (Icc 0 d) x :=
    (hasDerivWithinAt_iter h.contDiffOn hb (j := 2) (by norm_num) hgx).comp x dg h.mapsTo_inv
  have dq : HasDerivWithinAt q
      (iteratedDerivWithin 4 f (Icc 0 b) (g x)*(p x)⁻¹) (Icc 0 d) x :=
    (hasDerivWithinAt_iter h.contDiffOn hb (j := 3) (by norm_num) hgx).comp x dg h.mapsTo_inv
  have hder := (dq.neg.mul ((dp.inv hpn).pow 4)).add
    (((ds.pow 2).const_mul 3).mul ((dp.inv hpn).pow 5))
  rw [iteratedDerivWithin_succ,derivWithin_congr he (he hx)]
  change HasDerivWithinAt (fun y => -(q y)*(p y)⁻¹^4+3*(s y)^2*(p y)⁻¹^5) _ (Icc 0 d) x at hder
  have hderEq := hder.derivWithin (uniqueDiffOn_Icc hd x hx)
  rw [hderEq]
  change _ = -iteratedDerivWithin 4 f (Icc 0 b) (g x)*(p x)⁻¹^5+
    10*s x*q x*(p x)⁻¹^6-15*(s x)^3*(p x)⁻¹^7
  simp only [Pi.pow_apply,Pi.inv_apply,Pi.neg_apply]
  norm_num
  field_simp
  ring

/-- Graph node C3-UPG#base, inverse gauge regularity: finite beta Holder fourth derivative survives an increasing
C4 change to its inverse, for 0≤beta≤1. No global regularity is assumed. -/
theorem inverse_fourth_holder {b d β : ℝ} {f g : ℝ → ℝ}
    (hb : 0 < b) (hd : 0 < d) (hβ : 0 ≤ β ∧ β ≤ 1)
    (h : IsIncrDiffeoOn 4 f g (Icc 0 b) (Icc 0 d))
    (hF : holderSemi1 β (Icc 0 b) (iteratedDerivWithin 4 f (Icc 0 b)) < ⊤) :
    holderSemi1 β (Icc 0 d) (iteratedDerivWithin 4 g (Icc 0 d)) < ⊤ := by
  have h3 : IsIncrDiffeoOn 3 f g (Icc 0 b) (Icc 0 d) :=
    { h with contDiffOn := h.contDiffOn.of_le (by norm_num)
             contDiffOn_inv := h.contDiffOn_inv.of_le (by norm_num) }
  let p := fun x => derivWithin f (Icc 0 b) (g x)
  let s := fun x => iteratedDerivWithin 2 f (Icc 0 b) (g x)
  let q := fun x => iteratedDerivWithin 3 f (Icc 0 b) (g x)
  let z := iteratedDerivWithin 4 f (Icc 0 b) ∘ g
  have hp : ContDiffOn ℝ 1 p (Icc 0 d) :=
    (h3.contDiffOn_derivWithin.of_le (by norm_num)).comp
      (h.contDiffOn_inv.of_le (by norm_num)) h.mapsTo_inv
  have hs : ContDiffOn ℝ 1 s (Icc 0 d) :=
    ((contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin (n := 2) h.uniqueDiffOn).mp h3.contDiffOn).2.comp
      (h.contDiffOn_inv.of_le (by norm_num)) h.mapsTo_inv
  have hq : ContDiffOn ℝ 1 q (Icc 0 d) :=
    ((contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin (n := 3) h.uniqueDiffOn).mp h.contDiffOn).2.comp
      (h.contDiffOn_inv.of_le (by norm_num)) h.mapsTo_inv
  have hpn : ∀ x ∈ Icc 0 d, p x ≠ 0 :=
    fun x hx => (h.derivWithin_pos (by norm_num) (h.mapsTo_inv hx)).ne'
  have hA : ContDiffOn ℝ 1 (fun x => -(p x)⁻¹^5) (Icc 0 d) :=
    ((hp.inv hpn).pow 5).neg
  have hB : ContDiffOn ℝ 1 (fun x => 10*s x*q x*(p x)⁻¹^6-15*(s x)^3*(p x)⁻¹^7) (Icc 0 d) :=
    (((contDiffOn_const.mul hs).mul hq).mul ((hp.inv hpn).pow 6)).sub
      ((contDiffOn_const.mul (hs.pow 3)).mul ((hp.inv hpn).pow 7))
  obtain ⟨c,hc,hslopes⟩ := Gauge3.ctxGc_compact_slopes h3.symm
  have hz : holderSemi1 β (Icc 0 d) z < ⊤ := ctxGc_holder_comp_finite hβ.1 (inv_nonneg.mpr hc.le)
    h.mapsTo_inv (Gauge3.ctxGc_G_lipschitz h3.symm (fun x hx => (hslopes x hx).2)) hF
  have hzc : ContinuousOn z (Icc 0 d) :=
    (h.contDiffOn.continuousOn_iteratedDerivWithin (by norm_num) h.uniqueDiffOn).comp
      h.contDiffOn_inv.continuousOn h.mapsTo_inv
  have hprod := ctxGc_holder_mul_finite isCompact_Icc hzc hA.continuousOn hz
    (ctxGc_c1_holder_finite hd hβ.2 hA)
  have hsum := ctxGc_holder_add_finite hprod (ctxGc_c1_holder_finite hd hβ.2 hB)
  have he := inverse_fourth_formula hb hd h
  have hcongr : holderSemi1 β (Icc 0 d) (iteratedDerivWithin 4 g (Icc 0 d)) =
      holderSemi1 β (Icc 0 d) (fun x => z x*(-(p x)⁻¹^5)+
        (10*s x*q x*(p x)⁻¹^6-15*(s x)^3*(p x)⁻¹^7)) := by
    unfold holderSemi1
    apply iSup_congr
    intro x
    apply iSup_congr
    intro hx
    apply iSup_congr
    intro y
    apply iSup_congr
    intro hy
    have heq (t : ℝ) (ht : t ∈ Icc 0 d) : iteratedDerivWithin 4 g (Icc 0 d) t =
        z t*(-(p t)⁻¹^5)+(10*s t*q t*(p t)⁻¹^6-15*(s t)^3*(p t)⁻¹^7) := by
      rw [he t ht]
      dsimp only [p,s,q,z,Function.comp_apply]
      ring
    rw [heq x hx,heq y hy]
  rw [hcongr]
  exact hsum

end CriticalCollapse.Cxt273

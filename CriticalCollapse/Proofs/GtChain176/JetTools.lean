module

public import CriticalCollapse.Proofs.GtCore148.HigherWords
public import CriticalCollapse.Proofs.CtxHol3.Transport

@[expose] public section
namespace CriticalCollapse.GtChain176
open Set GtCt14 GtCore148 Loc4b CtxHol

/-- Graph node C3-HOL: bounded jets are closed under
addition, with the sum of their numerical bounds. -/
theorem c3Hol_jet_add {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D) {n : ℕ}
    {f g : ℝ × ℝ → ℝ} {A B : ℝ} (cf : ContDiffOn ℝ n f D) (cg : ContDiffOn ℝ n g D)
    (bf : JetDist n D f (fun _ => 0) A) (bg : JetDist n D g (fun _ => 0) B) :
    JetDist n D (fun p => f p+g p) (fun _ => 0) (A+B) := by
  simpa only [zero_add] using jetDist_add hD cf contDiffOn_const cg contDiffOn_const bf bg

/-- Graph node C3-HOL: a C¹ field with a bounded
first jet is Lipschitz along both characteristic legs of a rectangle. -/
theorem c3Hol_jet_lipschitz {u₀ u₁ v₀ v₁ B : ℝ} {f : ℝ × ℝ → ℝ}
    (cf : ContDiffOn ℝ 1 f (Icc u₀ u₁ ×ˢ Icc v₀ v₁))
    (bf : JetDist 1 (Icc u₀ u₁ ×ˢ Icc v₀ v₁) f (fun _ => 0) B) :
    (∀ u ∈ Icc u₀ u₁, ∀ u' ∈ Icc u₀ u₁, ∀ v ∈ Icc v₀ v₁,
      |f (u,v)-f (u',v)| ≤ B*|u-u'|) ∧
    (∀ u ∈ Icc u₀ u₁, ∀ v ∈ Icc v₀ v₁, ∀ v' ∈ Icc v₀ v₁,
      |f (u,v)-f (u,v')| ≤ B*|v-v'|) := by
  constructor
  · intro u hu u' hu' v hv
    have hd := fun t ht => Calc.hasDerivWithinAt_slice_partialU hv (cf.differentiableOn one_ne_zero (t,v) ⟨ht,hv⟩)
    have hb : ∀ t ∈ Icc u₀ u₁, ‖partialU (Icc u₀ u₁ ×ˢ Icc v₀ v₁) f (t,v)‖ ≤ B := by
      intro t ht
      simpa only [pd,ite_true,sub_zero,Real.norm_eq_abs] using (bf.pd_zero true).zero (t,v) ⟨ht,hv⟩
    simpa only [Real.norm_eq_abs] using
      (convex_Icc u₀ u₁).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun t => f (t,v)) hd hb hu' hu
  · intro u hu v hv v' hv'
    have hd := fun t ht => Calc.hasDerivWithinAt_slice_partialV hu (cf.differentiableOn one_ne_zero (u,t) ⟨hu,ht⟩)
    have hb : ∀ t ∈ Icc v₀ v₁, ‖partialV (Icc u₀ u₁ ×ˢ Icc v₀ v₁) f (u,t)‖ ≤ B := by
      intro t ht
      simpa only [pd,Bool.false_eq_true,ite_false,sub_zero,Real.norm_eq_abs] using (bf.pd_zero false).zero (u,t) ⟨hu,ht⟩
    simpa only [Real.norm_eq_abs] using
      (convex_Icc v₀ v₁).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun t => f (u,t)) hd hb hv' hv

/-- Graph node C3-HOL: bounded C¹ jets give
Hölder bounds at every exponent in [0,1] on arbitrary bounded rectangles. -/
theorem c3Hol_jet_holder {u₀ u₁ v₀ v₁ B γ ell : ℝ} {f : ℝ × ℝ → ℝ}
    (hB : 0 ≤ B) (hell : 1 ≤ ell) (huLen : u₁-u₀ ≤ ell) (hvLen : v₁-v₀ ≤ ell)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (cf : ContDiffOn ℝ 1 f (Icc u₀ u₁ ×ˢ Icc v₀ v₁))
    (bf : JetDist 1 (Icc u₀ u₁ ×ˢ Icc v₀ v₁) f (fun _ => 0) B) :
    ZClass.holderSemi γ (Icc u₀ u₁ ×ˢ Icc v₀ v₁) f ≤ ENNReal.ofReal (B*ell+B*ell) := by
  have hl := c3Hol_jet_lipschitz cf bf
  apply ctxHol_holderSemi_two_legs hγ0 (by positivity) (by positivity)
  · intro u hu u' hu' v hv
    exact (hl.1 u hu u' hu' v hv).trans
      (Long.ctxHol_lipschitz_to_holder hell hγ0 hγ1 hB (abs_le.mpr
        ⟨by linarith [hu.1,hu.2,hu'.1,hu'.2],by linarith [hu.1,hu.2,hu'.1,hu'.2]⟩))
  · intro u hu v hv v' hv'
    exact (hl.2 u hu v hv v' hv').trans
      (Long.ctxHol_lipschitz_to_holder hell hγ0 hγ1 hB (abs_le.mpr
        ⟨by linarith [hv.1,hv.2,hv'.1,hv'.2],by linarith [hv.1,hv.2,hv'.1,hv'.2]⟩))

end CriticalCollapse.GtChain176

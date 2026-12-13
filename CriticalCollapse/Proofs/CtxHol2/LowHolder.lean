module

public import CriticalCollapse.Proofs.CtxHol2.Geometry
public import CriticalCollapse.Proofs.CtxHol2.NullBounds
public import CriticalCollapse.Proofs.CtxHol.RectangleHolder

@[expose] public section

namespace CriticalCollapse.CtxHol

open Set ZClass

/-- Graph node CTX-HOL: low-order bounds on
both coordinate derivatives give all exponents in [0,1] on unit-side rectangles,
with the absolute Euclidean factor two. -/
theorem ctxHol_pair_of_partials {u₀ u₁ v₀ v₁ γ B : ℝ} {f : ℝ × ℝ → ℝ}
    (huLen : u₁-u₀ ≤ 1) (hvLen : v₁-v₀ ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hB : 0 ≤ B) (hf : DifferentiableOn ℝ f (Icc u₀ u₁ ×ˢ Icc v₀ v₁))
    (hU : ∀ p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁, |partialU (Icc u₀ u₁ ×ˢ Icc v₀ v₁) f p| ≤ B)
    (hV : ∀ p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁, |partialV (Icc u₀ u₁ ×ˢ Icc v₀ v₁) f p| ≤ B) :
    ∀ p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁, ∀ q ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁,
      |f p-f q| ≤ (2*B)*zDist p q^γ := by
  suffices hh : ∀ p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁, ∀ q ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁,
      |f p-f q| ≤ (B+B)*zDist p q^γ by simpa only [two_mul] using hh
  apply ctxHol_two_legs (f := f) hγ0 hB hB
  · intro u hu u' hu' v hv
    have hm := (convex_Icc u₀ u₁).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun u => f (u,v)) (f' := fun u => partialU (Icc u₀ u₁ ×ˢ Icc v₀ v₁) f (u,v)) (C := B)
      (fun u hu => Calc.hasDerivWithinAt_slice_partialU hv (hf (u,v) ⟨hu,hv⟩))
      (fun u hu => by simpa only [Real.norm_eq_abs] using hU (u,v) ⟨hu,hv⟩) hu' hu
    have hw : |u-u'| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1,hu.2,hu'.1,hu'.2],by linarith [hu.1,hu.2,hu'.1,hu'.2]⟩
    exact (by simpa only [Real.norm_eq_abs] using hm : |f (u,v)-f (u',v)| ≤ B* |u-u'|).trans
      (ctxHol_lipschitz_to_holder hγ1 hB hw)
  · intro u hu v hv v' hv'
    have hm := (convex_Icc v₀ v₁).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun v => f (u,v)) (f' := fun v => partialV (Icc u₀ u₁ ×ˢ Icc v₀ v₁) f (u,v)) (C := B)
      (fun v hv => Calc.hasDerivWithinAt_slice_partialV hu (hf (u,v) ⟨hu,hv⟩))
      (fun v hv => by simpa only [Real.norm_eq_abs] using hV (u,v) ⟨hu,hv⟩) hv' hv
    have hw : |v-v'| ≤ 1 := abs_le.mpr ⟨by linarith [hv.1,hv.2,hv'.1,hv'.2],by linarith [hv.1,hv.2,hv'.1,hv'.2]⟩
    exact (by simpa only [Real.norm_eq_abs] using hm : |f (u,v)-f (u,v')| ≤ B* |v-v'|).trans
      (ctxHol_lipschitz_to_holder hγ1 hB hw)

/-- Graph node CTX-HOL: radius, positive lapse,
and first radius derivatives have uniform low-order Holder bounds, independent
of top-order source sizes. -/
theorem ctxHol_low_holder_pairs {Λ r₀ k u₀ u₁ v₀ v₁ γ : ℝ}
    (hu : u₀ < u₁) (hv : v₀ < v₁) (huLen : u₁-u₀ ≤ 1) (hvLen : v₁-v₀ ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 2 Λ (Icc u₀ u₁ ×ˢ Icc v₀ v₁) Ω2 r φ)
    (hb : BaseBounds Λ r₀ k (Icc u₀ u₁ ×ˢ Icc v₀ v₁) Ω2 r φ) :
    let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
    ∀ p ∈ Q, ∀ q ∈ Q,
      |r p-r q| ≤ (2*k)*zDist p q^γ ∧
      |Ω2 p-Ω2 q| ≤ (2*k^2)*zDist p q^γ ∧
      |partialU Q r p-partialU Q r q| ≤ (2*k)*zDist p q^γ ∧
      |partialV Q r p-partialV Q r q| ≤ (2*k)*zDist p q^γ := by
  dsimp only
  let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
  have hk : 0 ≤ k := by have hh := hb.1; linarith
  have hlow := fun p hp => ctxHol_base_null_bounds hu hv hsol hb (p := p) hp
  have hr1 := ctxHol_pair_of_partials huLen hvLen hγ0 hγ1 hk
    (hsol.2.2.2.1.differentiableOn (by norm_num))
    (fun p hp => (hlow p hp).2.2.2.2.1.1) (fun p hp => (hlow p hp).2.2.2.2.1.2)
  have hΩU : ∀ p ∈ Q, |partialU Q Ω2 p| ≤ k^2 := by
    intro p hp
    rw [(ctxHol_lapse_derivatives hsol hp).1,abs_mul]
    have hh := hlow p hp
    nlinarith only [mul_le_mul hh.1 hh.2.2.2.1.1 (abs_nonneg _) hk]
  have hΩV : ∀ p ∈ Q, |partialV Q Ω2 p| ≤ k^2 := by
    intro p hp
    rw [(ctxHol_lapse_derivatives hsol hp).2,abs_mul]
    have hh := hlow p hp
    nlinarith only [mul_le_mul hh.1 hh.2.2.2.1.2 (abs_nonneg _) hk]
  have hΩ := ctxHol_pair_of_partials huLen hvLen hγ0 hγ1 (sq_nonneg k)
    (hsol.2.2.1.differentiableOn (by norm_num)) hΩU hΩV
  have hr2 : ContDiffOn ℝ 2 r Q := hsol.2.2.2.1.of_le (by norm_num)
  have hru := ctxHol_pair_of_partials huLen hvLen hγ0 hγ1 hk
    ((Calc.contDiffOn_partialU hsol.2.1 (n := 1) hr2).differentiableOn one_ne_zero)
    (fun p hp => (hlow p hp).2.2.2.2.2.1) (fun p hp => (hlow p hp).2.2.2.2.2.2.2.1)
  have hrv := ctxHol_pair_of_partials huLen hvLen hγ0 hγ1 hk
    ((Calc.contDiffOn_partialV hsol.2.1 (n := 1) hr2).differentiableOn one_ne_zero)
    (fun p hp => (hlow p hp).2.2.2.2.2.2.1) (fun p hp => (hlow p hp).2.2.2.2.2.2.2.2)
  intro p hp q hq
  exact ⟨hr1 p hp q hq,hΩ p hp q hq,hru p hp q hq,hrv p hp q hq⟩

/-- Graph node CTX-HOL: a finite real upper
bound for a Holder seminorm yields the corresponding pair bound directly. -/
theorem ctxHol_pair_of_holder_bound {Q : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {γ C : ℝ}
    (hC : 0 ≤ C) (hh : holderSemi γ Q f ≤ ENNReal.ofReal C) :
    ∀ p ∈ Q, ∀ q ∈ Q, |f p-f q| ≤ C*zDist p q^γ := by
  intro p hp q hq
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hh
  have hr : (holderSemi γ Q f).toReal ≤ C := by
    simpa only [ENNReal.toReal_ofReal hC] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
  exact (abs_sub_le_holderSemi hfin hp hq).trans
    (mul_le_mul_of_nonneg_right hr (Real.rpow_nonneg (zDist_nonneg _ _) _))

end CriticalCollapse.CtxHol

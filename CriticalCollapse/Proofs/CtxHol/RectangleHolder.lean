module

public import CriticalCollapse.Proofs.CtxHol.Linear
public import CriticalCollapse.Proofs.CtxHol.System

@[expose] public section

namespace CriticalCollapse.CtxHol

open Set MeasureTheory intervalIntegral

/-- Graph node CTX-HOL: the short-interval pair
estimate has a constant independent of side lengths and the Holder exponent. -/
theorem ctxHol_linear_pair_short {a b K L M T E d γ : ℝ} {f g A C B R : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hA : ContinuousOn A (Icc a b)) (hC : ContinuousOn C (Icc a b))
    (hB : ContinuousOn B (Icc a b)) (hR : ContinuousOn R (Icc a b))
    (hd : 0 < d) (hK : 0 ≤ K) (hL : 0 ≤ L) (hM : 0 ≤ M) (hT : 0 ≤ T) (hE : 0 ≤ E)
    (hlen : b - a ≤ 1)
    (hAb : ∀ t ∈ Icc a b, |A t| ≤ K) (hgb : ∀ t ∈ Icc a b, |g t| ≤ T)
    (hAd : ∀ t ∈ Icc a b, |A t - C t| ≤ L * d ^ γ)
    (hBd : ∀ t ∈ Icc a b, |B t - R t| ≤ M * d ^ γ)
    (hedge : |f a - g a| ≤ E * d ^ γ)
    (heqf : ∀ t ∈ Icc a b, f t = f a + ∫ s in a..t, (A s * f s + B s))
    (heqg : ∀ t ∈ Icc a b, g t = g a + ∫ s in a..t, (C s * g s + R s)) :
    ∀ t ∈ Icc a b,
      |f t - g t| ≤ (E + L * T + M) * Real.exp K * d ^ γ := by
  intro t ht
  have hmain := ctxHol_linear_pair hf hg hA hC hB hR hd hK hL hM hT
    hAb hgb hAd hBd hedge heqf heqg t ht
  have hnon : 0 ≤ L * T + M := by positivity
  have hsmall : E + (b - a) * (L * T + M) ≤ E + L * T + M := by
    nlinarith [mul_le_mul_of_nonneg_right hlen hnon]
  have hexp : Real.exp (K * (t - a)) ≤ Real.exp K :=
    Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left (by linarith [ht.2] : t - a ≤ 1) hK])
  exact hmain.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul hsmall hexp (Real.exp_pos _).le (by positivity)) (Real.rpow_nonneg hd.le _))

/-- Graph node CTX-HOL: the scalar transport
identity from actual within-interval transverse derivatives and continuous forcing. -/
theorem ctxHol_transport_identity {a b : ℝ} {f R : ℝ → ℝ}
    (hR : ContinuousOn R (Icc a b))
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt f (R t) (Icc a b) t) :
    ∀ t ∈ Icc a b, f t = f a + ∫ s in a..t, R s := by
  intro t ht
  have hsub : uIcc a t ⊆ Icc a b := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc_right ht.2
  exact GGGou.ftc_uIcc (fun s hs => (hd s (hsub hs)).mono hsub) (hR.mono hsub)

/-- Graph node CTX-HOL: a continuous linear
transport field has a full two-dimensional Holder estimate. Per-pair Gronwall is
run before taking the interior seminorm; no finite interior Holder norm is assumed.
The estimate is uniform in all side lengths at most one and all `gamma` in `[0,1]`. -/
theorem ctxHol_linear_rectangle_holder
    {u₀ u₁ v₀ v₁ γ K L M T B E : ℝ} {f A R : ℝ × ℝ → ℝ}
    (_hv₀ : v₀ ≤ v₁) (huLen : u₁ - u₀ ≤ 1) (hvLen : v₁ - v₀ ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (hM : 0 ≤ M) (hT : 0 ≤ T) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hf : ContinuousOn f (Icc u₀ u₁ ×ˢ Icc v₀ v₁))
    (hA : ContinuousOn A (Icc u₀ u₁ ×ˢ Icc v₀ v₁))
    (hR : ContinuousOn R (Icc u₀ u₁ ×ˢ Icc v₀ v₁))
    (hAb : ∀ p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁, |A p| ≤ K)
    (hRb : ∀ p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁, |R p| ≤ B)
    (hfb : ∀ p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁, |f p| ≤ T)
    (hAlip : ∀ u ∈ Icc u₀ u₁, ∀ u' ∈ Icc u₀ u₁, ∀ v ∈ Icc v₀ v₁,
      |A (u,v) - A (u',v)| ≤ L * |u-u'|)
    (hRlip : ∀ u ∈ Icc u₀ u₁, ∀ u' ∈ Icc u₀ u₁, ∀ v ∈ Icc v₀ v₁,
      |R (u,v) - R (u',v)| ≤ M * |u-u'|)
    (hedge : ∀ u ∈ Icc u₀ u₁, ∀ u' ∈ Icc u₀ u₁,
      |f (u,v₀) - f (u',v₀)| ≤ E * |u-u'| ^ γ)
    (hd : ∀ p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁,
      HasDerivWithinAt (fun v => f (p.1,v)) (A p * f p + R p) (Icc v₀ v₁) p.2) :
    ZClass.holderSemi γ (Icc u₀ u₁ ×ˢ Icc v₀ v₁) f ≤
      ENNReal.ofReal ((E + L * T + M) * Real.exp K + (K * T + B)) := by
  have hc (g : ℝ × ℝ → ℝ) (hg : ContinuousOn g (Icc u₀ u₁ ×ˢ Icc v₀ v₁))
      (u : ℝ) (hu : u ∈ Icc u₀ u₁) : ContinuousOn (fun v => g (u,v)) (Icc v₀ v₁) :=
    hg.comp (Continuous.continuousOn (by fun_prop)) (fun _ hv => ⟨hu,hv⟩)
  have hwidth {x y : ℝ} (hx : x ∈ Icc u₀ u₁) (hy : y ∈ Icc u₀ u₁) : |x-y| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hx.1,hx.2,hy.1,hy.2], by linarith [hx.1,hx.2,hy.1,hy.2]⟩
  have hid (u : ℝ) (hu : u ∈ Icc u₀ u₁) :=
    ctxHol_transport_identity (f := fun v => f (u,v))
      (R := fun v => A (u,v) * f (u,v) + R (u,v)) ((hc A hA u hu).mul (hc f hf u hu) |>.add (hc R hR u hu))
      (fun v hv => hd (u,v) ⟨hu,hv⟩)
  apply ctxHol_holderSemi_two_legs hγ0 (by positivity) (by positivity)
  · intro u hu u' hu' v hv
    by_cases heq : u = u'
    · subst u'
      simp only [sub_self, abs_zero]
      positivity
    · exact ctxHol_linear_pair_short (hc f hf u hu) (hc f hf u' hu')
        (hc A hA u hu) (hc A hA u' hu') (hc R hR u hu) (hc R hR u' hu')
        (abs_pos.mpr (sub_ne_zero.mpr heq)) hK hL hM hT hE hvLen
        (fun t ht => hAb (u,t) ⟨hu,ht⟩) (fun t ht => hfb (u',t) ⟨hu',ht⟩)
        (fun t ht => (hAlip u hu u' hu' t ht).trans
          (ctxHol_lipschitz_to_holder hγ1 hL (hwidth hu hu')))
        (fun t ht => (hRlip u hu u' hu' t ht).trans
          (ctxHol_lipschitz_to_holder hγ1 hM (hwidth hu hu')))
        (hedge u hu u' hu') (hid u hu) (hid u' hu') v hv
  · intro u hu v hv v' hv'
    have hbound : ∀ t ∈ Icc v₀ v₁, |A (u,t) * f (u,t) + R (u,t)| ≤ K * T + B := by
      intro t ht
      calc |A (u,t) * f (u,t) + R (u,t)| ≤ |A (u,t) * f (u,t)| + |R (u,t)| := abs_add_le _ _
        _ ≤ K * T + B := by
          rw [abs_mul]
          exact add_le_add (mul_le_mul (hAb (u,t) ⟨hu,ht⟩) (hfb (u,t) ⟨hu,ht⟩)
            (abs_nonneg _) hK) (hRb (u,t) ⟨hu,ht⟩)
    have hmean := (convex_Icc v₀ v₁).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t => f (u,t)) (f' := fun t => A (u,t) * f (u,t) + R (u,t)) (C := K * T + B)
      (fun t ht => hd (u,t) ⟨hu,ht⟩) (fun t ht => by simpa only [Real.norm_eq_abs] using hbound t ht) hv' hv
    have hlen : |v-v'| ≤ 1 := abs_le.mpr ⟨by linarith [hv.1,hv.2,hv'.1,hv'.2],
      by linarith [hv.1,hv.2,hv'.1,hv'.2]⟩
    have hm : |f (u,v) - f (u,v')| ≤ (K * T + B) * |v-v'| := by
      simpa only [Real.norm_eq_abs] using hmean
    exact hm.trans (ctxHol_lipschitz_to_holder hγ1 (by positivity) hlen)

end CriticalCollapse.CtxHol

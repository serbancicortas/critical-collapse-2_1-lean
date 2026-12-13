module

public import CriticalCollapse.Proofs.CtxHol2.Handoff
public import CriticalCollapse.Proofs.C3Gauge.Glue

@[expose] public section

namespace CriticalCollapse.CtxHol.Long

open Set CentreExt Loc4b ZClass MeasureTheory intervalIntegral

/-- Graph node CTX-HOL: changing a Holder exponent
on an interval of bounded length costs at most that length enlarged to one. -/
theorem ctxHol_rpow_lower {d α γ ell : ℝ} (hd : 0 ≤ d) (hell : 1 ≤ ell)
    (hlen : d ≤ ell) (hγ : 0 ≤ γ) (hγα : γ ≤ α) (hα : α ≤ 1) :
    d ^ α ≤ ell * d ^ γ := by
  by_cases hsmall : d ≤ 1
  · have h := Real.rpow_le_rpow_of_exponent_ge' hd hsmall hγ hγα
    exact h.trans (le_mul_of_one_le_left (Real.rpow_nonneg hd _) hell)
  · have hd1 : 1 ≤ d := (lt_of_not_ge hsmall).le
    have ha : d ^ α ≤ d := by simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hd1 hα
    exact ha.trans (hlen.trans (le_mul_of_one_le_right (by linarith) (Real.one_le_rpow hd1 hγ)))

/-- Graph node CTX-HOL: uniformly converting
Lipschitz control to Holder control on a bounded arbitrary-length interval. -/
theorem ctxHol_lipschitz_to_holder {x y γ C ell : ℝ} (hell : 1 ≤ ell)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hC : 0 ≤ C) (hlen : |x-y| ≤ ell) :
    C * |x-y| ≤ (C*ell) * |x-y| ^ γ := by
  have hh := ctxHol_rpow_lower (abs_nonneg (x-y)) hell hlen hγ0 hγ1 le_rfl
  simpa only [Real.rpow_one,mul_assoc] using mul_le_mul_of_nonneg_left hh hC

/-- Graph node CTX-HOL: the arbitrary-length pair
estimate has a constant depending only on the length bound and coefficients, before the Holder exponent. -/
theorem ctxHol_linear_pair_length {a b K L M T E d γ ell : ℝ} {f g A C B R : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hA : ContinuousOn A (Icc a b)) (hC : ContinuousOn C (Icc a b))
    (hB : ContinuousOn B (Icc a b)) (hR : ContinuousOn R (Icc a b))
    (hd : 0 < d) (hK : 0 ≤ K) (hL : 0 ≤ L) (hM : 0 ≤ M) (hT : 0 ≤ T) (hE : 0 ≤ E)
    (hell : 1 ≤ ell) (hlen : b - a ≤ ell)
    (hAb : ∀ t ∈ Icc a b, |A t| ≤ K) (hgb : ∀ t ∈ Icc a b, |g t| ≤ T)
    (hAd : ∀ t ∈ Icc a b, |A t - C t| ≤ L * d ^ γ)
    (hBd : ∀ t ∈ Icc a b, |B t - R t| ≤ M * d ^ γ)
    (hedge : |f a - g a| ≤ E * d ^ γ)
    (heqf : ∀ t ∈ Icc a b, f t = f a + ∫ s in a..t, (A s * f s + B s))
    (heqg : ∀ t ∈ Icc a b, g t = g a + ∫ s in a..t, (C s * g s + R s)) :
    ∀ t ∈ Icc a b,
      |f t - g t| ≤ (E + ell * (L * T + M)) * Real.exp (K*ell) * d ^ γ := by
  intro t ht
  have hmain := ctxHol_linear_pair hf hg hA hC hB hR hd hK hL hM hT
    hAb hgb hAd hBd hedge heqf heqg t ht
  have hnon : 0 ≤ L * T + M := by positivity
  have hsmall : E + (b - a) * (L * T + M) ≤ E + ell * (L * T + M) := by
    nlinarith [mul_le_mul_of_nonneg_right hlen hnon]
  have hexp : Real.exp (K * (t - a)) ≤ Real.exp (K*ell) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left (by linarith [ht.2] : t - a ≤ ell) hK])
  exact hmain.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul hsmall hexp (Real.exp_pos _).le (by positivity)) (Real.rpow_nonneg hd.le _))

/-- Graph node CTX-HOL: a continuous linear
transport field has a full two-dimensional Holder estimate when its coefficients are Holder in the transverse direction. Per-pair Gronwall is
run before taking the interior seminorm; no finite interior Holder norm is assumed.
The estimate is uniform in all side lengths at most ell and all `gamma` in `[0,1]`. -/
theorem ctxHol_linear_rectangle_holder_of_transverse_holder
    {u₀ u₁ v₀ v₁ γ K L M T B E ell : ℝ} {f A R : ℝ × ℝ → ℝ}
    (hell : 1 ≤ ell) (_hv₀ : v₀ ≤ v₁) (_huLen : u₁ - u₀ ≤ ell) (hvLen : v₁ - v₀ ≤ ell)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (hM : 0 ≤ M) (hT : 0 ≤ T) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hf : ContinuousOn f (Icc u₀ u₁ ×ˢ Icc v₀ v₁))
    (hA : ContinuousOn A (Icc u₀ u₁ ×ˢ Icc v₀ v₁))
    (hR : ContinuousOn R (Icc u₀ u₁ ×ˢ Icc v₀ v₁))
    (hAb : ∀ p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁, |A p| ≤ K)
    (hRb : ∀ p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁, |R p| ≤ B)
    (hfb : ∀ p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁, |f p| ≤ T)
    (hAlip : ∀ u ∈ Icc u₀ u₁, ∀ u' ∈ Icc u₀ u₁, ∀ v ∈ Icc v₀ v₁,
      |A (u,v) - A (u',v)| ≤ L * |u-u'| ^ γ)
    (hRlip : ∀ u ∈ Icc u₀ u₁, ∀ u' ∈ Icc u₀ u₁, ∀ v ∈ Icc v₀ v₁,
      |R (u,v) - R (u',v)| ≤ M * |u-u'| ^ γ)
    (hedge : ∀ u ∈ Icc u₀ u₁, ∀ u' ∈ Icc u₀ u₁,
      |f (u,v₀) - f (u',v₀)| ≤ E * |u-u'| ^ γ)
    (hd : ∀ p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁,
      HasDerivWithinAt (fun v => f (p.1,v)) (A p * f p + R p) (Icc v₀ v₁) p.2) :
    ZClass.holderSemi γ (Icc u₀ u₁ ×ˢ Icc v₀ v₁) f ≤
      ENNReal.ofReal ((E + ell * (L * T + M)) * Real.exp (K*ell) + (K * T + B)*ell) := by
  have hc (g : ℝ × ℝ → ℝ) (hg : ContinuousOn g (Icc u₀ u₁ ×ˢ Icc v₀ v₁))
      (u : ℝ) (hu : u ∈ Icc u₀ u₁) : ContinuousOn (fun v => g (u,v)) (Icc v₀ v₁) :=
    hg.comp (Continuous.continuousOn (by fun_prop)) (fun _ hv => ⟨hu,hv⟩)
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
    · exact ctxHol_linear_pair_length (hc f hf u hu) (hc f hf u' hu')
        (hc A hA u hu) (hc A hA u' hu') (hc R hR u hu) (hc R hR u' hu')
        (abs_pos.mpr (sub_ne_zero.mpr heq)) hK hL hM hT hE hell hvLen
        (fun t ht => hAb (u,t) ⟨hu,ht⟩) (fun t ht => hfb (u',t) ⟨hu',ht⟩)
        (fun t ht => hAlip u hu u' hu' t ht)
        (fun t ht => hRlip u hu u' hu' t ht)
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
    have hlen : |v-v'| ≤ ell := abs_le.mpr ⟨by linarith [hv.1,hv.2,hv'.1,hv'.2],
      by linarith [hv.1,hv.2,hv'.1,hv'.2]⟩
    have hm : |f (u,v) - f (u,v')| ≤ (K * T + B) * |v-v'| := by
      simpa only [Real.norm_eq_abs] using hmean
    exact hm.trans (ctxHol_lipschitz_to_holder hell hγ0 hγ1 (by positivity) hlen)

/-- Graph node CTX-HOL: the symmetric
linear rectangle Holder estimate, transported in u from the left edge, with
Holder control of coefficients in v. -/
theorem ctxHol_linear_rectangle_holder_v
    {u₀ u₁ v₀ v₁ γ K L M T B E ell : ℝ} {f A R : ℝ × ℝ → ℝ}
    (hell : 1 ≤ ell) (hu₀ : u₀ ≤ u₁) (huLen : u₁-u₀ ≤ ell) (hvLen : v₁-v₀ ≤ ell)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (hM : 0 ≤ M) (hT : 0 ≤ T) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hf : ContinuousOn f (Icc u₀ u₁ ×ˢ Icc v₀ v₁))
    (hA : ContinuousOn A (Icc u₀ u₁ ×ˢ Icc v₀ v₁))
    (hR : ContinuousOn R (Icc u₀ u₁ ×ˢ Icc v₀ v₁))
    (hAb : ∀ p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁, |A p| ≤ K)
    (hRb : ∀ p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁, |R p| ≤ B)
    (hfb : ∀ p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁, |f p| ≤ T)
    (hAlip : ∀ v ∈ Icc v₀ v₁, ∀ v' ∈ Icc v₀ v₁, ∀ u ∈ Icc u₀ u₁,
      |A (u,v)-A (u,v')| ≤ L* |v-v'| ^γ)
    (hRlip : ∀ v ∈ Icc v₀ v₁, ∀ v' ∈ Icc v₀ v₁, ∀ u ∈ Icc u₀ u₁,
      |R (u,v)-R (u,v')| ≤ M* |v-v'| ^γ)
    (hedge : ∀ v ∈ Icc v₀ v₁, ∀ v' ∈ Icc v₀ v₁,
      |f (u₀,v)-f (u₀,v')| ≤ E* |v-v'| ^γ)
    (hd : ∀ p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁,
      HasDerivWithinAt (fun u => f (u,p.2)) (A p*f p+R p) (Icc u₀ u₁) p.1) :
    holderSemi γ (Icc u₀ u₁ ×ˢ Icc v₀ v₁) f ≤
      ENNReal.ofReal ((E+ell*(L*T+M))*Real.exp (K*ell)+(K*T+B)*ell) := by
  have hc (g : ℝ × ℝ → ℝ) (hg : ContinuousOn g (Icc u₀ u₁ ×ˢ Icc v₀ v₁)) :
      ContinuousOn (fun p : ℝ × ℝ => g (p.2,p.1)) (Icc v₀ v₁ ×ˢ Icc u₀ u₁) :=
    hg.comp (Continuous.continuousOn (by fun_prop)) (fun p hp => ⟨hp.2,hp.1⟩)
  apply ctxHol_holderSemi_swap_bound (by positivity)
  exact ctxHol_linear_rectangle_holder_of_transverse_holder hell hu₀ hvLen huLen hγ0 hγ1 hK hL hM hT hB hE
    (hc f hf) (hc A hA) (hc R hR)
    (fun p hp => hAb (p.2,p.1) ⟨hp.2,hp.1⟩)
    (fun p hp => hRb (p.2,p.1) ⟨hp.2,hp.1⟩)
    (fun p hp => hfb (p.2,p.1) ⟨hp.2,hp.1⟩)
    hAlip hRlip hedge (fun p hp => hd (p.2,p.1) ⟨hp.2,hp.1⟩)

/-- Graph node CTX-HOL: arbitrary-length rectangle
transport with Lipschitz transverse coefficients, without assuming a finite interior seminorm. -/
theorem ctxHol_linear_rectangle_holder
    {u₀ u₁ v₀ v₁ γ K L M T B E ell : ℝ} {f A R : ℝ × ℝ → ℝ}
    (hell : 1 ≤ ell) (hv₀ : v₀ ≤ v₁) (huLen : u₁-u₀ ≤ ell) (hvLen : v₁-v₀ ≤ ell)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (hM : 0 ≤ M) (hT : 0 ≤ T) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hf : ContinuousOn f (Icc u₀ u₁ ×ˢ Icc v₀ v₁))
    (hA : ContinuousOn A (Icc u₀ u₁ ×ˢ Icc v₀ v₁))
    (hR : ContinuousOn R (Icc u₀ u₁ ×ˢ Icc v₀ v₁))
    (hAb : ∀ p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁, |A p| ≤ K)
    (hRb : ∀ p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁, |R p| ≤ B)
    (hfb : ∀ p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁, |f p| ≤ T)
    (hAlip : ∀ u ∈ Icc u₀ u₁, ∀ u' ∈ Icc u₀ u₁, ∀ v ∈ Icc v₀ v₁,
      |A (u,v)-A (u',v)| ≤ L*|u-u'|)
    (hRlip : ∀ u ∈ Icc u₀ u₁, ∀ u' ∈ Icc u₀ u₁, ∀ v ∈ Icc v₀ v₁,
      |R (u,v)-R (u',v)| ≤ M*|u-u'|)
    (hedge : ∀ u ∈ Icc u₀ u₁, ∀ u' ∈ Icc u₀ u₁,
      |f (u,v₀)-f (u',v₀)| ≤ E*|u-u'|^γ)
    (hd : ∀ p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁,
      HasDerivWithinAt (fun v => f (p.1,v)) (A p*f p+R p) (Icc v₀ v₁) p.2) :
    holderSemi γ (Icc u₀ u₁ ×ˢ Icc v₀ v₁) f ≤
      ENNReal.ofReal ((E+ell^2*(L*T+M))*Real.exp (K*ell)+(K*T+B)*ell) := by
  have hw {u u' : ℝ} (hu : u ∈ Icc u₀ u₁) (hu' : u' ∈ Icc u₀ u₁) : |u-u'| ≤ ell :=
    abs_le.mpr ⟨by linarith [hu.1,hu.2,hu'.1,hu'.2],by linarith [hu.1,hu.2,hu'.1,hu'.2]⟩
  have hh := ctxHol_linear_rectangle_holder_of_transverse_holder hell hv₀ huLen hvLen hγ0 hγ1
    hK (mul_nonneg hL (by linarith)) (mul_nonneg hM (by linarith)) hT hB hE
    hf hA hR hAb hRb hfb
    (fun u hu u' hu' v hv => (hAlip u hu u' hu' v hv).trans
      (ctxHol_lipschitz_to_holder hell hγ0 hγ1 hL (hw hu hu')))
    (fun u hu u' hu' v hv => (hRlip u hu u' hu' v hv).trans
      (ctxHol_lipschitz_to_holder hell hγ0 hγ1 hM (hw hu hu'))) hedge hd
  convert hh using 1; congr 1; ring

/-- Graph node CTX-HOL: arbitrary-length rectangle
transport with Lipschitz transverse coefficients, without assuming a finite interior seminorm. -/
theorem ctxHol_linear_rectangle_holder_lipschitz_v
    {u₀ u₁ v₀ v₁ γ K L M T B E ell : ℝ} {f A R : ℝ × ℝ → ℝ}
    (hell : 1 ≤ ell) (hu₀ : u₀ ≤ u₁) (huLen : u₁-u₀ ≤ ell) (hvLen : v₁-v₀ ≤ ell)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (hM : 0 ≤ M) (hT : 0 ≤ T) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hf : ContinuousOn f (Icc u₀ u₁ ×ˢ Icc v₀ v₁))
    (hA : ContinuousOn A (Icc u₀ u₁ ×ˢ Icc v₀ v₁))
    (hR : ContinuousOn R (Icc u₀ u₁ ×ˢ Icc v₀ v₁))
    (hAb : ∀ p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁, |A p| ≤ K)
    (hRb : ∀ p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁, |R p| ≤ B)
    (hfb : ∀ p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁, |f p| ≤ T)
    (hAlip : ∀ v ∈ Icc v₀ v₁, ∀ v' ∈ Icc v₀ v₁, ∀ u ∈ Icc u₀ u₁,
      |A (u,v)-A (u,v')| ≤ L*|v-v'|)
    (hRlip : ∀ v ∈ Icc v₀ v₁, ∀ v' ∈ Icc v₀ v₁, ∀ u ∈ Icc u₀ u₁,
      |R (u,v)-R (u,v')| ≤ M*|v-v'|)
    (hedge : ∀ v ∈ Icc v₀ v₁, ∀ v' ∈ Icc v₀ v₁,
      |f (u₀,v)-f (u₀,v')| ≤ E*|v-v'|^γ)
    (hd : ∀ p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁,
      HasDerivWithinAt (fun u => f (u,p.2)) (A p*f p+R p) (Icc u₀ u₁) p.1) :
    holderSemi γ (Icc u₀ u₁ ×ˢ Icc v₀ v₁) f ≤
      ENNReal.ofReal ((E+ell^2*(L*T+M))*Real.exp (K*ell)+(K*T+B)*ell) := by
  have hc (g : ℝ × ℝ → ℝ) (hg : ContinuousOn g (Icc u₀ u₁ ×ˢ Icc v₀ v₁)) :
      ContinuousOn (fun p : ℝ × ℝ => g (p.2,p.1)) (Icc v₀ v₁ ×ˢ Icc u₀ u₁) :=
    hg.comp (Continuous.continuousOn (by fun_prop)) (fun p hp => ⟨hp.2,hp.1⟩)
  apply ctxHol_holderSemi_swap_bound (by positivity)
  exact ctxHol_linear_rectangle_holder hell hu₀ hvLen huLen hγ0 hγ1 hK hL hM hT hB hE
    (hc f hf) (hc A hA) (hc R hR)
    (fun p hp => hAb (p.2,p.1) ⟨hp.2,hp.1⟩)
    (fun p hp => hRb (p.2,p.1) ⟨hp.2,hp.1⟩)
    (fun p hp => hfb (p.2,p.1) ⟨hp.2,hp.1⟩)
    hAlip hRlip hedge (fun p hp => hd (p.2,p.1) ⟨hp.2,hp.1⟩)

/-- Graph node CTX-HOL: low-order bounds on
both coordinate derivatives give all exponents in [0,1] on rectangles of side
length at most ell, with the Euclidean factor two and an explicit ell factor. -/
theorem ctxHol_pair_of_partials {u₀ u₁ v₀ v₁ γ B ell : ℝ} {f : ℝ × ℝ → ℝ}
    (hell : 1 ≤ ell) (huLen : u₁-u₀ ≤ ell) (hvLen : v₁-v₀ ≤ ell) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hB : 0 ≤ B) (hf : DifferentiableOn ℝ f (Icc u₀ u₁ ×ˢ Icc v₀ v₁))
    (hU : ∀ p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁, |partialU (Icc u₀ u₁ ×ˢ Icc v₀ v₁) f p| ≤ B)
    (hV : ∀ p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁, |partialV (Icc u₀ u₁ ×ˢ Icc v₀ v₁) f p| ≤ B) :
    ∀ p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁, ∀ q ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁,
      |f p-f q| ≤ (2*B*ell)*zDist p q^γ := by
  suffices hh : ∀ p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁, ∀ q ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁,
      |f p-f q| ≤ (B*ell+B*ell)*zDist p q^γ by simpa only [two_mul,add_mul] using hh
  apply ctxHol_two_legs (f := f) hγ0 (by positivity) (by positivity)
  · intro u hu u' hu' v hv
    have hm := (convex_Icc u₀ u₁).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun u => f (u,v)) (f' := fun u => partialU (Icc u₀ u₁ ×ˢ Icc v₀ v₁) f (u,v)) (C := B)
      (fun u hu => Calc.hasDerivWithinAt_slice_partialU hv (hf (u,v) ⟨hu,hv⟩))
      (fun u hu => by simpa only [Real.norm_eq_abs] using hU (u,v) ⟨hu,hv⟩) hu' hu
    have hw : |u-u'| ≤ ell := abs_le.mpr ⟨by linarith [hu.1,hu.2,hu'.1,hu'.2],by linarith [hu.1,hu.2,hu'.1,hu'.2]⟩
    exact (by simpa only [Real.norm_eq_abs] using hm : |f (u,v)-f (u',v)| ≤ B* |u-u'|).trans
      (ctxHol_lipschitz_to_holder hell hγ0 hγ1 hB hw)
  · intro u hu v hv v' hv'
    have hm := (convex_Icc v₀ v₁).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun v => f (u,v)) (f' := fun v => partialV (Icc u₀ u₁ ×ˢ Icc v₀ v₁) f (u,v)) (C := B)
      (fun v hv => Calc.hasDerivWithinAt_slice_partialV hu (hf (u,v) ⟨hu,hv⟩))
      (fun v hv => by simpa only [Real.norm_eq_abs] using hV (u,v) ⟨hu,hv⟩) hv' hv
    have hw : |v-v'| ≤ ell := abs_le.mpr ⟨by linarith [hv.1,hv.2,hv'.1,hv'.2],by linarith [hv.1,hv.2,hv'.1,hv'.2]⟩
    exact (by simpa only [Real.norm_eq_abs] using hm : |f (u,v)-f (u,v')| ≤ B* |v-v'|).trans
      (ctxHol_lipschitz_to_holder hell hγ0 hγ1 hB hw)

/-- Graph node CTX-HOL: radius, positive lapse,
and first radius derivatives have uniform low-order Holder bounds, independent
of top-order source sizes. -/
theorem ctxHol_low_holder_pairs {Λ r₀ k u₀ u₁ v₀ v₁ γ ell : ℝ}
    (hu : u₀ < u₁) (hv : v₀ < v₁) (hell : 1 ≤ ell) (huLen : u₁-u₀ ≤ ell) (hvLen : v₁-v₀ ≤ ell)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 2 Λ (Icc u₀ u₁ ×ˢ Icc v₀ v₁) Ω2 r φ)
    (hb : BaseBounds Λ r₀ k (Icc u₀ u₁ ×ˢ Icc v₀ v₁) Ω2 r φ) :
    let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
    ∀ p ∈ Q, ∀ q ∈ Q,
      |r p-r q| ≤ (2*k*ell)*zDist p q^γ ∧
      |Ω2 p-Ω2 q| ≤ (2*k^2*ell)*zDist p q^γ ∧
      |partialU Q r p-partialU Q r q| ≤ (2*k*ell)*zDist p q^γ ∧
      |partialV Q r p-partialV Q r q| ≤ (2*k*ell)*zDist p q^γ := by
  dsimp only
  let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
  have hk : 0 ≤ k := by have hh := hb.1; linarith
  have hlow := fun p hp => ctxHol_base_null_bounds hu hv hsol hb (p := p) hp
  have hr1 := ctxHol_pair_of_partials hell huLen hvLen hγ0 hγ1 hk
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
  have hΩ := ctxHol_pair_of_partials hell huLen hvLen hγ0 hγ1 (sq_nonneg k)
    (hsol.2.2.1.differentiableOn (by norm_num)) hΩU hΩV
  have hr2 : ContDiffOn ℝ 2 r Q := hsol.2.2.2.1.of_le (by norm_num)
  have hru := ctxHol_pair_of_partials hell huLen hvLen hγ0 hγ1 hk
    ((Calc.contDiffOn_partialU hsol.2.1 (n := 1) hr2).differentiableOn one_ne_zero)
    (fun p hp => (hlow p hp).2.2.2.2.2.1) (fun p hp => (hlow p hp).2.2.2.2.2.2.2.1)
  have hrv := ctxHol_pair_of_partials hell huLen hvLen hγ0 hγ1 hk
    ((Calc.contDiffOn_partialV hsol.2.1 (n := 1) hr2).differentiableOn one_ne_zero)
    (fun p hp => (hlow p hp).2.2.2.2.2.2.1) (fun p hp => (hlow p hp).2.2.2.2.2.2.2.2)
  intro p hp q hq
  exact ⟨hr1 p hp q hq,hΩ p hp q hq,hru p hp q hq,hrv p hp q hq⟩

/-- Graph node CTX-HOL: the level-one scalar
`u`-derivative has the full two-dimensional Holder bound. All constants precede
alpha, rectangles, solutions, and edge data; no top-order sup or interior Holder
finiteness assumption is used. The displayed affine expression is linear in `E`. -/
theorem ctxHol_scalar_first_u_holder (r₀ k : ℝ) (hr₀ : 0 < r₀) (ell : ℝ) (hell : 1 ≤ ell) :
    ∃ M D : ℝ, 0 ≤ M ∧ 0 ≤ D ∧
    ∀ Λ α u₀ u₁ v₀ v₁ : ℝ, u₀ < u₁ → v₀ < v₁ → u₁-u₀ ≤ ell → v₁-v₀ ≤ ell →
    0 ≤ α → α ≤ 1 →
    ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
    IsDoubleNullSolution 2 Λ Q Ω2 r φ → BaseBounds Λ r₀ k Q Ω2 r φ →
    ∀ E : ℝ, 0 ≤ E →
    (∀ u ∈ Icc u₀ u₁, ∀ u' ∈ Icc u₀ u₁,
      |partialU Q φ (u,v₀) - partialU Q φ (u',v₀)| ≤ E * |u-u'| ^ α) →
    ZClass.holderSemi α Q (partialU Q φ) ≤
      ENNReal.ofReal ((E + ell^2*(M * D * |k| + M * D)) * Real.exp (M*ell) + (M * |k| + M)*ell) := by
  obtain ⟨M,hM,hMb,hMl⟩ := ctxHol_scalarJet_uniform scalarFirstCoefficients
    ctxHol_scalarFirstCoefficients_smooth r₀ k hr₀
  obtain ⟨W,hW,hWb,_⟩ := ctxHol_scalarJet_uniform scalarWaveValue ctxHol_scalarWaveValue_smooth r₀ k hr₀
  let D := 1 + |k| + W
  have hD : 0 ≤ D := by positivity
  refine ⟨M,D,hM,hD,?_⟩
  intro Λ α u₀ u₁ v₀ v₁ hu hv huLen hvLen hα0 hα1 Ω2 r φ
  dsimp only
  intro hsol hb E hE hedge
  let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
  let J := fun p => firstScalarJetU Q r φ p
  let A := fun p => -(partialV Q r p / (2 * r p))
  let R := fun p => -(partialU Q r p * partialV Q φ p) / (2 * r p)
  have hk : 0 ≤ k := by have h := hb.1; linarith
  have hr : ∀ p ∈ Q, 0 < r p := fun p hp => hr₀.trans_le (hb.2.2.1 p hp)
  have hjfull := fun p hp => (ctxHol_scalarJets_mem_of_base hu hv hsol hb (p := p) hp).1
  have hj := fun p hp => ctxHol_firstScalarJetU_mem hk (hjfull p hp)
  have hcf : ∀ p, scalarFirstCoefficients (J p) = (A p,R p) := by
    intro p
    simp [J,A,R,scalarFirstCoefficients,firstScalarJetU,firstScalarMask,scalarJetU]
  have hsup : ∀ p ∈ Q, |A p| ≤ M ∧ |R p| ≤ M := by
    intro p hp
    have h := hMb _ (hj p hp)
    rw [hcf] at h
    simpa only [Real.norm_eq_abs] using norm_prod_le_iff.mp h
  have hφf : ∀ p ∈ Q, |partialU Q φ p| ≤ |k| := by
    intro p hp
    exact (ctxHol_null_first_le hsol.2.1 (hsol.2.2.2.2.1.differentiableOn (by norm_num))
      hk hb.2.2.2.1 hp).1.trans (le_abs_self k)
  have hderivBound : ∀ p ∈ Q,
      ‖![partialU Q r p,partialU Q (partialU Q r) p,partialU Q (partialV Q r) p,
        0,phiForcing Q r φ p,0,0]‖ ≤ D := by
    intro p hp
    have hrf := ctxHol_null_first_le hsol.2.1
      ((hsol.2.2.2.1.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).differentiableOn (by norm_num))
      hk hb.2.2.2.2.2.1 hp
    have hrs := ctxHol_null_second_le hsol.2.1 (ctxHol_rectangle_closure_interior hu hv)
      (hsol.2.2.2.1.of_le (by norm_num)) hk hb.2.2.2.2.2.2.1 hp
    have hF : |phiForcing Q r φ p| ≤ W := by
      have hh := hWb _ (hjfull p hp)
      change ‖phiForcing Q r φ p‖ ≤ W at hh
      simpa only [Real.norm_eq_abs] using hh
    apply (pi_norm_le_iff_of_nonneg hD).mpr
    intro i
    fin_cases i
    · change |partialU Q r p| ≤ D
      exact hrf.1.trans (by dsimp [D]; linarith [le_abs_self k])
    · change |partialU Q (partialU Q r) p| ≤ D
      exact hrs.1.trans (by dsimp [D]; linarith [le_abs_self k])
    · change |partialU Q (partialV Q r) p| ≤ D
      exact hrs.2.1.trans (by dsimp [D]; linarith [le_abs_self k])
    · change |(0:ℝ)| ≤ D
      simpa only [abs_zero] using hD
    · change |phiForcing Q r φ p| ≤ D
      exact hF.trans (by dsimp [D]; linarith [abs_nonneg k])
    · change |(0:ℝ)| ≤ D
      simpa only [abs_zero] using hD
    · change |(0:ℝ)| ≤ D
      simpa only [abs_zero] using hD
  have hJlip : ∀ u ∈ Icc u₀ u₁, ∀ u' ∈ Icc u₀ u₁, ∀ v ∈ Icc v₀ v₁,
      ‖J (u,v) - J (u',v)‖ ≤ D * |u-u'| := by
    intro u hu' u' hu'' v hv'
    have hm := (convex_Icc u₀ u₁).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun u => J (u,v))
      (f' := fun u => ![partialU Q r (u,v),partialU Q (partialU Q r) (u,v),
        partialU Q (partialV Q r) (u,v),0,phiForcing Q r φ (u,v),0,0]) (C := D)
      (fun u hu => ctxHol_firstScalarJetU_derivative hsol hr ⟨hu,hv'⟩)
      (fun u hu => hderivBound (u,v) ⟨hu,hv'⟩) hu'' hu'
    simpa only [Real.norm_eq_abs] using hm
  have hClips : ∀ u ∈ Icc u₀ u₁, ∀ u' ∈ Icc u₀ u₁, ∀ v ∈ Icc v₀ v₁,
      |A (u,v) - A (u',v)| ≤ M * D * |u-u'| ∧
        |R (u,v) - R (u',v)| ≤ M * D * |u-u'| := by
    intro u hu' u' hu'' v hv'
    have h := (hMl _ (hj (u,v) ⟨hu',hv'⟩) _ (hj (u',v) ⟨hu'',hv'⟩)).trans
      (mul_le_mul_of_nonneg_left (hJlip u hu' u' hu'' v hv') hM)
    rw [hcf,hcf] at h
    rw [← mul_assoc] at h
    simpa only [Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs] using norm_prod_le_iff.mp h
  have hreg := ctxHol_scalarCoefficients_regular hsol hr
  have hr1 : ContDiffOn ℝ 1 r Q := hsol.2.2.2.1.of_le (by norm_num)
  have hRreg : ContDiffOn ℝ 1 R Q :=
    ((Calc.contDiffOn_partialU hsol.2.1 (n := 1) (hsol.2.2.2.1.of_le (by norm_num))).mul
      (Calc.contDiffOn_partialV hsol.2.1 (n := 1) hsol.2.2.2.2.1)).neg.div
      (contDiffOn_const.mul hr1) (fun p hp => mul_ne_zero (by norm_num) (hr p hp).ne')
  apply ctxHol_linear_rectangle_holder hell hv.le huLen hvLen hα0 hα1 hM (by positivity) (by positivity)
    (abs_nonneg k) hM hE (Calc.contDiffOn_partialU hsol.2.1 (n := 1) hsol.2.2.2.2.1).continuousOn
    hreg.1.continuousOn hRreg.continuousOn (fun p hp => (hsup p hp).1)
    (fun p hp => (hsup p hp).2) hφf (fun u hu u' hu' v hv => (hClips u hu u' hu' v hv).1)
    (fun u hu u' hu' v hv => (hClips u hu u' hu' v hv).2) hedge
  intro p hp
  have hd := Calc.hasDerivWithinAt_slice_partialV hp.1
    ((Calc.contDiffOn_partialU hsol.2.1 (n := 1) hsol.2.2.2.2.1).differentiableOn one_ne_zero p hp)
  rw [Calc.partialV_partialU_comm hsol.2.1 (ctxHol_rectangle_closure_interior hu hv)
    hsol.2.2.2.2.1 hp, (ctxHol_mixed_equations hsol hr).1 hp] at hd
  have heq := ctxHol_scalar_first_affine Q r φ p
  rw [hcf] at heq
  rw [heq] at hd
  exact hd

/-- Graph node CTX-HOL: the level-one scalar
`v`-derivative has the full two-dimensional Holder bound. All constants precede
alpha, rectangles, solutions, and edge data; no top-order sup or interior Holder
finiteness assumption is used. The displayed affine expression is linear in `E`. -/
theorem ctxHol_scalar_first_v_holder (r₀ k : ℝ) (hr₀ : 0 < r₀) (ell : ℝ) (hell : 1 ≤ ell) :
    ∃ M D : ℝ, 0 ≤ M ∧ 0 ≤ D ∧
    ∀ Λ α u₀ u₁ v₀ v₁ : ℝ, u₀ < u₁ → v₀ < v₁ → u₁-u₀ ≤ ell → v₁-v₀ ≤ ell →
    0 ≤ α → α ≤ 1 →
    ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
    IsDoubleNullSolution 2 Λ Q Ω2 r φ → BaseBounds Λ r₀ k Q Ω2 r φ →
    ∀ E : ℝ, 0 ≤ E →
    (∀ v ∈ Icc v₀ v₁, ∀ v' ∈ Icc v₀ v₁,
      |partialV Q φ (u₀,v) - partialV Q φ (u₀,v')| ≤ E * |v-v'| ^ α) →
    ZClass.holderSemi α Q (partialV Q φ) ≤
      ENNReal.ofReal ((E + ell^2*(M * D * |k| + M * D)) * Real.exp (M*ell) + (M * |k| + M)*ell) := by
  obtain ⟨M,hM,hMb,hMl⟩ := ctxHol_scalarJet_uniform scalarFirstCoefficients
    ctxHol_scalarFirstCoefficients_smooth r₀ k hr₀
  obtain ⟨W,hW,hWb,_⟩ := ctxHol_scalarJet_uniform scalarWaveValue ctxHol_scalarWaveValue_smooth r₀ k hr₀
  let D := 1 + |k| + W
  have hD : 0 ≤ D := by positivity
  refine ⟨M,D,hM,hD,?_⟩
  intro Λ α u₀ u₁ v₀ v₁ hu hv huLen hvLen hα0 hα1 Ω2 r φ
  dsimp only
  intro hsol hb E hE hedge
  let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
  let J := fun p => firstScalarJetV Q r φ p
  let A := fun p => -(partialU Q r p / (2 * r p))
  let R := fun p => -(partialV Q r p * partialU Q φ p) / (2 * r p)
  have hk : 0 ≤ k := by have h := hb.1; linarith
  have hr : ∀ p ∈ Q, 0 < r p := fun p hp => hr₀.trans_le (hb.2.2.1 p hp)
  have hjfull := fun p hp => (ctxHol_scalarJets_mem_of_base hu hv hsol hb (p := p) hp).2
  have hj : ∀ p ∈ Q, J p ∈ scalarJetBox r₀ k := fun p hp => ctxHol_firstScalarMask_mem hk (hjfull p hp)
  have hcf : ∀ p, scalarFirstCoefficients (J p) = (A p,R p) := by
    intro p
    simp [J,A,R,scalarFirstCoefficients,firstScalarJetV,firstScalarMask,scalarJetV]
  have hsup : ∀ p ∈ Q, |A p| ≤ M ∧ |R p| ≤ M := by
    intro p hp
    have h := hMb _ (hj p hp)
    rw [hcf] at h
    simpa only [Real.norm_eq_abs] using norm_prod_le_iff.mp h
  have hφf : ∀ p ∈ Q, |partialV Q φ p| ≤ |k| := by
    intro p hp
    exact (ctxHol_null_first_le hsol.2.1 (hsol.2.2.2.2.1.differentiableOn (by norm_num))
      hk hb.2.2.2.1 hp).2.trans (le_abs_self k)
  have hderivBound : ∀ p ∈ Q,
      ‖![partialV Q r p,partialV Q (partialV Q r) p,partialV Q (partialU Q r) p,
        0,phiForcing Q r φ p,0,0]‖ ≤ D := by
    intro p hp
    have hrf := ctxHol_null_first_le hsol.2.1
      ((hsol.2.2.2.1.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).differentiableOn (by norm_num))
      hk hb.2.2.2.2.2.1 hp
    have hrs := ctxHol_null_second_le hsol.2.1 (ctxHol_rectangle_closure_interior hu hv)
      (hsol.2.2.2.1.of_le (by norm_num)) hk hb.2.2.2.2.2.2.1 hp
    have hF : |phiForcing Q r φ p| ≤ W := by
      have hh := hWb _ (hjfull p hp)
      have heq : scalarWaveValue (scalarJetV Q r φ p) = phiForcing Q r φ p := by
        dsimp [scalarWaveValue,scalarJetV,phiForcing]
        ring
      rw [heq] at hh
      simpa only [Real.norm_eq_abs] using hh
    apply (pi_norm_le_iff_of_nonneg hD).mpr
    intro i
    fin_cases i
    · change |partialV Q r p| ≤ D
      exact hrf.2.trans (by dsimp [D]; linarith [le_abs_self k])
    · change |partialV Q (partialV Q r) p| ≤ D
      exact hrs.2.2.2.trans (by dsimp [D]; linarith [le_abs_self k])
    · change |partialV Q (partialU Q r) p| ≤ D
      exact hrs.2.2.1.trans (by dsimp [D]; linarith [le_abs_self k])
    · change |(0:ℝ)| ≤ D
      simpa only [abs_zero] using hD
    · change |phiForcing Q r φ p| ≤ D
      exact hF.trans (by dsimp [D]; linarith [abs_nonneg k])
    · change |(0:ℝ)| ≤ D
      simpa only [abs_zero] using hD
    · change |(0:ℝ)| ≤ D
      simpa only [abs_zero] using hD
  have hJlip : ∀ v ∈ Icc v₀ v₁, ∀ v' ∈ Icc v₀ v₁, ∀ u ∈ Icc u₀ u₁,
      ‖J (u,v)-J (u,v')‖ ≤ D* |v-v'| := by
    intro v hv' v' hv'' u hu'
    have hm := (convex_Icc v₀ v₁).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun v => J (u,v))
      (f' := fun v => ![partialV Q r (u,v),partialV Q (partialV Q r) (u,v),
        partialV Q (partialU Q r) (u,v),0,phiForcing Q r φ (u,v),0,0]) (C := D)
      (fun v hvmem => ctxHol_firstScalarJetV_derivative hu hv hsol hr ⟨hu',hvmem⟩)
      (fun v hv => hderivBound (u,v) ⟨hu',hv⟩) hv'' hv'
    simpa only [Real.norm_eq_abs] using hm
  have hClips : ∀ v ∈ Icc v₀ v₁, ∀ v' ∈ Icc v₀ v₁, ∀ u ∈ Icc u₀ u₁,
      |A (u,v)-A (u,v')| ≤ M*D* |v-v'| ∧ |R (u,v)-R (u,v')| ≤ M*D* |v-v'| := by
    intro v hv' v' hv'' u hu'
    have h := (hMl _ (hj (u,v) ⟨hu',hv'⟩) _ (hj (u,v') ⟨hu',hv''⟩)).trans
      (mul_le_mul_of_nonneg_left (hJlip v hv' v' hv'' u hu') hM)
    rw [hcf,hcf] at h
    rw [← mul_assoc] at h
    simpa only [Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs] using norm_prod_le_iff.mp h
  have hreg := ctxHol_scalarCoefficients_regular hsol hr
  have hr1 : ContDiffOn ℝ 1 r Q := hsol.2.2.2.1.of_le (by norm_num)
  have hRreg : ContDiffOn ℝ 1 R Q :=
    ((Calc.contDiffOn_partialV hsol.2.1 (n := 1) (hsol.2.2.2.1.of_le (by norm_num))).mul
      (Calc.contDiffOn_partialU hsol.2.1 (n := 1) hsol.2.2.2.2.1)).neg.div
      (contDiffOn_const.mul hr1) (fun p hp => mul_ne_zero (by norm_num) (hr p hp).ne')
  apply ctxHol_linear_rectangle_holder_lipschitz_v hell hu.le huLen hvLen hα0 hα1 hM (by positivity) (by positivity)
    (abs_nonneg k) hM hE (Calc.contDiffOn_partialV hsol.2.1 (n := 1) hsol.2.2.2.2.1).continuousOn
    hreg.2.2.1.continuousOn hRreg.continuousOn (fun p hp => (hsup p hp).1)
    (fun p hp => (hsup p hp).2) hφf (fun v hv v' hv' u hu => (hClips v hv v' hv' u hu).1)
    (fun v hv v' hv' u hu => (hClips v hv v' hv' u hu).2) hedge
  intro p hp
  have hd := Calc.hasDerivWithinAt_slice_partialU hp.2
    ((Calc.contDiffOn_partialV hsol.2.1 (n := 1) hsol.2.2.2.2.1).differentiableOn one_ne_zero p hp)
  rw [(ctxHol_mixed_equations hsol hr).1 hp] at hd
  have heq := ctxHol_scalar_first_affine_v Q r φ p
  rw [hcf] at heq
  rw [heq] at hd
  exact hd

end CriticalCollapse.CtxHol.Long

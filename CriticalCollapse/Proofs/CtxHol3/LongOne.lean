module

public import CriticalCollapse.Proofs.CtxHol2.Handoff
public import CriticalCollapse.Proofs.C3Gauge.Glue

@[expose] public section

namespace CriticalCollapse.CtxHol.LongOne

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
both coordinate derivatives give all exponents in [0,1] on unit-side rectangles,
with the absolute Euclidean factor two. -/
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

/-- Graph node CTX-HOL: the
complete scalar part of the level-one source size, in (rho,t) coordinates, is
bounded linearly by the actual E_1. Constants precede the exponent, Lambda,
rectangle, solution, and edge data. Infinite edge seminorms are handled explicitly. -/
theorem ctxHol_scalar_levelOne (r₀ k : ℝ) (hr₀ : 0 < r₀) (ell : ℝ) (hell : 1 ≤ ell) :
    ∃ C : ℝ, 0 < C ∧
    ∀ Λ α u₀ u₁ v₀ v₁ : ℝ, u₀ < u₁ → v₀ < v₁ → u₁-u₀ ≤ ell → v₁-v₀ ≤ ell →
    0 ≤ α → α ≤ 1 → ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
    IsDoubleNullSolution 2 Λ Q Ω2 r φ → BaseBounds Λ r₀ k Q Ω2 r φ →
      c3xHolderDerivativeSize 1 α (rhoTDomain Q) (pullbackRhoT φ) ≤
        ENNReal.ofReal C*(1+edgeOne α u₀ u₁ v₀ v₁ Ω2 r φ) := by
  obtain ⟨Mu,Du,hMu,hDu,hU⟩ := ctxHol_scalar_first_u_holder r₀ k hr₀ ell hell
  obtain ⟨Mv,Dv,hMv,hDv,hV⟩ := ctxHol_scalar_first_v_holder r₀ k hr₀ ell hell
  let Cu := (ell+ell^2*(Mu*Du* |k|+Mu*Du))*Real.exp (Mu*ell)+(Mu* |k|+Mu)*ell+1
  let Cv := (ell+ell^2*(Mv*Dv* |k|+Mv*Dv))*Real.exp (Mv*ell)+(Mv* |k|+Mv)*ell+1
  let B := Cu+Cv
  have hCu : 0 < Cu := by dsimp [Cu]; positivity
  have hCv : 0 < Cv := by dsimp [Cv]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨4*B,by positivity,?_⟩
  intro Λ α u₀ u₁ v₀ v₁ hu hv huLen hvLen hα0 hα1 Ω2 r φ
  dsimp only
  intro hsol hb
  let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
  let E := edgeOne α u₀ u₁ v₀ v₁ Ω2 r φ
  by_cases hfin : E = ⊤
  · change _ ≤ ENNReal.ofReal (4*B)*(1+E)
    have hc : ENNReal.ofReal (4*B) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity : 0 < 4*B)).ne'
    simp only [hfin,add_top,ENNReal.mul_top hc,le_top]
  · have hE0 : 0 ≤ E.toReal := ENNReal.toReal_nonneg
    have heU : holderSemi1 α (Icc u₀ u₁) (iteratedDerivWithin 1 (fun u => φ (u,v₀)) (Icc u₀ u₁)) ≤ E :=
      le_self_add.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add)))
    have heV : holderSemi1 α (Icc v₀ v₁) (iteratedDerivWithin 1 (fun v => φ (u₀,v)) (Icc v₀ v₁)) ≤ E :=
      le_add_self.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add)))
    have hedge := ctxHol_edge_holder_pairs hu hv 1 (hsol.2.2.2.2.1.of_le (by norm_num)) hfin heU heV
    simp only [Function.iterate_succ_apply,Function.iterate_zero_apply] at hedge
    have hu0 := hU Λ α u₀ u₁ v₀ v₁ hu hv huLen hvLen hα0 hα1 Ω2 r φ hsol hb
      E.toReal hE0 hedge.1
    have hv0 := hV Λ α u₀ u₁ v₀ v₁ hu hv huLen hvLen hα0 hα1 Ω2 r φ hsol hb
      E.toReal hE0 hedge.2
    have hcu : (E.toReal+ell^2*(Mu*Du* |k|+Mu*Du))*Real.exp (Mu*ell)+(Mu* |k|+Mu)*ell ≤ Cu*(1+E.toReal) := by
      have hh : 0 ≤ E.toReal*((ell^2*(Mu*Du* |k|+Mu*Du))*Real.exp (Mu*ell)+(Mu* |k|+Mu)*ell+1) := by positivity
      dsimp [Cu]
      have he : E.toReal * Real.exp (Mu*ell) ≤ ell*E.toReal * Real.exp (Mu*ell) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le
      have hc : 0 ≤ ell*Real.exp (Mu*ell) := by positivity
      nlinarith only [hh,he,hc]
    have hcv : (E.toReal+ell^2*(Mv*Dv* |k|+Mv*Dv))*Real.exp (Mv*ell)+(Mv* |k|+Mv)*ell ≤ Cv*(1+E.toReal) := by
      have hh : 0 ≤ E.toReal*((ell^2*(Mv*Dv* |k|+Mv*Dv))*Real.exp (Mv*ell)+(Mv* |k|+Mv)*ell+1) := by positivity
      dsimp [Cv]
      have he : E.toReal * Real.exp (Mv*ell) ≤ ell*E.toReal * Real.exp (Mv*ell) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le
      have hc : 0 ≤ ell*Real.exp (Mv*ell) := by positivity
      nlinarith only [hh,he,hc]
    have hcuB : Cu*(1+E.toReal) ≤ B*(1+E.toReal) :=
      mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (by positivity)
    have hcvB : Cv*(1+E.toReal) ≤ B*(1+E.toReal) :=
      mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (by positivity)
    have hup := ctxHol_pair_of_holder_bound (by positivity : 0 ≤ B*(1+E.toReal))
      (hu0.trans (ENNReal.ofReal_le_ofReal (hcu.trans hcuB)))
    have hvp := ctxHol_pair_of_holder_bound (by positivity : 0 ≤ B*(1+E.toReal))
      (hv0.trans (ENNReal.ofReal_le_ofReal (hcv.trans hcvB)))
    have hwords : ∀ d : Fin 1 → Bool, ∀ p ∈ Q, ∀ q ∈ Q,
        |((List.ofFn d).foldr (fun b g => pd Q b g) φ) p-
          ((List.ofFn d).foldr (fun b g => pd Q b g) φ) q| ≤ B*(1+E.toReal)*zDist p q^α := by
      intro d p hp q hq
      cases hd : d 0
      · simpa [Q,List.ofFn_succ,pd,hd] using hvp p hp q hq
      · simpa [Q,List.ofFn_succ,pd,hd] using hup p hp q hq
    have hpairs := ctxHol_pullback_word_pair_bound hsol.2.1 1
      (hsol.2.2.2.2.1.of_le (by norm_num)) (by positivity : 0 ≤ B*(1+E.toReal)) hα0 hα1 hwords
    have hsource : c3xHolderDerivativeSize 1 α (rhoTDomain Q) (pullbackRhoT φ) ≤
        ENNReal.ofReal (4*B*(1+E.toReal)) := by
      apply iSup_le
      intro d
      apply holderSemi_le_ofReal
      intro p hp q hq _
      simpa only [show (2:ℝ)^(1+1)=4 by norm_num,mul_assoc] using hpairs d p hp q hq
    have he : ENNReal.ofReal (4*B*(1+E.toReal)) = ENNReal.ofReal (4*B)*(1+E) := by
      rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_add (by norm_num) hE0,
        ENNReal.ofReal_one,ENNReal.ofReal_toReal hfin]
    rwa [he] at hsource

/-- Graph node CTX-HOL: the two null
first scalar derivatives have uniform bounds at every exponent below the edge
exponent, using exactly the actual E_1. This supplies beta=alpha-1/2 to the
geometric forcing estimates with no alpha-dependent constant. -/
theorem ctxHol_scalar_first_lower_exponent (r₀ k : ℝ) (hr₀ : 0 < r₀) (ell : ℝ) (hell : 1 ≤ ell) :
    ∃ C : ℝ, 0 < C ∧
    ∀ Λ α γ u₀ u₁ v₀ v₁ : ℝ, u₀ < u₁ → v₀ < v₁ → u₁-u₀ ≤ ell → v₁-v₀ ≤ ell →
    0 ≤ γ → γ ≤ α → α ≤ 1 → ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
    IsDoubleNullSolution 2 Λ Q Ω2 r φ → BaseBounds Λ r₀ k Q Ω2 r φ →
      holderSemi γ Q (partialU Q φ) ≤ ENNReal.ofReal C*(1+edgeOne α u₀ u₁ v₀ v₁ Ω2 r φ) ∧
      holderSemi γ Q (partialV Q φ) ≤ ENNReal.ofReal C*(1+edgeOne α u₀ u₁ v₀ v₁ Ω2 r φ) := by
  obtain ⟨Mu,Du,hMu,hDu,hU⟩ := ctxHol_scalar_first_u_holder r₀ k hr₀ ell hell
  obtain ⟨Mv,Dv,hMv,hDv,hV⟩ := ctxHol_scalar_first_v_holder r₀ k hr₀ ell hell
  let Cu := (ell+ell^2*(Mu*Du* |k|+Mu*Du))*Real.exp (Mu*ell)+(Mu* |k|+Mu)*ell+1
  let Cv := (ell+ell^2*(Mv*Dv* |k|+Mv*Dv))*Real.exp (Mv*ell)+(Mv* |k|+Mv)*ell+1
  let B := Cu+Cv
  have hCu : 0 < Cu := by dsimp [Cu]; positivity
  have hCv : 0 < Cv := by dsimp [Cv]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B,hB,?_⟩
  intro Λ α γ u₀ u₁ v₀ v₁ hu hv huLen hvLen hγ0 hγα hα1 Ω2 r φ
  dsimp only
  intro hsol hb
  let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
  let E := edgeOne α u₀ u₁ v₀ v₁ Ω2 r φ
  by_cases hfin : E = ⊤
  · have hc : ENNReal.ofReal B ≠ 0 := (ENNReal.ofReal_pos.mpr hB).ne'
    constructor <;> change _ ≤ ENNReal.ofReal B*(1+E)
    all_goals simp only [hfin,add_top,ENNReal.mul_top hc,le_top]
  · have hE0 : 0 ≤ E.toReal := ENNReal.toReal_nonneg
    have heU : holderSemi1 α (Icc u₀ u₁) (iteratedDerivWithin 1 (fun u => φ (u,v₀)) (Icc u₀ u₁)) ≤ E :=
      le_self_add.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add)))
    have heV : holderSemi1 α (Icc v₀ v₁) (iteratedDerivWithin 1 (fun v => φ (u₀,v)) (Icc v₀ v₁)) ≤ E :=
      le_add_self.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add)))
    have hedge := ctxHol_edge_holder_pairs hu hv 1 (hsol.2.2.2.2.1.of_le (by norm_num)) hfin heU heV
    simp only [Function.iterate_succ_apply,Function.iterate_zero_apply] at hedge
    have hγ1 : γ ≤ 1 := hγα.trans hα1
    have heUlower : ∀ u ∈ Icc u₀ u₁, ∀ u' ∈ Icc u₀ u₁,
        |partialU Q φ (u,v₀)-partialU Q φ (u',v₀)| ≤ (ell*E.toReal)*|u-u'|^γ := by
      intro u hu u' hu'
      by_cases heq : u=u'
      · subst u'; simp only [sub_self,abs_zero]; positivity
      · have hw : |u-u'| ≤ ell := abs_le.mpr ⟨by linarith [hu.1,hu.2,hu'.1,hu'.2],by linarith [hu.1,hu.2,hu'.1,hu'.2]⟩
        exact (hedge.1 u hu u' hu').trans (mul_le_mul_of_nonneg_left
          (ctxHol_rpow_lower (abs_nonneg _) hell hw hγ0 hγα hα1) hE0) |>.trans_eq (by ring)
    have heVlower : ∀ v ∈ Icc v₀ v₁, ∀ v' ∈ Icc v₀ v₁,
        |partialV Q φ (u₀,v)-partialV Q φ (u₀,v')| ≤ (ell*E.toReal)*|v-v'|^γ := by
      intro v hv v' hv'
      by_cases heq : v=v'
      · subst v'; simp only [sub_self,abs_zero]; positivity
      · have hw : |v-v'| ≤ ell := abs_le.mpr ⟨by linarith [hv.1,hv.2,hv'.1,hv'.2],by linarith [hv.1,hv.2,hv'.1,hv'.2]⟩
        exact (hedge.2 v hv v' hv').trans (mul_le_mul_of_nonneg_left
          (ctxHol_rpow_lower (abs_nonneg _) hell hw hγ0 hγα hα1) hE0) |>.trans_eq (by ring)
    have hu0 := hU Λ γ u₀ u₁ v₀ v₁ hu hv huLen hvLen hγ0 hγ1 Ω2 r φ hsol hb
      (ell*E.toReal) (by positivity) heUlower
    have hv0 := hV Λ γ u₀ u₁ v₀ v₁ hu hv huLen hvLen hγ0 hγ1 Ω2 r φ hsol hb
      (ell*E.toReal) (by positivity) heVlower
    have hcu : (ell*E.toReal+ell^2*(Mu*Du* |k|+Mu*Du))*Real.exp (Mu*ell)+(Mu* |k|+Mu)*ell ≤ Cu*(1+E.toReal) := by
      have hh : 0 ≤ E.toReal*((ell^2*(Mu*Du* |k|+Mu*Du))*Real.exp (Mu*ell)+(Mu* |k|+Mu)*ell+1) := by positivity
      dsimp [Cu]
      have hc : 0 ≤ ell*Real.exp (Mu*ell) := by positivity
      nlinarith only [hh,hc]
    have hcv : (ell*E.toReal+ell^2*(Mv*Dv* |k|+Mv*Dv))*Real.exp (Mv*ell)+(Mv* |k|+Mv)*ell ≤ Cv*(1+E.toReal) := by
      have hh : 0 ≤ E.toReal*((ell^2*(Mv*Dv* |k|+Mv*Dv))*Real.exp (Mv*ell)+(Mv* |k|+Mv)*ell+1) := by positivity
      dsimp [Cv]
      have hc : 0 ≤ ell*Real.exp (Mv*ell) := by positivity
      nlinarith only [hh,hc]
    have hcuB : Cu*(1+E.toReal) ≤ B*(1+E.toReal) :=
      mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (by positivity)
    have hcvB : Cv*(1+E.toReal) ≤ B*(1+E.toReal) :=
      mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (by positivity)
    have he : ENNReal.ofReal (B*(1+E.toReal)) = ENNReal.ofReal B*(1+E) := by
      rw [ENNReal.ofReal_mul hB.le,ENNReal.ofReal_add (by norm_num) hE0,
        ENNReal.ofReal_one,ENNReal.ofReal_toReal hfin]
    rw [← he]
    exact ⟨hu0.trans (ENNReal.ofReal_le_ofReal (hcu.trans hcuB)),
      hv0.trans (ENNReal.ofReal_le_ofReal (hcv.trans hcvB))⟩

/-- Graph node CTX-HOL: the log lapse forcing
has a bounded sup and a Holder bound linear in the first scalar Holder bound.
Its uniform constant is fixed before all fields and exponents. -/
theorem ctxHol_omegaForcing_holder (r₀ k : ℝ) (hr₀ : 0 < r₀) (ell : ℝ) (hell : 1 ≤ ell) :
    ∃ M : ℝ, 0 < M ∧
    ∀ Λ γ u₀ u₁ v₀ v₁ : ℝ, u₀ < u₁ → v₀ < v₁ → u₁-u₀ ≤ ell → v₁-v₀ ≤ ell →
    0 ≤ γ → γ ≤ 1 → ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
    IsDoubleNullSolution 2 Λ Q Ω2 r φ → BaseBounds Λ r₀ k Q Ω2 r φ →
    ∀ H : ℝ, 0 ≤ H →
    (∀ p ∈ Q, ∀ q ∈ Q,
      |partialU Q φ p-partialU Q φ q| ≤ H*zDist p q^γ ∧
      |partialV Q φ p-partialV Q φ q| ≤ H*zDist p q^γ) →
      (∀ p ∈ Q, |omegaForcing Λ Q Ω2 φ p| ≤ M) ∧
      (∀ p ∈ Q, ∀ q ∈ Q, |omegaForcing Λ Q Ω2 φ p-omegaForcing Λ Q Ω2 φ q| ≤
        M*(1+2*|k| *ell+2*k^2*ell+H)*zDist p q^γ) := by
  obtain ⟨A,hA,hAb,hAl⟩ := ctxHol_scalarJet_uniform geometryOmegaValue ctxHol_geometryValues_smooth.1 r₀ k hr₀
  refine ⟨1+A,by positivity,?_⟩
  intro Λ γ u₀ u₁ v₀ v₁ hu hv huLen hvLen hγ0 hγ1 Ω2 r φ
  dsimp only
  intro hsol hb H hH hφ
  let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
  let J := fun p => (![r p,Ω2 p,partialU Q φ p,partialV Q φ p,0,0,Λ] : ScalarJet)
  let D := 1+2*|k| *ell+2*k^2*ell+H
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hk : 0 ≤ k := by have hh := hb.1; linarith
  have hK : |k|=k := abs_of_nonneg hk
  have hJ : ∀ p ∈ Q, J p ∈ scalarJetBox r₀ k := by
    intro p hp
    obtain ⟨hΩ,hr,hφ,_,_,_⟩ := ctxHol_base_null_bounds hu hv hsol hb hp
    exact ctxHol_jet7_mem hk (hb.2.2.1 p hp) hr hΩ hφ.1 hφ.2
      (by simpa only [abs_zero] using hk) (by simpa only [abs_zero] using hk) hb.2.1
  have hvalue (p : ℝ × ℝ) : geometryOmegaValue (J p)=omegaForcing Λ Q Ω2 φ p := rfl
  constructor
  · intro p hp
    have hh := hAb _ (hJ p hp)
    rw [hvalue,Real.norm_eq_abs] at hh
    linarith
  · intro p hp q hq
    have hd : 0 ≤ zDist p q^γ := Real.rpow_nonneg (zDist_nonneg _ _) _
    have hc1 : 2*k*ell ≤ D := by dsimp [D]; rw [hK]; nlinarith [mul_nonneg (sq_nonneg k) (show 0 ≤ ell by linarith)]
    have hc2 : 2*k^2*ell ≤ D := by
      dsimp [D]
      have hh : 0 ≤ |k| * ell := by positivity
      linarith
    have hcH : H ≤ D := by dsimp [D]; nlinarith [abs_nonneg k,sq_nonneg k]
    have hlo := ctxHol_low_holder_pairs hu hv hell huLen hvLen hγ0 hγ1 hsol hb p hp q hq
    have hzero : |(0:ℝ)-0| ≤ D*zDist p q^γ := by simp only [sub_self,abs_zero]; positivity
    have hjpair : ‖J p-J q‖ ≤ D*zDist p q^γ := by
      apply ctxHol_jet7_pair (mul_nonneg hD hd)
      · exact hlo.1.trans (mul_le_mul_of_nonneg_right hc1 hd)
      · exact hlo.2.1.trans (mul_le_mul_of_nonneg_right hc2 hd)
      · exact (hφ p hp q hq).1.trans (mul_le_mul_of_nonneg_right hcH hd)
      · exact (hφ p hp q hq).2.trans (mul_le_mul_of_nonneg_right hcH hd)
      · exact hzero
      · exact hzero
      · simpa only [sub_self,abs_zero] using (mul_nonneg hD hd)
    have hh := (hAl _ (hJ p hp) _ (hJ q hq)).trans (mul_le_mul_of_nonneg_left hjpair hA)
    rw [hvalue,hvalue,Real.norm_eq_abs] at hh
    calc _ ≤ A*(D*zDist p q^γ) := hh
         _ ≤ (1+A)*D*zDist p q^γ := by nlinarith [mul_nonneg hD hd]

/-- Graph node CTX-HOL: the first
radius forcing polynomial is bounded and Holder with a constant linear in the
log lapse derivative Holder bound. The parameters w,z represent either direction;
all their inputs are discharged by source low-order bounds in the node assembly. -/
theorem ctxHol_radiusFirst_holder_parameters (r₀ k : ℝ) (hr₀ : 0 < r₀) (ell : ℝ) (hell : 1 ≤ ell) :
    ∃ M : ℝ, 0 < M ∧
    ∀ Λ γ u₀ u₁ v₀ v₁ : ℝ, u₀ < u₁ → v₀ < v₁ → u₁-u₀ ≤ ell → v₁-v₀ ≤ ell →
    0 ≤ γ → γ ≤ 1 → ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
    IsDoubleNullSolution 2 Λ Q Ω2 r φ → BaseBounds Λ r₀ k Q Ω2 r φ →
    ∀ w z : ℝ × ℝ → ℝ, ∀ H : ℝ, 0 ≤ H →
    (∀ p ∈ Q, |w p| ≤ k ∧ |z p| ≤ k) →
    (∀ p ∈ Q, ∀ q ∈ Q, |w p-w q| ≤ H*zDist p q^γ ∧ |z p-z q| ≤ (2*k*ell)*zDist p q^γ) →
    let F := fun p => Λ/2*Ω2 p*(w p*r p+z p);
      (∀ p ∈ Q, |F p| ≤ M) ∧
      (∀ p ∈ Q, ∀ q ∈ Q, |F p-F q| ≤ M*(1+2*|k| *ell+2*k^2*ell+H)*zDist p q^γ) := by
  obtain ⟨A,hA,hAb,hAl⟩ := ctxHol_scalarJet_uniform geometryRadiusFirstValue ctxHol_geometryValues_smooth.2.1 r₀ k hr₀
  refine ⟨1+A,by positivity,?_⟩
  intro Λ γ u₀ u₁ v₀ v₁ hu hv huLen hvLen hγ0 hγ1 Ω2 r φ
  dsimp only
  intro hsol hb w z H hH hwz hwzl
  let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
  let J := fun p => (![r p,Ω2 p,0,0,w p,z p,Λ] : ScalarJet)
  let D := 1+2*|k| *ell+2*k^2*ell+H
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hk : 0 ≤ k := by have hh := hb.1; linarith
  have hK : |k|=k := abs_of_nonneg hk
  have hJ : ∀ p ∈ Q, J p ∈ scalarJetBox r₀ k := by
    intro p hp
    obtain ⟨hΩ,hr,_,_,_,_⟩ := ctxHol_base_null_bounds hu hv hsol hb hp
    exact ctxHol_jet7_mem hk (hb.2.2.1 p hp) hr hΩ
      (by simpa only [abs_zero] using hk) (by simpa only [abs_zero] using hk)
      (hwz p hp).1 (hwz p hp).2 hb.2.1
  have hvalue (p : ℝ × ℝ) : geometryRadiusFirstValue (J p)=Λ/2*Ω2 p*(w p*r p+z p) := rfl
  constructor
  · intro p hp
    have hh := hAb _ (hJ p hp)
    rw [hvalue,Real.norm_eq_abs] at hh
    linarith
  · intro p hp q hq
    have hd : 0 ≤ zDist p q^γ := Real.rpow_nonneg (zDist_nonneg _ _) _
    have hc1 : 2*k*ell ≤ D := by dsimp [D]; rw [hK]; nlinarith [mul_nonneg (sq_nonneg k) (show 0 ≤ ell by linarith)]
    have hc2 : 2*k^2*ell ≤ D := by
      dsimp [D]
      have hh : 0 ≤ |k| * ell := by positivity
      linarith
    have hcH : H ≤ D := by dsimp [D]; nlinarith [abs_nonneg k,sq_nonneg k]
    have hlo := ctxHol_low_holder_pairs hu hv hell huLen hvLen hγ0 hγ1 hsol hb p hp q hq
    have hzero : |(0:ℝ)-0| ≤ D*zDist p q^γ := by simp only [sub_self,abs_zero]; positivity
    have hjpair : ‖J p-J q‖ ≤ D*zDist p q^γ := by
      apply ctxHol_jet7_pair (mul_nonneg hD hd)
      · exact hlo.1.trans (mul_le_mul_of_nonneg_right hc1 hd)
      · exact hlo.2.1.trans (mul_le_mul_of_nonneg_right hc2 hd)
      · exact hzero
      · exact hzero
      · exact (hwzl p hp q hq).1.trans (mul_le_mul_of_nonneg_right hcH hd)
      · exact (hwzl p hp q hq).2.trans (mul_le_mul_of_nonneg_right hc1 hd)
      · simpa only [sub_self,abs_zero] using (mul_nonneg hD hd)
    have hh := (hAl _ (hJ p hp) _ (hJ q hq)).trans (mul_le_mul_of_nonneg_left hjpair hA)
    rw [hvalue,hvalue,Real.norm_eq_abs] at hh
    calc _ ≤ A*(D*zDist p q^γ) := hh
         _ ≤ (1+A)*D*zDist p q^γ := by nlinarith [mul_nonneg hD hd]

/-- Graph node CTX-HOL: a bounded wave
forcing with a full Holder pair bound propagates the first u-derivative from
its bottom-edge Holder data. No top-order sup is used. -/
theorem ctxHol_wave_u_holder_of_forcing {u₀ u₁ v₀ v₁ γ B L T E ell : ℝ}
    (hell : 1 ≤ ell) (hu : u₀ < u₁) (hv : v₀ < v₁) (huLen : u₁-u₀ ≤ ell) (hvLen : v₁-v₀ ≤ ell)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hB : 0 ≤ B) (hL : 0 ≤ L) (hT : 0 ≤ T) (hE : 0 ≤ E)
    {f H : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Icc u₀ u₁ ×ˢ Icc v₀ v₁))
    (hH : ContinuousOn H (Icc u₀ u₁ ×ˢ Icc v₀ v₁))
    (heq : EqOn (partialU (Icc u₀ u₁ ×ˢ Icc v₀ v₁) (partialV (Icc u₀ u₁ ×ˢ Icc v₀ v₁) f)) H (Icc u₀ u₁ ×ˢ Icc v₀ v₁))
    (hHb : ∀ p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁, |H p| ≤ B)
    (hHl : ∀ p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁, ∀ q ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁,
      |H p-H q| ≤ L*zDist p q^γ)
    (hfb : ∀ p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁, |partialU (Icc u₀ u₁ ×ˢ Icc v₀ v₁) f p| ≤ T)
    (hedge : ∀ u ∈ Icc u₀ u₁, ∀ u' ∈ Icc u₀ u₁,
      |partialU (Icc u₀ u₁ ×ˢ Icc v₀ v₁) f (u,v₀)-partialU (Icc u₀ u₁ ×ˢ Icc v₀ v₁) f (u',v₀)| ≤ E* |u-u'| ^γ) :
    holderSemi γ (Icc u₀ u₁ ×ˢ Icc v₀ v₁) (partialU (Icc u₀ u₁ ×ˢ Icc v₀ v₁) f) ≤
      ENNReal.ofReal (E+ell*L+B*ell) := by
  let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
  have hQ : UniqueDiffOn ℝ Q := uniqueDiffOn_convex ((convex_Icc _ _).prod (convex_Icc _ _)) (by
    rw [interior_prod_eq,interior_Icc,interior_Icc]
    exact (nonempty_Ioo.mpr hu).prod (nonempty_Ioo.mpr hv))
  have hfU := Calc.contDiffOn_partialU hQ (n := 1) hf
  have hd : ∀ p ∈ Q, HasDerivWithinAt (fun v => partialU Q f (p.1,v)) (0*partialU Q f p+H p) (Icc v₀ v₁) p.2 := by
    intro p hp
    have hh := Calc.hasDerivWithinAt_slice_partialV hp.1 (hfU.differentiableOn one_ne_zero p hp)
    rw [Calc.partialV_partialU_comm hQ (ctxHol_rectangle_closure_interior hu hv) hf hp,heq hp] at hh
    simpa only [zero_mul,zero_add] using hh
  have hl : ∀ u ∈ Icc u₀ u₁, ∀ u' ∈ Icc u₀ u₁, ∀ v ∈ Icc v₀ v₁,
      |H (u,v)-H (u',v)| ≤ L* |u-u'| ^γ := by
    intro u hu u' hu' v hv
    have hh := hHl (u,v) ⟨hu,hv⟩ (u',v) ⟨hu',hv⟩
    simpa [zDist,Real.sqrt_sq_eq_abs] using hh
  have hh := ctxHol_linear_rectangle_holder_of_transverse_holder hell hv.le huLen hvLen hγ0 hγ1
    (K := 0) (L := 0) (M := L) (T := T) (B := B) (E := E)
    le_rfl le_rfl hL hT hB hE hfU.continuousOn continuousOn_const hH
    (by intro p hp; simp) hHb hfb (by intros; simp) hl hedge hd
  simpa only [Q,zero_mul,zero_add,add_zero,Real.exp_zero,mul_one,zero_mul] using hh

/-- Graph node CTX-HOL: symmetric first
v-derivative Holder propagation from the left edge for a bounded Holder forcing. -/
theorem ctxHol_wave_v_holder_of_forcing {u₀ u₁ v₀ v₁ γ B L T E ell : ℝ}
    (hell : 1 ≤ ell) (hu : u₀ < u₁) (hv : v₀ < v₁) (huLen : u₁-u₀ ≤ ell) (hvLen : v₁-v₀ ≤ ell)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hB : 0 ≤ B) (hL : 0 ≤ L) (hT : 0 ≤ T) (hE : 0 ≤ E)
    {f H : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Icc u₀ u₁ ×ˢ Icc v₀ v₁))
    (hH : ContinuousOn H (Icc u₀ u₁ ×ˢ Icc v₀ v₁))
    (heq : EqOn (partialU (Icc u₀ u₁ ×ˢ Icc v₀ v₁) (partialV (Icc u₀ u₁ ×ˢ Icc v₀ v₁) f)) H (Icc u₀ u₁ ×ˢ Icc v₀ v₁))
    (hHb : ∀ p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁, |H p| ≤ B)
    (hHl : ∀ p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁, ∀ q ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁,
      |H p-H q| ≤ L*zDist p q^γ)
    (hfb : ∀ p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁, |partialV (Icc u₀ u₁ ×ˢ Icc v₀ v₁) f p| ≤ T)
    (hedge : ∀ v ∈ Icc v₀ v₁, ∀ v' ∈ Icc v₀ v₁,
      |partialV (Icc u₀ u₁ ×ˢ Icc v₀ v₁) f (u₀,v)-partialV (Icc u₀ u₁ ×ˢ Icc v₀ v₁) f (u₀,v')| ≤ E* |v-v'| ^γ) :
    holderSemi γ (Icc u₀ u₁ ×ˢ Icc v₀ v₁) (partialV (Icc u₀ u₁ ×ˢ Icc v₀ v₁) f) ≤
      ENNReal.ofReal (E+ell*L+B*ell) := by
  let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
  have hQ : UniqueDiffOn ℝ Q := uniqueDiffOn_convex ((convex_Icc _ _).prod (convex_Icc _ _)) (by
    rw [interior_prod_eq,interior_Icc,interior_Icc]
    exact (nonempty_Ioo.mpr hu).prod (nonempty_Ioo.mpr hv))
  have hfV := Calc.contDiffOn_partialV hQ (n := 1) hf
  have hd : ∀ p ∈ Q, HasDerivWithinAt (fun u => partialV Q f (u,p.2)) (0*partialV Q f p+H p) (Icc u₀ u₁) p.1 := by
    intro p hp
    have hh := Calc.hasDerivWithinAt_slice_partialU hp.2 (hfV.differentiableOn one_ne_zero p hp)
    rw [heq hp] at hh
    simpa only [zero_mul,zero_add] using hh
  have hl : ∀ v ∈ Icc v₀ v₁, ∀ v' ∈ Icc v₀ v₁, ∀ u ∈ Icc u₀ u₁,
      |H (u,v)-H (u,v')| ≤ L* |v-v'| ^γ := by
    intro v hv v' hv' u hu
    have hh := hHl (u,v) ⟨hu,hv⟩ (u,v') ⟨hu,hv'⟩
    simpa [zDist,Real.sqrt_sq_eq_abs] using hh
  have hh := ctxHol_linear_rectangle_holder_v hell hu.le huLen hvLen hγ0 hγ1
    (K := 0) (L := 0) (M := L) (T := T) (B := B) (E := E)
    le_rfl le_rfl hL hT hB hE hfV.continuousOn continuousOn_const hH
    (by intro p hp; simp) hHb hfb (by intros; simp) hl hedge hd
  simpa only [Q,zero_mul,zero_add,add_zero,Real.exp_zero,mul_one,zero_mul] using hh

/-- Graph node CTX-HOL: given the already
propagated first scalar pair bounds and the actual tangential geometric edge
pair bounds, geometric level-one propagation is uniform and linear. These
analytic inputs are discharged from the node data in the source-size assembly. -/
theorem ctxHol_geometry_levelOne_of_pairs (r₀ k Cφ : ℝ) (hr₀ : 0 < r₀) (hCφ : 0 ≤ Cφ) (ell : ℝ) (hell : 1 ≤ ell) :
    ∃ C : ℝ, 0 < C ∧
    ∀ Λ γ u₀ u₁ v₀ v₁ : ℝ, u₀ < u₁ → v₀ < v₁ → u₁-u₀ ≤ ell → v₁-v₀ ≤ ell →
    0 ≤ γ → γ ≤ 1 → ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
    let ω := fun p => Real.log (Ω2 p)
    IsDoubleNullSolution 2 Λ Q Ω2 r φ → BaseBounds Λ r₀ k Q Ω2 r φ →
    ∀ E : ℝ, 0 ≤ E →
    (∀ p ∈ Q, ∀ q ∈ Q, |partialU Q φ p-partialU Q φ q| ≤ Cφ*(1+E)*zDist p q^γ ∧
      |partialV Q φ p-partialV Q φ q| ≤ Cφ*(1+E)*zDist p q^γ) →
    (∀ u ∈ Icc u₀ u₁, ∀ u' ∈ Icc u₀ u₁, |partialU Q ω (u,v₀)-partialU Q ω (u',v₀)| ≤ E* |u-u'| ^γ) →
    (∀ v ∈ Icc v₀ v₁, ∀ v' ∈ Icc v₀ v₁, |partialV Q ω (u₀,v)-partialV Q ω (u₀,v')| ≤ E* |v-v'| ^γ) →
    (∀ u ∈ Icc u₀ u₁, ∀ u' ∈ Icc u₀ u₁, |partialU Q (partialU Q r) (u,v₀)-partialU Q (partialU Q r) (u',v₀)| ≤ E* |u-u'| ^γ) →
    (∀ v ∈ Icc v₀ v₁, ∀ v' ∈ Icc v₀ v₁, |partialV Q (partialV Q r) (u₀,v)-partialV Q (partialV Q r) (u₀,v')| ≤ E* |v-v'| ^γ) →
      holderSemi γ Q (partialU Q ω) ≤ ENNReal.ofReal (C*(1+E)) ∧
      holderSemi γ Q (partialV Q ω) ≤ ENNReal.ofReal (C*(1+E)) ∧
      (∀ d : Fin 2 → Bool, ∀ p ∈ Q, ∀ q ∈ Q,
        |((List.ofFn d).foldr (fun b g => pd Q b g) r) p-
          ((List.ofFn d).foldr (fun b g => pd Q b g) r) q| ≤ C*(1+E)*zDist p q^γ) := by
  obtain ⟨Mo,hMo,hO⟩ := ctxHol_omegaForcing_holder r₀ k hr₀ ell hell
  obtain ⟨Mr,hMr,hR⟩ := ctxHol_radiusFirst_holder_parameters r₀ k hr₀ ell hell
  let D := 1+2* |k| *ell+2*k^2*ell
  have hD : 0 < D := by dsimp [D]; positivity
  let Co := 1+ell*Mo*(D+Cφ)+Mo*ell
  have hCo : 0 < Co := by dsimp [Co]; positivity
  let Cr := 1+ell*Mr*(D+Co)+Mr*ell
  have hCr : 0 < Cr := by dsimp [Cr]; positivity
  let Cm := Mr*D
  have hCm : 0 < Cm := by dsimp [Cm]; positivity
  let C := 1+Co+Cr+Cm
  have hC : 0 < C := by dsimp [C]; positivity
  have hCoC : Co ≤ C := by dsimp [C]; linarith
  have hCrC : Cr ≤ C := by dsimp [C]; linarith
  have hCmC : Cm ≤ C := by dsimp [C]; linarith
  refine ⟨C,hC,?_⟩
  intro Λ γ u₀ u₁ v₀ v₁ hu hv huLen hvLen hγ0 hγ1 Ω2 r φ
  dsimp only
  intro hsol hb E hE hφ heOU heOV heRU heRV
  let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
  let ω := fun p => Real.log (Ω2 p)
  have hk : 0 ≤ k := by have hh := hb.1; linarith
  have hrpos : ∀ p ∈ Q, 0 < r p := fun p hp => hr₀.trans_le (hb.2.2.1 p hp)
  have hlo := fun p hp => ctxHol_base_null_bounds hu hv hsol hb (p := p) hp
  have hlow := ctxHol_low_holder_pairs hu hv hell huLen hvLen hγ0 hγ1 hsol hb
  have hreg := ctxHol_forcing_regular hsol hrpos
  have heq := ctxHol_mixed_equations hsol hrpos
  have hFO := hO Λ γ u₀ u₁ v₀ v₁ hu hv huLen hvLen hγ0 hγ1 Ω2 r φ hsol hb
    (Cφ*(1+E)) (by positivity) hφ
  have hoU := ctxHol_wave_u_holder_of_forcing hell hu hv huLen hvLen hγ0 hγ1 hMo.le
    (by positivity : 0 ≤ Mo*(D+Cφ*(1+E))) hk hE hreg.1 hreg.2.2.1.continuousOn heq.2.1
    hFO.1 hFO.2 (fun p hp => (hlo p hp).2.2.2.1.1) heOU
  have hoV := ctxHol_wave_v_holder_of_forcing hell hu hv huLen hvLen hγ0 hγ1 hMo.le
    (by positivity : 0 ≤ Mo*(D+Cφ*(1+E))) hk hE hreg.1 hreg.2.2.1.continuousOn heq.2.1
    hFO.1 hFO.2 (fun p hp => (hlo p hp).2.2.2.1.2) heOV
  have hoaff : E+ell*(Mo*(D+Cφ*(1+E)))+Mo*ell ≤ Co*(1+E) := by
    have hh : 0 ≤ E*ell*Mo*(D+1) := by positivity
    dsimp [Co]
    nlinarith only [hh]
  have hoU' := hoU.trans (ENNReal.ofReal_le_ofReal hoaff)
  have hoV' := hoV.trans (ENNReal.ofReal_le_ofReal hoaff)
  have hopU := ctxHol_pair_of_holder_bound (by positivity : 0 ≤ Co*(1+E)) hoU'
  have hopV := ctxHol_pair_of_holder_bound (by positivity : 0 ≤ Co*(1+E)) hoV'
  have hFU := hR Λ γ u₀ u₁ v₀ v₁ hu hv huLen hvLen hγ0 hγ1 Ω2 r φ hsol hb
    (partialU Q ω) (partialU Q r) (Co*(1+E)) (by positivity)
    (fun p hp => ⟨(hlo p hp).2.2.2.1.1,(hlo p hp).2.2.2.2.1.1⟩)
    (fun p hp q hq => ⟨hopU p hp q hq,(hlow p hp q hq).2.2.1⟩)
  have hFV := hR Λ γ u₀ u₁ v₀ v₁ hu hv huLen hvLen hγ0 hγ1 Ω2 r φ hsol hb
    (partialV Q ω) (partialV Q r) (Co*(1+E)) (by positivity)
    (fun p hp => ⟨(hlo p hp).2.2.2.1.2,(hlo p hp).2.2.2.2.1.2⟩)
    (fun p hp q hq => ⟨hopV p hp q hq,(hlow p hp q hq).2.2.2⟩)
  have hFUeq : EqOn (partialU Q (radiusForcing Λ Ω2 r))
      (fun p => Λ/2*Ω2 p*(partialU Q ω p*r p+partialU Q r p)) Q := fun p hp => ctxHol_radiusForcing_partialU hsol hp
  have hFVeq : EqOn (partialV Q (radiusForcing Λ Ω2 r))
      (fun p => Λ/2*Ω2 p*(partialV Q ω p*r p+partialV Q r p)) Q := fun p hp => ctxHol_radiusForcing_partialV hsol hp
  have hFUb : ∀ p ∈ Q, |partialU Q (radiusForcing Λ Ω2 r) p| ≤ Mr := by
    intro p hp; rw [hFUeq hp]; exact hFU.1 p hp
  have hFVb : ∀ p ∈ Q, |partialV Q (radiusForcing Λ Ω2 r) p| ≤ Mr := by
    intro p hp; rw [hFVeq hp]; exact hFV.1 p hp
  have hFUl : ∀ p ∈ Q, ∀ q ∈ Q, |partialU Q (radiusForcing Λ Ω2 r) p-partialU Q (radiusForcing Λ Ω2 r) q| ≤
      Mr*(D+Co*(1+E))*zDist p q^γ := by
    intro p hp q hq; rw [hFUeq hp,hFUeq hq]; exact hFU.2 p hp q hq
  have hFVl : ∀ p ∈ Q, ∀ q ∈ Q, |partialV Q (radiusForcing Λ Ω2 r) p-partialV Q (radiusForcing Λ Ω2 r) q| ≤
      Mr*(D+Co*(1+E))*zDist p q^γ := by
    intro p hp q hq; rw [hFVeq hp,hFVeq hq]; exact hFV.2 p hp q hq
  have hr2 : ContDiffOn ℝ 2 r Q := hsol.2.2.2.1.of_le (by norm_num)
  have hru2 := Calc.contDiffOn_partialU hsol.2.1 (n := 2) hsol.2.2.2.1
  have hrv2 := Calc.contDiffOn_partialV hsol.2.1 (n := 2) hsol.2.2.2.1
  have hint := ctxHol_rectangle_closure_interior hu hv
  have hrev : EqOn (partialV Q (partialU Q r)) (radiusForcing Λ Ω2 r) Q := by
    intro p hp; rw [Calc.partialV_partialU_comm hsol.2.1 hint hr2 hp,heq.2.2 hp]
  have heRU' : EqOn (partialU Q (partialV Q (partialU Q r))) (partialU Q (radiusForcing Λ Ω2 r)) Q :=
    fun p hp => DoubleNull.partialU_congr hrev hp
  have heRV' : EqOn (partialU Q (partialV Q (partialV Q r))) (partialV Q (radiusForcing Λ Ω2 r)) Q := by
    intro p hp
    rw [← Calc.partialV_partialU_comm hsol.2.1 hint hrv2 hp]
    exact DoubleNull.partialV_congr heq.2.2 hp
  have hrU := ctxHol_wave_u_holder_of_forcing hell hu hv huLen hvLen hγ0 hγ1 hMr.le
    (by positivity : 0 ≤ Mr*(D+Co*(1+E))) hk hE hru2
    (Calc.contDiffOn_partialU hsol.2.1 (n := 1) hreg.2.2.2).continuousOn heRU' hFUb hFUl
    (fun p hp => (hlo p hp).2.2.2.2.2.1) heRU
  have hrV := ctxHol_wave_v_holder_of_forcing hell hu hv huLen hvLen hγ0 hγ1 hMr.le
    (by positivity : 0 ≤ Mr*(D+Co*(1+E))) hk hE hrv2
    (Calc.contDiffOn_partialV hsol.2.1 (n := 1) hreg.2.2.2).continuousOn heRV' hFVb hFVl
    (fun p hp => (hlo p hp).2.2.2.2.2.2.2.2) heRV
  have hraff : E+ell*(Mr*(D+Co*(1+E)))+Mr*ell ≤ Cr*(1+E) := by
    have hh : 0 ≤ E*ell*Mr*(D+1) := by positivity
    dsimp [Cr]
    nlinarith only [hh]
  have hrUp := ctxHol_pair_of_holder_bound (by positivity : 0 ≤ Cr*(1+E))
    (hrU.trans (ENNReal.ofReal_le_ofReal hraff))
  have hrVp := ctxHol_pair_of_holder_bound (by positivity : 0 ≤ Cr*(1+E))
    (hrV.trans (ENNReal.ofReal_le_ofReal hraff))
  have hFM := hR Λ γ u₀ u₁ v₀ v₁ hu hv huLen hvLen hγ0 hγ1 Ω2 r φ hsol hb
    (fun _ => 0) r 0 le_rfl
    (fun p hp => ⟨by simpa only [abs_zero] using hk,(hlo p hp).2.1⟩)
    (fun p hp q hq => ⟨by simp,(hlow p hp q hq).1⟩)
  have hFMl : ∀ p ∈ Q, ∀ q ∈ Q, |radiusForcing Λ Ω2 r p-radiusForcing Λ Ω2 r q| ≤ Cm*zDist p q^γ := by
    intro p hp q hq
    simpa only [radiusForcing,zero_mul,zero_add,add_zero,Cm] using hFM.2 p hp q hq
  have hbig {c : ℝ} (hc : c ≤ C) : c*(1+E) ≤ C*(1+E) := mul_le_mul_of_nonneg_right hc (by positivity)
  refine ⟨hoU'.trans (ENNReal.ofReal_le_ofReal (hbig hCoC)),hoV'.trans (ENNReal.ofReal_le_ofReal (hbig hCoC)),?_⟩
  intro d p hp q hq
  have hd : 0 ≤ zDist p q^γ := Real.rpow_nonneg (zDist_nonneg _ _) _
  have huu := (hrUp p hp q hq).trans (mul_le_mul_of_nonneg_right (hbig hCrC) hd)
  have hvv := (hrVp p hp q hq).trans (mul_le_mul_of_nonneg_right (hbig hCrC) hd)
  have huv : |partialU Q (partialV Q r) p-partialU Q (partialV Q r) q| ≤ C*(1+E)*zDist p q^γ := by
    rw [heq.2.2 hp,heq.2.2 hq]
    exact (hFMl p hp q hq).trans (mul_le_mul_of_nonneg_right
      (hCmC.trans (by nlinarith [mul_nonneg hC.le hE])) hd)
  have hvu : |partialV Q (partialU Q r) p-partialV Q (partialU Q r) q| ≤ C*(1+E)*zDist p q^γ := by
    rw [hrev hp,hrev hq]
    rw [heq.2.2 hp,heq.2.2 hq] at huv
    exact huv
  cases h0 : d 0 <;> cases h1 : d 1 <;> first
    | simpa [Q,List.ofFn_succ,pd,h0,h1] using huu
    | simpa [Q,List.ofFn_succ,pd,h0,h1] using hvv
    | simpa [Q,List.ofFn_succ,pd,h0,h1] using huv
    | simpa [Q,List.ofFn_succ,pd,h0,h1] using hvu

/-- Graph node CTX-HOL: the complete
level-one source Holder size is bounded linearly by 1+E_1. The constant is
chosen only from r0,k before the exponent, Lambda, all rectangles, fields and
edge data. Only source domain C²/C³ regularity and low-order bounds are used. -/
theorem ctxHol_levelOne (r₀ k : ℝ) (hr₀ : 0 < r₀) (ell : ℝ) (hell : 1 ≤ ell) :
    ∃ C : ℝ, 0 < C ∧
    ∀ Λ α u₀ u₁ v₀ v₁ : ℝ, u₀ < u₁ → v₀ < v₁ → u₁-u₀ ≤ ell → v₁-v₀ ≤ ell →
    1/2 < α → α < 1 → ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
    IsDoubleNullSolution 2 Λ Q Ω2 r φ → BaseBounds Λ r₀ k Q Ω2 r φ →
      interiorHolder 1 α Q Ω2 r φ ≤ ENNReal.ofReal C*(1+edgeOne α u₀ u₁ v₀ v₁ Ω2 r φ) := by
  obtain ⟨Cs,hCs,hS⟩ := ctxHol_scalar_levelOne r₀ k hr₀ ell hell
  obtain ⟨Cp,hCp,hP⟩ := ctxHol_scalar_first_lower_exponent r₀ k hr₀ ell hell
  obtain ⟨Cg,hCg,hG⟩ := ctxHol_geometry_levelOne_of_pairs r₀ k Cp hr₀ hCp.le ell hell
  let C := Cs+12*Cg
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro Λ α u₀ u₁ v₀ v₁ hu hv huLen hvLen hα0 hα1 Ω2 r φ
  dsimp only
  intro hsol hb
  let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
  let E := edgeOne α u₀ u₁ v₀ v₁ Ω2 r φ
  by_cases hfin : E=⊤
  · change _ ≤ ENNReal.ofReal C*(1+E)
    have hc : ENNReal.ofReal C ≠ 0 := (ENNReal.ofReal_pos.mpr hC).ne'
    simp only [hfin,add_top,ENNReal.mul_top hc,le_top]
  · have hE0 : 0 ≤ E.toReal := ENNReal.toReal_nonneg
    let β := α-1/2
    have hβ0 : 0 ≤ β := by dsimp [β]; linarith
    have hβ1 : β ≤ 1 := by dsimp [β]; linarith
    have hβα : β ≤ α := by dsimp [β]; linarith
    have he (A : ℝ) (hA : 0 ≤ A) : ENNReal.ofReal (A*(1+E.toReal)) = ENNReal.ofReal A*(1+E) := by
      rw [ENNReal.ofReal_mul hA,ENNReal.ofReal_add (by norm_num) hE0,
        ENNReal.ofReal_one,ENNReal.ofReal_toReal hfin]
    have hsp := hP Λ α β u₀ u₁ v₀ v₁ hu hv huLen hvLen hβ0 hβα hα1.le Ω2 r φ hsol hb
    change holderSemi β Q (partialU Q φ) ≤ ENNReal.ofReal Cp*(1+E) ∧
      holderSemi β Q (partialV Q φ) ≤ ENNReal.ofReal Cp*(1+E) at hsp
    rw [← he Cp hCp.le] at hsp
    have hpu := ctxHol_pair_of_holder_bound (by positivity : 0 ≤ Cp*(1+E.toReal)) hsp.1
    have hpv := ctxHol_pair_of_holder_bound (by positivity : 0 ≤ Cp*(1+E.toReal)) hsp.2
    have hωC := hsol.2.2.1.log (fun p hp => (hsol.2.2.2.2.2.1 p hp).ne')
    have heOU : holderSemi1 β (Icc u₀ u₁)
        (iteratedDerivWithin 1 (fun u => Real.log (Ω2 (u,v₀))) (Icc u₀ u₁)) ≤ E :=
      le_add_self.trans (le_self_add.trans (le_self_add.trans le_self_add))
    have heOV : holderSemi1 β (Icc v₀ v₁)
        (iteratedDerivWithin 1 (fun v => Real.log (Ω2 (u₀,v))) (Icc v₀ v₁)) ≤ E :=
      le_add_self.trans (le_self_add.trans le_self_add)
    have heRU : holderSemi1 β (Icc u₀ u₁)
        (iteratedDerivWithin 2 (fun u => r (u,v₀)) (Icc u₀ u₁)) ≤ E := le_add_self.trans le_self_add
    have heRV : holderSemi1 β (Icc v₀ v₁)
        (iteratedDerivWithin 2 (fun v => r (u₀,v)) (Icc v₀ v₁)) ≤ E := le_add_self
    have heO := ctxHol_edge_holder_pairs hu hv 1 (hωC.of_le (by norm_num)) hfin heOU heOV
    have heR := ctxHol_edge_holder_pairs hu hv 2 (hsol.2.2.2.1.of_le (by norm_num)) hfin heRU heRV
    simp only [Function.iterate_succ_apply,Function.iterate_zero_apply] at heO heR
    have hg := hG Λ β u₀ u₁ v₀ v₁ hu hv huLen hvLen hβ0 hβ1 Ω2 r φ hsol hb E.toReal hE0
      (fun p hp q hq => ⟨hpu p hp q hq,hpv p hp q hq⟩) heO.1 heO.2 heR.1 heR.2
    have hou := ctxHol_pair_of_holder_bound (by positivity : 0 ≤ Cg*(1+E.toReal)) hg.1
    have hov := ctxHol_pair_of_holder_bound (by positivity : 0 ≤ Cg*(1+E.toReal)) hg.2.1
    have howords : ∀ d : Fin 1 → Bool, ∀ p ∈ Q, ∀ q ∈ Q,
        |((List.ofFn d).foldr (fun b g => pd Q b g) (fun p => Real.log (Ω2 p))) p-
          ((List.ofFn d).foldr (fun b g => pd Q b g) (fun p => Real.log (Ω2 p))) q| ≤
          Cg*(1+E.toReal)*zDist p q^β := by
      intro d p hp q hq
      cases hd : d 0
      · simpa [Q,List.ofFn_succ,pd,hd] using hov p hp q hq
      · simpa [Q,List.ofFn_succ,pd,hd] using hou p hp q hq
    have ho := ctxHol_holderSize_of_null_pairs hsol.2.1 1 (hωC.of_le (by norm_num))
      (by positivity : 0 ≤ Cg*(1+E.toReal)) hβ0 hβ1 howords
    have hr := ctxHol_holderSize_of_null_pairs hsol.2.1 2 (hsol.2.2.2.1.of_le (by norm_num))
      (by positivity : 0 ≤ Cg*(1+E.toReal)) hβ0 hβ1 hg.2.2
    have hφ := hS Λ α u₀ u₁ v₀ v₁ hu hv huLen hvLen (by linarith : 0 ≤ α) hα1.le Ω2 r φ hsol hb
    change c3xHolderDerivativeSize 1 α (rhoTDomain Q) (pullbackRhoT φ) ≤ ENNReal.ofReal Cs*(1+E) at hφ
    rw [← he Cs hCs.le] at hφ
    norm_num only [Nat.reduceAdd,pow_succ,pow_zero,one_mul] at ho hr
    have hh := add_le_add (add_le_add hφ ho) hr
    change interiorHolder 1 α Q Ω2 r φ ≤ _ at hh
    have hs : ENNReal.ofReal (Cs*(1+E.toReal))+ENNReal.ofReal (4*(Cg*(1+E.toReal)))+
        ENNReal.ofReal (8*(Cg*(1+E.toReal))) = ENNReal.ofReal (C*(1+E.toReal)) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      dsimp [C]
      ring
    rw [hs,he C hC.le] at hh
    exact hh

end CriticalCollapse.CtxHol.LongOne


namespace CriticalCollapse.CtxHol
open Set
/-- Graph node CTX-HOL: the complete long-side
level-one estimate, with its constant chosen from r0,k,ell before alpha,
the side lengths and every solution, using exactly the actual E_1. -/
theorem ctxHol_longSideHolderOne (r₀ k ell : ℝ) (hr₀ : 0 < r₀) (_hell : 0 ≤ ell) :
    ∃ C : ℝ, 0 < C ∧
    ∀ Λ α u₀ v₀ a b : ℝ, 1/2 < α → α < 1 → 0 < a → 0 < b → a+b ≤ ell →
    ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    let Q := Icc u₀ (u₀+a) ×ˢ Icc v₀ (v₀+b)
    IsDoubleNullSolution 2 Λ Q Ω2 r φ → BaseBounds Λ r₀ k Q Ω2 r φ →
      interiorHolder 1 α Q Ω2 r φ ≤ ENNReal.ofReal C*
        (1+edgeOne α u₀ (u₀+a) v₀ (v₀+b) Ω2 r φ) := by
  obtain ⟨C,hC,hBound⟩ := LongOne.ctxHol_levelOne r₀ k hr₀ (max 1 ell) (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro Λ α u₀ v₀ a b hα0 hα1 ha hb hab Ω2 r φ
  dsimp only
  intro hsol hbase
  exact hBound Λ α u₀ (u₀+a) v₀ (v₀+b) (by linarith) (by linarith)
    (by linarith [le_max_right (1:ℝ) ell]) (by linarith [le_max_right (1:ℝ) ell])
    hα0 hα1 Ω2 r φ hsol hbase
end CriticalCollapse.CtxHol

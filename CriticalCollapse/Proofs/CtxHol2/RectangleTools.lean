module

public import CriticalCollapse.Proofs.CtxHol.RectangleHolder

@[expose] public section

namespace CriticalCollapse.CtxHol

open Set MeasureTheory intervalIntegral ZClass

/-- Graph node CTX-HOL: a continuous linear
transport field has a full two-dimensional Holder estimate when its coefficients are Holder in the transverse direction. Per-pair Gronwall is
run before taking the interior seminorm; no finite interior Holder norm is assumed.
The estimate is uniform in all side lengths at most one and all `gamma` in `[0,1]`. -/
theorem ctxHol_linear_rectangle_holder_of_transverse_holder
    {u₀ u₁ v₀ v₁ γ K L M T B E : ℝ} {f A R : ℝ × ℝ → ℝ}
    (_hv₀ : v₀ ≤ v₁) (_huLen : u₁ - u₀ ≤ 1) (hvLen : v₁ - v₀ ≤ 1)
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
      ENNReal.ofReal ((E + L * T + M) * Real.exp K + (K * T + B)) := by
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
    · exact ctxHol_linear_pair_short (hc f hf u hu) (hc f hf u' hu')
        (hc A hA u hu) (hc A hA u' hu') (hc R hR u hu) (hc R hR u' hu')
        (abs_pos.mpr (sub_ne_zero.mpr heq)) hK hL hM hT hE hvLen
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
    have hlen : |v-v'| ≤ 1 := abs_le.mpr ⟨by linarith [hv.1,hv.2,hv'.1,hv'.2],
      by linarith [hv.1,hv.2,hv'.1,hv'.2]⟩
    have hm : |f (u,v) - f (u,v')| ≤ (K * T + B) * |v-v'| := by
      simpa only [Real.norm_eq_abs] using hmean
    exact hm.trans (ctxHol_lipschitz_to_holder hγ1 (by positivity) hlen)

/-- Graph node CTX-HOL: interchanging the
two characteristic axes preserves a Euclidean Holder bound, with no change of
constant. -/
theorem ctxHol_holderSemi_swap_bound {u₀ u₁ v₀ v₁ γ C : ℝ} {f : ℝ × ℝ → ℝ}
    (hC : 0 ≤ C)
    (h : holderSemi γ (Icc v₀ v₁ ×ˢ Icc u₀ u₁) (fun p => f (p.2,p.1)) ≤ ENNReal.ofReal C) :
    holderSemi γ (Icc u₀ u₁ ×ˢ Icc v₀ v₁) f ≤ ENNReal.ofReal C := by
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have hreal : (holderSemi γ (Icc v₀ v₁ ×ˢ Icc u₀ u₁) (fun p => f (p.2,p.1))).toReal ≤ C := by
    simpa only [ENNReal.toReal_ofReal hC] using ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  apply holderSemi_le_ofReal
  intro p hp q hq _
  have hh := abs_sub_le_holderSemi hfin (x := (p.2,p.1)) (y := (q.2,q.1)) ⟨hp.2,hp.1⟩ ⟨hq.2,hq.1⟩
  have he : zDist (p.2,p.1) (q.2,q.1) = zDist p q := by unfold zDist; congr 1; ring
  rw [he] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right hreal (Real.rpow_nonneg (zDist_nonneg _ _) _))

/-- Graph node CTX-HOL: the symmetric
linear rectangle Holder estimate, transported in u from the left edge, with
Holder control of coefficients in v. -/
theorem ctxHol_linear_rectangle_holder_v
    {u₀ u₁ v₀ v₁ γ K L M T B E : ℝ} {f A R : ℝ × ℝ → ℝ}
    (hu₀ : u₀ ≤ u₁) (huLen : u₁-u₀ ≤ 1) (hvLen : v₁-v₀ ≤ 1)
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
      ENNReal.ofReal ((E+L*T+M)*Real.exp K+(K*T+B)) := by
  have hc (g : ℝ × ℝ → ℝ) (hg : ContinuousOn g (Icc u₀ u₁ ×ˢ Icc v₀ v₁)) :
      ContinuousOn (fun p : ℝ × ℝ => g (p.2,p.1)) (Icc v₀ v₁ ×ˢ Icc u₀ u₁) :=
    hg.comp (Continuous.continuousOn (by fun_prop)) (fun p hp => ⟨hp.2,hp.1⟩)
  apply ctxHol_holderSemi_swap_bound (by positivity)
  exact ctxHol_linear_rectangle_holder_of_transverse_holder hu₀ hvLen huLen hγ0 hγ1 hK hL hM hT hB hE
    (hc f hf) (hc A hA) (hc R hR)
    (fun p hp => hAb (p.2,p.1) ⟨hp.2,hp.1⟩)
    (fun p hp => hRb (p.2,p.1) ⟨hp.2,hp.1⟩)
    (fun p hp => hfb (p.2,p.1) ⟨hp.2,hp.1⟩)
    hAlip hRlip hedge (fun p hp => hd (p.2,p.1) ⟨hp.2,hp.1⟩)

end CriticalCollapse.CtxHol

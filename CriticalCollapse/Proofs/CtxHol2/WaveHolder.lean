module

public import CriticalCollapse.Proofs.CtxHol2.RectangleTools
public import CriticalCollapse.Proofs.CtxHol.BaseBridge

@[expose] public section

namespace CriticalCollapse.CtxHol

open Set ZClass

/-- Graph node CTX-HOL: a bounded wave
forcing with a full Holder pair bound propagates the first u-derivative from
its bottom-edge Holder data. No top-order sup is used. -/
theorem ctxHol_wave_u_holder_of_forcing {u₀ u₁ v₀ v₁ γ B L T E : ℝ}
    (hu : u₀ < u₁) (hv : v₀ < v₁) (huLen : u₁-u₀ ≤ 1) (hvLen : v₁-v₀ ≤ 1)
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
      ENNReal.ofReal (E+L+B) := by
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
  have hh := ctxHol_linear_rectangle_holder_of_transverse_holder hv.le huLen hvLen hγ0 hγ1
    (K := 0) (L := 0) (M := L) (T := T) (B := B) (E := E)
    le_rfl le_rfl hL hT hB hE hfU.continuousOn continuousOn_const hH
    (by intro p hp; simp) hHb hfb (by intros; simp) hl hedge hd
  simpa only [Q,zero_mul,zero_add,add_zero,Real.exp_zero,mul_one] using hh

/-- Graph node CTX-HOL: symmetric first
v-derivative Holder propagation from the left edge for a bounded Holder forcing. -/
theorem ctxHol_wave_v_holder_of_forcing {u₀ u₁ v₀ v₁ γ B L T E : ℝ}
    (hu : u₀ < u₁) (hv : v₀ < v₁) (huLen : u₁-u₀ ≤ 1) (hvLen : v₁-v₀ ≤ 1)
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
      ENNReal.ofReal (E+L+B) := by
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
  have hh := ctxHol_linear_rectangle_holder_v hu.le huLen hvLen hγ0 hγ1
    (K := 0) (L := 0) (M := L) (T := T) (B := B) (E := E)
    le_rfl le_rfl hL hT hB hE hfV.continuousOn continuousOn_const hH
    (by intro p hp; simp) hHb hfb (by intros; simp) hl hedge hd
  simpa only [Q,zero_mul,zero_add,add_zero,Real.exp_zero,mul_one] using hh

end CriticalCollapse.CtxHol

module

public import CriticalCollapse.Proofs.GtChain176.JetTools

@[expose] public section
namespace CriticalCollapse.GtChain176
open Set GtCt14 GtCore148 GGGou2 CtxHol Loc4b ZClass

/-- Graph node C3-HOL: a C¹ coefficient times an
already Hölder top jet, plus a C¹ remainder, is Hölder transversally.
This bound is affine in the previous top-jet Hölder constant Z. -/
theorem c3Hol_coupled_source_pairs {u₀ u₁ v₀ v₁ B K Z γ ell : ℝ}
    {G z R : ℝ × ℝ → ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K) (hZ : 0 ≤ Z)
    (hell : 1 ≤ ell) (huLen : u₁-u₀ ≤ ell) (hvLen : v₁-v₀ ≤ ell)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (cG : ContDiffOn ℝ 1 G (Icc u₀ u₁ ×ˢ Icc v₀ v₁))
    (cR : ContDiffOn ℝ 1 R (Icc u₀ u₁ ×ˢ Icc v₀ v₁))
    (bG : JetDist 1 (Icc u₀ u₁ ×ˢ Icc v₀ v₁) G (fun _ => 0) B)
    (bR : JetDist 1 (Icc u₀ u₁ ×ˢ Icc v₀ v₁) R (fun _ => 0) B)
    (bz : ∀ p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁, |z p| ≤ K)
    (hz : holderSemi γ (Icc u₀ u₁ ×ˢ Icc v₀ v₁) z ≤ ENNReal.ofReal Z) :
    (∀ u ∈ Icc u₀ u₁, ∀ u' ∈ Icc u₀ u₁, ∀ v ∈ Icc v₀ v₁,
      |(G (u,v)*z (u,v)+R (u,v))-(G (u',v)*z (u',v)+R (u',v))| ≤
        (B*Z+(K*B+B)*ell)*|u-u'|^γ) ∧
    (∀ u ∈ Icc u₀ u₁, ∀ v ∈ Icc v₀ v₁, ∀ v' ∈ Icc v₀ v₁,
      |(G (u,v)*z (u,v)+R (u,v))-(G (u,v')*z (u,v')+R (u,v'))| ≤
        (B*Z+(K*B+B)*ell)*|v-v'|^γ) := by
  have hGl := c3Hol_jet_lipschitz cG bG
  have hRl := c3Hol_jet_lipschitz cR bR
  have hzp := ctxHol_pair_of_holder_bound hZ hz
  have hGb (p) (hp : p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁) : |G p| ≤ B := by
    simpa only [sub_zero] using bG.zero p hp
  have hnum {a : ℝ} (ha : 0 ≤ a) (hlen : a ≤ ell) :
      B*(Z*a^γ)+K*(B*a)+B*a ≤ (B*Z+(K*B+B)*ell)*a^γ := by
    have h := Long.ctxHol_rpow_lower ha hell hlen hγ0 hγ1 le_rfl
    simp only [Real.rpow_one] at h
    have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ K*B+B by positivity)
    nlinarith
  constructor
  · intro u hu u' hu' v hv
    have h := abs_mul_sub_mul_bound (hGb (u,v) ⟨hu,hv⟩) (bz (u',v) ⟨hu',hv⟩)
      (hGl.1 u hu u' hu' v hv) (by simpa [zDist,Real.sqrt_sq_eq_abs] using hzp (u,v) ⟨hu,hv⟩ (u',v) ⟨hu',hv⟩)
    have ht := (abs_add_le (G (u,v)*z (u,v)-G (u',v)*z (u',v)) (R (u,v)-R (u',v)))
    have ha : |u-u'| ≤ ell := abs_le.mpr ⟨by linarith [hu.1,hu.2,hu'.1,hu'.2],by linarith [hu.1,hu.2,hu'.1,hu'.2]⟩
    have he : |G (u,v)*z (u,v)+R (u,v)-(G (u',v)*z (u',v)+R (u',v))| ≤
        B*(Z*|u-u'|^γ)+K*(B*|u-u'|)+B*|u-u'| := by
      have hl := hRl.1 u hu u' hu' v hv
      convert ht.trans (add_le_add h hl) using 1; ring
    exact he.trans (hnum (abs_nonneg _) ha)
  · intro u hu v hv v' hv'
    have h := abs_mul_sub_mul_bound (hGb (u,v) ⟨hu,hv⟩) (bz (u,v') ⟨hu,hv'⟩)
      (hGl.2 u hu v hv v' hv') (by simpa [zDist,Real.sqrt_sq_eq_abs] using hzp (u,v) ⟨hu,hv⟩ (u,v') ⟨hu,hv'⟩)
    have ht := (abs_add_le (G (u,v)*z (u,v)-G (u,v')*z (u,v')) (R (u,v)-R (u,v')))
    have ha : |v-v'| ≤ ell := abs_le.mpr ⟨by linarith [hv.1,hv.2,hv'.1,hv'.2],by linarith [hv.1,hv.2,hv'.1,hv'.2]⟩
    have he : |G (u,v)*z (u,v)+R (u,v)-(G (u,v')*z (u,v')+R (u,v'))| ≤
        B*(Z*|v-v'|^γ)+K*(B*|v-v'|)+B*|v-v'| := by
      have hl := hRl.2 u hu v hv v' hv'
      convert ht.trans (add_le_add h hl) using 1; ring
    exact he.trans (hnum (abs_nonneg _) ha)

/-- Graph node C3-HOL: transport of a top jet
forced by a previously Hölder jet, in the incoming pure direction. -/
theorem c3Hol_coupled_holder_u {u₀ u₁ v₀ v₁ B K Z E γ ell : ℝ}
    {f G z R : ℝ × ℝ → ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K) (hZ : 0 ≤ Z) (hE : 0 ≤ E)
    (hell : 1 ≤ ell) (hv : v₀ ≤ v₁) (huLen : u₁-u₀ ≤ ell) (hvLen : v₁-v₀ ≤ ell)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (cf : ContinuousOn f (Icc u₀ u₁ ×ˢ Icc v₀ v₁))
    (cz : ContinuousOn z (Icc u₀ u₁ ×ˢ Icc v₀ v₁))
    (cG : ContDiffOn ℝ 1 G (Icc u₀ u₁ ×ˢ Icc v₀ v₁))
    (cR : ContDiffOn ℝ 1 R (Icc u₀ u₁ ×ˢ Icc v₀ v₁))
    (bG : JetDist 1 (Icc u₀ u₁ ×ˢ Icc v₀ v₁) G (fun _ => 0) B)
    (bR : JetDist 1 (Icc u₀ u₁ ×ˢ Icc v₀ v₁) R (fun _ => 0) B)
    (bf : ∀ p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁, |f p| ≤ K)
    (bz : ∀ p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁, |z p| ≤ K)
    (hz : holderSemi γ (Icc u₀ u₁ ×ˢ Icc v₀ v₁) z ≤ ENNReal.ofReal Z)
    (hedge : ∀ u ∈ Icc u₀ u₁, ∀ u' ∈ Icc u₀ u₁, |f (u,v₀)-f (u',v₀)| ≤ E*|u-u'|^γ)
    (hd : ∀ p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁, HasDerivWithinAt (fun v => f (p.1,v))
      (G p*z p+R p) (Icc v₀ v₁) p.2) :
    holderSemi γ (Icc u₀ u₁ ×ˢ Icc v₀ v₁) f ≤
      ENNReal.ofReal (E+ell*(B*Z+(K*B+B)*ell)+(B*K+B)*ell) := by
  have hp := c3Hol_coupled_source_pairs hB hK hZ hell huLen hvLen hγ0 hγ1 cG cR bG bR bz hz
  have hb : ∀ p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁, |G p*z p+R p| ≤ B*K+B := by
    intro p hq
    have hg : |G p| ≤ B := by simpa only [sub_zero] using bG.zero p hq
    have hr : |R p| ≤ B := by simpa only [sub_zero] using bR.zero p hq
    exact (abs_add_le _ _).trans (add_le_add (by rw [abs_mul]; exact mul_le_mul hg (bz p hq) (abs_nonneg _) hB) hr)
  have hh := Long.ctxHol_linear_rectangle_holder_of_transverse_holder hell hv huLen hvLen hγ0 hγ1
    (A := fun _ => 0) (R := fun p => G p*z p+R p)
    (K := 0) (L := 0) (M := B*Z+(K*B+B)*ell) (T := K) (B := B*K+B) (E := E)
    le_rfl le_rfl (by positivity) hK (by positivity) hE cf continuousOn_const
    ((cG.continuousOn.mul cz).add cR.continuousOn) (by intro p _; simp) hb bf
    (by intro u _ u' _ v _; simp) hp.1 hedge
    (fun p hq => by simpa only [zero_mul,zero_add] using hd p hq)
  simpa only [zero_mul,zero_add,Real.exp_zero,mul_one] using hh

/-- Graph node C3-HOL: transport of a top jet
forced by a previously Hölder jet, in the outgoing pure direction. -/
theorem c3Hol_coupled_holder_v {u₀ u₁ v₀ v₁ B K Z E γ ell : ℝ}
    {f G z R : ℝ × ℝ → ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K) (hZ : 0 ≤ Z) (hE : 0 ≤ E)
    (hell : 1 ≤ ell) (hu : u₀ ≤ u₁) (huLen : u₁-u₀ ≤ ell) (hvLen : v₁-v₀ ≤ ell)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (cf : ContinuousOn f (Icc u₀ u₁ ×ˢ Icc v₀ v₁))
    (cz : ContinuousOn z (Icc u₀ u₁ ×ˢ Icc v₀ v₁))
    (cG : ContDiffOn ℝ 1 G (Icc u₀ u₁ ×ˢ Icc v₀ v₁))
    (cR : ContDiffOn ℝ 1 R (Icc u₀ u₁ ×ˢ Icc v₀ v₁))
    (bG : JetDist 1 (Icc u₀ u₁ ×ˢ Icc v₀ v₁) G (fun _ => 0) B)
    (bR : JetDist 1 (Icc u₀ u₁ ×ˢ Icc v₀ v₁) R (fun _ => 0) B)
    (bf : ∀ p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁, |f p| ≤ K)
    (bz : ∀ p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁, |z p| ≤ K)
    (hz : holderSemi γ (Icc u₀ u₁ ×ˢ Icc v₀ v₁) z ≤ ENNReal.ofReal Z)
    (hedge : ∀ v ∈ Icc v₀ v₁, ∀ v' ∈ Icc v₀ v₁, |f (u₀,v)-f (u₀,v')| ≤ E*|v-v'|^γ)
    (hd : ∀ p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁, HasDerivWithinAt (fun u => f (u,p.2))
      (G p*z p+R p) (Icc u₀ u₁) p.1) :
    holderSemi γ (Icc u₀ u₁ ×ˢ Icc v₀ v₁) f ≤
      ENNReal.ofReal (E+ell*(B*Z+(K*B+B)*ell)+(B*K+B)*ell) := by
  have hp := c3Hol_coupled_source_pairs hB hK hZ hell huLen hvLen hγ0 hγ1 cG cR bG bR bz hz
  have hb : ∀ p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁, |G p*z p+R p| ≤ B*K+B := by
    intro p hq
    have hg : |G p| ≤ B := by simpa only [sub_zero] using bG.zero p hq
    have hr : |R p| ≤ B := by simpa only [sub_zero] using bR.zero p hq
    exact (abs_add_le _ _).trans (add_le_add (by rw [abs_mul]; exact mul_le_mul hg (bz p hq) (abs_nonneg _) hB) hr)
  have hh := Long.ctxHol_linear_rectangle_holder_v hell hu huLen hvLen hγ0 hγ1
    (A := fun _ => 0) (R := fun p => G p*z p+R p)
    (K := 0) (L := 0) (M := B*Z+(K*B+B)*ell) (T := K) (B := B*K+B) (E := E)
    le_rfl le_rfl (by positivity) hK (by positivity) hE cf continuousOn_const
    ((cG.continuousOn.mul cz).add cR.continuousOn) (by intro p _; simp) hb bf
    (by intro v _ v' _ u _; simp)
    (fun v hv v' hv' u hu => hp.2 u hu v hv v' hv') hedge
    (fun p hq => by simpa only [zero_mul,zero_add] using hd p hq)
  simpa only [zero_mul,zero_add,Real.exp_zero,mul_one] using hh

end CriticalCollapse.GtChain176

module

public import CriticalCollapse.Proofs.CtxHol.RectangleHolder
public import CriticalCollapse.Proofs.CtxHol.ScalarSup

@[expose] public section

namespace CriticalCollapse.CtxHol

open Set MeasureTheory intervalIntegral

/-- Graph node CTX-HOL: on an interval
of length at most ell the linear transport sup bound has an explicit constant,
independent of the interval, the field, and its edge size. -/
theorem ctxHol_linear_sup_length {a b K B S ell : ℝ} {f A R : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hA : ContinuousOn A (Icc a b))
    (hR : ContinuousOn R (Icc a b)) (hK : 0 ≤ K) (hB : 0 ≤ B) (hS : 0 ≤ S)
    (hell : 0 ≤ ell) (hlen : b - a ≤ ell)
    (hAb : ∀ t ∈ Icc a b, |A t| ≤ K) (hRb : ∀ t ∈ Icc a b, |R t| ≤ B)
    (hedge : |f a| ≤ S)
    (heq : ∀ t ∈ Icc a b, f t = f a + ∫ s in a..t, (A s * f s + R s)) :
    ∀ t ∈ Icc a b,
      |f t| ≤ ((1 + ell * B) * Real.exp (K * ell)) * (1 + S) := by
  intro t ht
  have hm := ctxHol_linear_sup hf hA hR hK hB hAb hRb hedge heq t ht
  have hsmall : S + (b - a) * B ≤ (1 + ell * B) * (1 + S) := by
    nlinarith [mul_le_mul_of_nonneg_right hlen hB, mul_nonneg hS (mul_nonneg hell hB)]
  have hexp : Real.exp (K * (t - a)) ≤ Real.exp (K * ell) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hK)
  calc |f t| ≤ (S + (b - a) * B) * Real.exp (K * (t - a)) := hm
    _ ≤ ((1 + ell * B) * (1 + S)) * Real.exp (K * ell) :=
      mul_le_mul hsmall hexp (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

/-- Graph node CTX-HOL: integrating a
bounded commuted geometric forcing propagates its tangential edge sup. This
uses the Volterra identity and does not require an extra classical derivative. -/
theorem ctxHol_integrated_sup {a b S B : ℝ} {f R : ℝ → ℝ}
    (hB : 0 ≤ B) (hlen : b-a ≤ 1)
    (_hR : ContinuousOn R (Icc a b))
    (hRb : ∀ t ∈ Icc a b, |R t| ≤ B)
    (heq : ∀ t ∈ Icc a b, f t = f a + ∫ s in a..t, R s)
    (hedge : |f a| ≤ S) :
    ∀ t ∈ Icc a b, |f t| ≤ S+B := by
  intro t ht
  have hi : |∫ s in a..t, R s| ≤ (t-a)*B := by
    have hm := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := t) (f := R) (C := B)
      (by intro s hs; rw [uIoc_of_le ht.1] at hs
          simpa only [Real.norm_eq_abs] using hRb s ⟨hs.1.le,hs.2.trans ht.2⟩)
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.1), mul_comm B] using hm
  calc |f t| = |f a + ∫ s in a..t, R s| := by rw [heq t ht]
    _ ≤ |f a| + |∫ s in a..t, R s| := abs_add_le _ _
    _ ≤ S + (t-a)*B := add_le_add hedge hi
    _ ≤ S+B := by nlinarith [mul_le_mul_of_nonneg_right (by linarith [ht.2] : t-a ≤ 1) hB]

/-- Graph node CTX-HOL: a two-dimensional
Volterra identity propagates a uniform bottom-edge bound through a bounded
forcing. This applies at the top classical order without a further derivative. -/
theorem ctxHol_volterra_sup_u {u₀ u₁ v₀ v₁ S B : ℝ}
    {f R : ℝ × ℝ → ℝ} {e : ℝ → ℝ} (hB : 0 ≤ B) (hlen : v₁-v₀ ≤ 1)
    (hRb : ∀ p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁, |R p| ≤ B)
    (hedge : ∀ u ∈ Icc u₀ u₁, |e u| ≤ S)
    (heq : ∀ p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁,
      f p = e p.1 + ∫ s in v₀..p.2, R (p.1,s)) :
    ∀ p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁, |f p| ≤ S+B := by
  intro p hp
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := v₀) (b := p.2) (f := fun s => R (p.1,s)) (C := B) (by
      intro s hs
      rw [uIoc_of_le hp.2.1] at hs
      simpa only [Real.norm_eq_abs] using hRb (p.1,s) ⟨hp.1,hs.1.le,hs.2.trans hp.2.2⟩)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hp.2.1)] at hi
  calc |f p| = |e p.1 + ∫ s in v₀..p.2, R (p.1,s)| := by rw [heq p hp]
    _ ≤ |e p.1| + |∫ s in v₀..p.2, R (p.1,s)| := abs_add_le _ _
    _ ≤ S+B*(p.2-v₀) := add_le_add (hedge p.1 hp.1) hi
    _ ≤ S+B := by nlinarith [mul_le_mul_of_nonneg_left (by linarith [hp.2.2] : p.2-v₀ ≤ 1) hB]

/-- Graph node CTX-HOL: the symmetric
left-edge bounded-forcing Volterra estimate. -/
theorem ctxHol_volterra_sup_v {u₀ u₁ v₀ v₁ S B : ℝ}
    {f R : ℝ × ℝ → ℝ} {e : ℝ → ℝ} (hB : 0 ≤ B) (hlen : u₁-u₀ ≤ 1)
    (hRb : ∀ p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁, |R p| ≤ B)
    (hedge : ∀ v ∈ Icc v₀ v₁, |e v| ≤ S)
    (heq : ∀ p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁,
      f p = e p.2 + ∫ s in u₀..p.1, R (s,p.2)) :
    ∀ p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁, |f p| ≤ S+B := by
  intro p hp
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := u₀) (b := p.1) (f := fun s => R (s,p.2)) (C := B) (by
      intro s hs
      rw [uIoc_of_le hp.1.1] at hs
      simpa only [Real.norm_eq_abs] using hRb (s,p.2) ⟨⟨hs.1.le,hs.2.trans hp.1.2⟩,hp.2⟩)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hp.1.1)] at hi
  calc |f p| = |e p.2 + ∫ s in u₀..p.1, R (s,p.2)| := by rw [heq p hp]
    _ ≤ |e p.2| + |∫ s in u₀..p.1, R (s,p.2)| := abs_add_le _ _
    _ ≤ S+B*(p.1-u₀) := add_le_add (hedge p.2 hp.2) hi
    _ ≤ S+B := by nlinarith [mul_le_mul_of_nonneg_left (by linarith [hp.1.2] : p.1-u₀ ≤ 1) hB]

/-- Graph node CTX-HOL: a two-dimensional
Volterra identity propagates a uniform bottom-edge bound over arbitrary side lengths through a bounded
forcing. This applies at the top classical order without a further derivative. -/
theorem ctxHol_volterra_sup_u_length {u₀ u₁ v₀ v₁ S B ell : ℝ}
    {f R : ℝ × ℝ → ℝ} {e : ℝ → ℝ} (hB : 0 ≤ B) (hlen : v₁-v₀ ≤ ell)
    (hRb : ∀ p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁, |R p| ≤ B)
    (hedge : ∀ u ∈ Icc u₀ u₁, |e u| ≤ S)
    (heq : ∀ p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁,
      f p = e p.1 + ∫ s in v₀..p.2, R (p.1,s)) :
    ∀ p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁, |f p| ≤ S+ell*B := by
  intro p hp
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := v₀) (b := p.2) (f := fun s => R (p.1,s)) (C := B) (by
      intro s hs
      rw [uIoc_of_le hp.2.1] at hs
      simpa only [Real.norm_eq_abs] using hRb (p.1,s) ⟨hp.1,hs.1.le,hs.2.trans hp.2.2⟩)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hp.2.1)] at hi
  calc |f p| = |e p.1 + ∫ s in v₀..p.2, R (p.1,s)| := by rw [heq p hp]
    _ ≤ |e p.1| + |∫ s in v₀..p.2, R (p.1,s)| := abs_add_le _ _
    _ ≤ S+B*(p.2-v₀) := add_le_add (hedge p.1 hp.1) hi
    _ ≤ S+ell*B := by nlinarith [mul_le_mul_of_nonneg_left (by linarith [hp.2.2] : p.2-v₀ ≤ ell) hB]

/-- Graph node CTX-HOL: the symmetric
left-edge bounded-forcing Volterra estimate. -/
theorem ctxHol_volterra_sup_v_length {u₀ u₁ v₀ v₁ S B ell : ℝ}
    {f R : ℝ × ℝ → ℝ} {e : ℝ → ℝ} (hB : 0 ≤ B) (hlen : u₁-u₀ ≤ ell)
    (hRb : ∀ p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁, |R p| ≤ B)
    (hedge : ∀ v ∈ Icc v₀ v₁, |e v| ≤ S)
    (heq : ∀ p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁,
      f p = e p.2 + ∫ s in u₀..p.1, R (s,p.2)) :
    ∀ p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁, |f p| ≤ S+ell*B := by
  intro p hp
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := u₀) (b := p.1) (f := fun s => R (s,p.2)) (C := B) (by
      intro s hs
      rw [uIoc_of_le hp.1.1] at hs
      simpa only [Real.norm_eq_abs] using hRb (s,p.2) ⟨⟨hs.1.le,hs.2.trans hp.1.2⟩,hp.2⟩)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hp.1.1)] at hi
  calc |f p| = |e p.2 + ∫ s in u₀..p.1, R (s,p.2)| := by rw [heq p hp]
    _ ≤ |e p.2| + |∫ s in u₀..p.1, R (s,p.2)| := abs_add_le _ _
    _ ≤ S+B*(p.1-u₀) := add_le_add (hedge p.2 hp.2) hi
    _ ≤ S+ell*B := by nlinarith [mul_le_mul_of_nonneg_left (by linarith [hp.1.2] : p.1-u₀ ≤ ell) hB]

end CriticalCollapse.CtxHol

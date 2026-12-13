module

public import CriticalCollapse.Proofs.ExtOwnerB.Products

@[expose] public section
namespace CriticalCollapse.ExtOwnerB
open Set

/-- Graph node P:main-proposition-exterior-region#difference-preliminary-estimates,
analytic D1 step (P52-GAPS L193): a vanishing primitive of a linearly
vanishing derivative has the quadratic outgoing weight, including V=0. -/
theorem vanishing_primitive_linear {V A : ℝ} {f df : ℝ → ℝ}
    (hV : 0 ≤ V) (hA : 0 ≤ A)
    (hd : ∀ t ∈ Icc 0 V, HasDerivWithinAt f (df t) (Icc 0 V) t)
    (hz : f 0 = 0) (hb : ∀ t ∈ Icc 0 V, |df t| ≤ A*t) :
    |f V| ≤ A*V^2 := by
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun t ht => (hb t ht).trans (mul_le_mul_of_nonneg_left ht.2 hA))
    (convex_Icc 0 V) (show (0:ℝ) ∈ Icc 0 V from ⟨le_rfl,hV⟩)
    (show V ∈ Icc 0 V from ⟨hV,le_rfl⟩)
  simpa only [Real.norm_eq_abs,hz,sub_zero,abs_of_nonneg hV,pow_two,mul_assoc] using hm

/-- Graph node P:main-proposition-exterior-region#difference-preliminary-estimates,
analytic D1 step (P52-GAPS L190–194): derive every low radius-difference
bound from the actual frozen A1d jets and their zero bottom values.
All derivatives are within the closed source rectangle. -/
theorem difference_radius_from_a1 {a b T ε χ w η₁ : ℝ} {k : ℕ}
    {R : ℝ × ℝ → ℝ} (ha : a < b) (hT : 0 < T) (hε : 0 ≤ ε)
    (hR : ContDiffOn ℝ (k+1:ℕ) R (Icc a b ×ˢ Icc 0 T))
    (hz : ∀ u ∈ Icc a b, ∀ i ≤ k, ((partialV (Icc a b ×ˢ Icc 0 T))^[i] R) (u,0) = 0)
    (hA1 : ∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |((partialV (Icc a b ×ˢ Icc 0 T))^[i+1] R) (u,V)| ≤
        ε^χ*V*|u|^(((i:ℝ)+1)*w+1+η₁)) :
    ∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |((partialV (Icc a b ×ˢ Icc 0 T))^[i] R) (u,V)| ≤
        ε^χ*V^2*|u|^(((i:ℝ)+1)*w+1+η₁) := by
  intro u hu V hV i hi
  let D := Icc a b ×ˢ Icc 0 T
  have hD : UniqueDiffOn ℝ D := (uniqueDiffOn_Icc ha).prod (uniqueDiffOn_Icc hT)
  have hreg : ContDiffOn ℝ 1 ((partialV D)^[i] R) D :=
    Calc.contDiffOn_iterate_partialV hD i 1 (hR.of_le (by norm_cast; omega))
  have hd : ∀ t ∈ Icc 0 V, HasDerivWithinAt
      (fun v => ((partialV D)^[i] R) (u,v))
      (((partialV D)^[i+1] R) (u,t)) (Icc 0 V) t := by
    intro t ht
    have hh := Calc.hasDerivWithinAt_slice_partialV hu
      (hreg.differentiableOn one_ne_zero (u,t) ⟨hu,ht.1,ht.2.trans hV.2⟩)
    have he : partialV D ((partialV D)^[i] R) (u,t) = ((partialV D)^[i+1] R) (u,t) := by
      rw [Function.iterate_succ_apply']
    rw [he] at hh
    exact hh.mono (Icc_subset_Icc le_rfl hV.2)
  have hh := vanishing_primitive_linear hV.1
    (by positivity : 0 ≤ ε^χ*|u|^(((i:ℝ)+1)*w+1+η₁)) hd (hz u hu i (by omega))
    (fun t ht => by
      convert hA1 u hu t ⟨ht.1,ht.2.trans hV.2⟩ i hi using 1
      ring)
  convert hh using 1
  ring

end CriticalCollapse.ExtOwnerB

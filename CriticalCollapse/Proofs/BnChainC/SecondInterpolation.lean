module

public import CriticalCollapse.Proofs.BnChainC.LapseTransport
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.BnChainC
open Set

/-- Graph nodes BNC-08#steps-1-3 and BN-05f: a bounded first jet and bounded
third jet control the second jet on a fixed positive closed segment.
This fills the lower-order rows absent from the top-jet near-centre
statement without assuming second derivatives are uniformly bounded. -/
theorem bn05f_intermediate_jet {x h C A : ℝ} {y z w : ℝ → ℝ}
    (hh : 0 < h) (hA : 0 ≤ A)
    (hy : ∀ t ∈ Icc x (x+h), HasDerivWithinAt y (z t) (Icc x (x+h)) t)
    (hz : ∀ t ∈ Icc x (x+h), HasDerivWithinAt z (w t) (Icc x (x+h)) t)
    (hfirst : ∀ t ∈ Icc x (x+h), |y t| ≤ C)
    (hthird : ∀ t ∈ Icc x (x+h), |w t| ≤ A) :
    |z x| ≤ 2*C/h+A*h := by
  have hab : x < x+h := by linarith
  have hc : ContinuousOn y (Icc x (x+h)) := fun t ht => (hy t ht).continuousWithinAt
  have hd : ∀ t ∈ Ioo x (x+h), HasDerivAt y (z t) t := by
    intro t ht
    exact (hy t ⟨ht.1.le,ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  obtain ⟨t,ht,hslope⟩ := exists_hasDerivAt_eq_slope y z hab hc hd
  have hx : x ∈ Icc x (x+h) := ⟨le_rfl,hab.le⟩
  have hxh : x+h ∈ Icc x (x+h) := ⟨hab.le,le_rfl⟩
  have ht' : t ∈ Icc x (x+h) := ⟨ht.1.le,ht.2.le⟩
  have hzt : |z t| ≤ 2*C/h := by
    rw [hslope,show x+h-x=h by ring,abs_div,abs_of_pos hh]
    apply div_le_div_of_nonneg_right _ hh.le
    exact (abs_sub _ _).trans (by linarith [hfirst _ hx,hfirst _ hxh])
  have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hz
    (fun t ht => by simpa only [Real.norm_eq_abs] using hthird t ht)
    (convex_Icc x (x+h)) ht' hx
  simp only [Real.norm_eq_abs] at he
  have hdist : |x-t| ≤ h := by rw [abs_of_neg (by linarith [ht.1])]; linarith [ht.2]
  calc
    |z x| ≤ |z x-z t|+|z t| := by simpa using abs_add_le (z x-z t) (z t)
    _ ≤ A*|x-t|+2*C/h := add_le_add he hzt
    _ ≤ 2*C/h+A*h := by nlinarith

/-- Graph node BN-05f: apply the
intermediate-jet estimate to the actual frozen vertical derivatives,
including the left endpoint. No ambient extension is used. -/
theorem bn05f_vertical_intermediate_jet {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    {u v h C A : ℝ} (hD : UniqueDiffOn ℝ D) (hh : 0 < h) (hA : 0 ≤ A)
    (hf : ContDiffOn ℝ 3 f D)
    (hseg : MapsTo (fun t : ℝ => (u,t)) (Icc v (v+h)) D)
    (hfirst : ∀ t ∈ Icc v (v+h), |partialV D f (u,t)| ≤ C)
    (hthird : ∀ t ∈ Icc v (v+h), |partialV D (partialV D (partialV D f)) (u,t)| ≤ A) :
    |partialV D (partialV D f) (u,v)| ≤ 2*C/h+A*h := by
  have h1 := DoubleNull.contDiffOn_partialV (n := 2) hf hD
  have h2 := DoubleNull.contDiffOn_partialV (n := 1) h1 hD
  exact bn05f_intermediate_jet hh hA
    (fun t ht => bnc08_vertical_derivative (h1.differentiableOn (by norm_num) _ (hseg ht)) hseg)
    (fun t ht => bnc08_vertical_derivative (h2.differentiableOn one_ne_zero _ (hseg ht)) hseg)
    hfirst hthird

/-- Graph node BN-05f: the same
closed-segment estimate bounds the mixed second row from the first
outgoing row and the third mixed word. -/
theorem bn05f_mixed_intermediate_jet {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    {u v h C A : ℝ} (hD : UniqueDiffOn ℝ D) (hh : 0 < h) (hA : 0 ≤ A)
    (hf : ContDiffOn ℝ 3 f D)
    (hseg : MapsTo (fun t : ℝ => (u,t)) (Icc v (v+h)) D)
    (hfirst : ∀ t ∈ Icc v (v+h), |partialU D f (u,t)| ≤ C)
    (hthird : ∀ t ∈ Icc v (v+h), |partialV D (partialV D (partialU D f)) (u,t)| ≤ A) :
    |partialV D (partialU D f) (u,v)| ≤ 2*C/h+A*h := by
  have h1 := DoubleNull.contDiffOn_partialU (n := 2) hf hD
  have h2 := DoubleNull.contDiffOn_partialV (n := 1) h1 hD
  exact bn05f_intermediate_jet hh hA
    (fun t ht => bnc08_vertical_derivative (h1.differentiableOn (by norm_num) _ (hseg ht)) hseg)
    (fun t ht => bnc08_vertical_derivative (h2.differentiableOn one_ne_zero _ (hseg ht)) hseg)
    hfirst hthird

end CriticalCollapse.BnChainC

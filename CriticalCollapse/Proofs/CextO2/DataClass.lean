module

public import CriticalCollapse.Proofs.Fwd.Regularity

@[expose] public section

namespace CriticalCollapse.CextO2

open Set

/-- Graph node A:classicalContinuation#data-class, exponent reduction
: on [0,R], lowering alpha to beta
costs exactly R^(alpha-beta), uniformly in the datum. -/
theorem thirdHolder_reduceExponent {R α β K : ℝ} {d : ℝ → ℝ}
    (hR : 0 < R) (hβα : β ≤ α)
    (hHolder : ∀ x ∈ Icc 0 R, ∀ y ∈ Icc 0 R,
      |iteratedDerivWithin 3 d (Icc 0 R) x-iteratedDerivWithin 3 d (Icc 0 R) y| ≤ K*|x-y|^α) :
    ∀ x ∈ Icc 0 R, ∀ y ∈ Icc 0 R,
      |iteratedDerivWithin 3 d (Icc 0 R) x-iteratedDerivWithin 3 d (Icc 0 R) y| ≤
        (max K 0*R^(α-β))*|x-y|^β := by
  intro x hx y hy
  by_cases hxy : x = y
  · rw [hxy,sub_self,abs_zero]
    positivity
  have hδ : 0 < |x-y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
  have hδR : |x-y| ≤ R := abs_le.mpr ⟨by linarith [hx.1,hx.2,hy.1,hy.2],
    by linarith [hx.1,hx.2,hy.1,hy.2]⟩
  have he : |x-y|^α = |x-y|^(α-β)*|x-y|^β := by
    rw [← Real.rpow_add hδ]
    congr 1
    ring
  calc |iteratedDerivWithin 3 d (Icc 0 R) x-iteratedDerivWithin 3 d (Icc 0 R) y|
      ≤ K*|x-y|^α := hHolder x hx y hy
    _ ≤ max K 0*|x-y|^α :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hδ.le _)
    _ = (max K 0*|x-y|^(α-β))*|x-y|^β := by rw [he]; ring
    _ ≤ (max K 0*R^(α-β))*|x-y|^β := by
      gcongr

/-- Graph node A:classicalContinuation#data-class: the exact
amended quantitative embedding, at beta=min(alpha,3/4), for every alpha>1/2.
The numerical coefficient is one, the radius factor is retained, constants
precede the datum, and all derivatives are within the closed source interval. -/
theorem classicalContinuation_dataClass {R α K : ℝ} {d : ℝ → ℝ}
    (hR : 0 < R) (hα : 1/2 < α) (hd : ContDiffOn ℝ 3 d (Icc 0 R))
    (hHolder : ∀ x ∈ Icc 0 R, ∀ y ∈ Icc 0 R,
      |iteratedDerivWithin 3 d (Icc 0 R) x-iteratedDerivWithin 3 d (Icc 0 R) y| ≤ K*|x-y|^α) :
    let β := min α (3/4)
    1/2 < β ∧ β < 1 ∧ YClass.MemY3 β R d ∧
      YClass.y3Semi β R d ≤ max K 0*R^(α-β+1/2) := by
  dsimp only
  let β := min α (3/4)
  have hβ0 : 1/2 < β := lt_min hα (by norm_num)
  have hβ1 : β < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hβa : β ≤ α := min_le_left _ _
  have hEff : 0 ≤ max K 0*R^(α-β) := by positivity
  have hh := c3Fwd_y3Semi_bound_of_thirdHolder hR ⟨hβ0,hβ1⟩ hd
    (thirdHolder_reduceExponent hR hβa hHolder)
  rw [max_eq_left hEff] at hh
  refine ⟨hβ0,hβ1,hh.1,hh.2.trans (le_of_eq ?_)⟩
  rw [Real.rpow_add hR]
  ring

/-- Graph node A:classicalContinuation#data-class, low-exponent form
: for alpha<=3/4 the bound is exactly sqrt(R) max(K,0). -/
theorem classicalContinuation_dataClass_small {R α K : ℝ} {d : ℝ → ℝ}
    (hR : 0 < R) (hα : 1/2 < α) (hα1 : α ≤ 3/4) (hd : ContDiffOn ℝ 3 d (Icc 0 R))
    (hHolder : ∀ x ∈ Icc 0 R, ∀ y ∈ Icc 0 R,
      |iteratedDerivWithin 3 d (Icc 0 R) x-iteratedDerivWithin 3 d (Icc 0 R) y| ≤ K*|x-y|^α) :
    YClass.MemY3 α R d ∧ YClass.y3Semi α R d ≤ max K 0*R^(1/2:ℝ) := by
  have hh := classicalContinuation_dataClass hR hα hd hHolder
  simpa only [min_eq_left hα1,sub_self,zero_add] using hh.2.2

/-- Graph node A:classicalContinuation#data-class, high-exponent form
: for alpha>3/4 the bound is exactly max(K,0) R^(alpha-1/4). -/
theorem classicalContinuation_dataClass_large {R α K : ℝ} {d : ℝ → ℝ}
    (hR : 0 < R) (hα : 3/4 < α) (hd : ContDiffOn ℝ 3 d (Icc 0 R))
    (hHolder : ∀ x ∈ Icc 0 R, ∀ y ∈ Icc 0 R,
      |iteratedDerivWithin 3 d (Icc 0 R) x-iteratedDerivWithin 3 d (Icc 0 R) y| ≤ K*|x-y|^α) :
    YClass.MemY3 (3/4) R d ∧ YClass.y3Semi (3/4) R d ≤ max K 0*R^(α-1/4) := by
  have hh := classicalContinuation_dataClass hR (by linarith : 1/2 < α) hd hHolder
  simpa only [min_eq_right hα.le,show α-3/4+1/2=α-1/4 by ring] using hh.2.2

end CriticalCollapse.CextO2

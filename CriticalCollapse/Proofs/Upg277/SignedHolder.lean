module

public import CriticalCollapse.Proofs.Upg277.SingularHolder

@[expose] public section
namespace CriticalCollapse.Upg277
open Set

/-- Graph node H4-GLUE, passage through zero:
the one-sided Holder bounds glue with the sum of their constants. -/
theorem h4Glue_holder_across_zero {a b α Kneg Kpos : ℝ} {f : ℝ → ℝ}
    (ha : a ≤ 0) (hb : 0 ≤ b) (hα : 0 ≤ α) (hKneg : 0 ≤ Kneg) (hKpos : 0 ≤ Kpos)
    (hm : ∀ x ∈ Icc a 0, ∀ y ∈ Icc a 0, |f x-f y| ≤ Kneg*|x-y|^α)
    (hp : ∀ x ∈ Icc 0 b, ∀ y ∈ Icc 0 b, |f x-f y| ≤ Kpos*|x-y|^α) :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x-f y| ≤ (Kneg+Kpos)*|x-y|^α := by
  have hc (x y : ℝ) (hx : x ∈ Icc a 0) (hy : y ∈ Icc 0 b) :
      |f x-f y| ≤ (Kneg+Kpos)*|x-y|^α := by
    have hx0 : |x-0| ≤ |x-y| := by
      rw [sub_zero,abs_of_nonpos hx.2,abs_of_nonpos (by linarith [hx.2,hy.1] : x-y≤0)]
      linarith [hy.1]
    have hy0 : |0-y| ≤ |x-y| := by
      rw [abs_of_nonpos (by linarith [hy.1] : 0-y≤0),abs_of_nonpos (by linarith [hx.2,hy.1] : x-y≤0)]
      linarith [hx.2]
    calc |f x-f y| ≤ |f x-f 0|+|f 0-f y| := abs_sub_le _ _ _
      _ ≤ Kneg*|x-0|^α+Kpos*|0-y|^α := add_le_add (hm x hx 0 ⟨ha,le_rfl⟩) (hp 0 ⟨le_rfl,hb⟩ y hy)
      _ ≤ Kneg*|x-y|^α+Kpos*|x-y|^α := add_le_add
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hx0 hα) hKneg)
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hy0 hα) hKpos)
      _ = _ := by ring
  intro x hx y hy
  by_cases hx0 : x ≤ 0
  · by_cases hy0 : y ≤ 0
    · exact (hm x ⟨hx.1,hx0⟩ y ⟨hy.1,hy0⟩).trans
        (mul_le_mul_of_nonneg_right (by linarith : Kneg≤Kneg+Kpos) (Real.rpow_nonneg (abs_nonneg _) _))
    · exact hc x y ⟨hx.1,hx0⟩ ⟨(not_le.mp hy0).le,hy.2⟩
  · by_cases hy0 : y ≤ 0
    · simpa only [abs_sub_comm] using hc y x ⟨hy.1,hy0⟩ ⟨(not_le.mp hx0).le,hx.2⟩
    · exact (hp x ⟨(not_le.mp hx0).le,hx.2⟩ y ⟨(not_le.mp hy0).le,hy.2⟩).trans
        (mul_le_mul_of_nonneg_right (by linarith : Kpos≤Kneg+Kpos) (Real.rpow_nonneg (abs_nonneg _) _))

/-- Graph node H4-GLUE, the complete two-sided Holder consequence of
the source singular fourth-derivative bound.
No derivative at zero and no global differentiability are assumed. -/
theorem h4Glue_holder_signed {a b α C : ℝ} {f f' : ℝ → ℝ}
    (ha : a < 0) (hb : 0 < b) (hα : 0 < α) (hα1 : α ≤ 1) (hC : 0 ≤ C)
    (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Icc a b, t ≠ 0 → HasDerivWithinAt f (f' t) (Icc a b) t)
    (hbound : ∀ t ∈ Icc a b, t ≠ 0 → |f' t| ≤ C*(1+|t|^(α-1))) :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      |f x-f y| ≤ (C*((-a)^(1-α)+1/α)+C*(b^(1-α)+1/α))*|x-y|^α := by
  have hright : Icc 0 b ⊆ Icc a b := Icc_subset_Icc ha.le le_rfl
  have hp := h4Glue_holder_nonneg hb hα hα1 hC (hf.mono hright)
    (fun t ht => (hd t (hright ⟨ht.1.le,ht.2⟩) ht.1.ne').mono hright)
    (fun t ht => by simpa only [abs_of_pos ht.1] using hbound t (hright ⟨ht.1.le,ht.2⟩) ht.1.ne')
  have hmaps : MapsTo (fun t : ℝ => -t) (Icc 0 (-a)) (Icc a b) := by
    intro t ht
    constructor <;> linarith [ht.1,ht.2]
  have hcont : ContinuousOn (fun t => f (-t)) (Icc 0 (-a)) :=
    hf.comp continuous_neg.continuousOn hmaps
  have hneg := h4Glue_holder_nonneg (neg_pos.mpr ha) hα hα1 hC hcont
    (f' := fun t => -(f' (-t))) (fun t ht => by
      have hh := (hd (-t) (hmaps ⟨ht.1.le,ht.2⟩) (neg_ne_zero.mpr ht.1.ne')).comp t
        (hasDerivWithinAt_id t (Icc 0 (-a))).neg hmaps
      simpa only [Function.comp_def,mul_neg,mul_one] using hh)
    (fun t ht => by
      simpa only [abs_neg,abs_of_pos ht.1] using
        hbound (-t) (hmaps ⟨ht.1.le,ht.2⟩) (neg_ne_zero.mpr ht.1.ne'))
  apply h4Glue_holder_across_zero (Kneg := C*((-a)^(1-α)+1/α))
    (Kpos := C*(b^(1-α)+1/α)) ha.le hb.le hα.le
    (mul_nonneg hC (add_nonneg (Real.rpow_nonneg (neg_nonneg.mpr ha.le) _) (by positivity)))
    (by positivity) _ hp
  intro x hx y hy
  have h := hneg (-x) ⟨by linarith [hx.2],by linarith [hx.1]⟩
    (-y) ⟨by linarith [hy.2],by linarith [hy.1]⟩
  simpa only [neg_neg,neg_sub_neg,abs_sub_comm] using h

end CriticalCollapse.Upg277

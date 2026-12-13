module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.Upg277
open Set

/-- Graph node C3-UPG(iv), top sup interpolation (619–622): a fixed lower-jet sup and a tracked top Holder
seminorm give an affine top sup cap on a nontrivial closed interval.
This is the quantitative replacement for choosing a high jet cap by
compactness when binding the actual old triangle's edge data.
Only within-interval derivatives are assumed. -/
theorem c3Upg_top_sup_of_lower_and_holder {a b β K H : ℝ} {f f' : ℝ → ℝ}
    (hab : a < b) (hβ : 0 ≤ β) (hH : 0 ≤ H)
    (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t)
    (hb : ∀ t ∈ Icc a b, |f t| ≤ K)
    (hHolder : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f' x-f' y| ≤ H*|x-y|^β) :
    ∀ x ∈ Icc a b, |f' x| ≤ 2*K/(b-a)+H*(b-a)^β := by
  have hL : 0 < b-a := sub_pos.mpr hab
  obtain ⟨c,hc,heq⟩ := exists_hasDerivAt_eq_slope f f' hab hf
    (fun t ht => (hd t ⟨ht.1.le,ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
  have hcI : c ∈ Icc a b := ⟨hc.1.le,hc.2.le⟩
  have hfc : |f' c| ≤ 2*K/(b-a) := by
    rw [heq,abs_div,abs_of_pos hL]
    apply div_le_div_of_nonneg_right _ hL.le
    calc |f b-f a| ≤ |f b|+|f a| := abs_sub _ _
      _ ≤ K+K := add_le_add (hb b ⟨hab.le,le_rfl⟩) (hb a ⟨le_rfl,hab.le⟩)
      _ = 2*K := by ring
  intro x hx
  have hdist : |x-c| ≤ b-a := abs_le.mpr
    ⟨by linarith [hx.1,hc.2],by linarith [hx.2,hc.1]⟩
  have htop := (hHolder x hx c hcI).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hdist hβ) hH)
  calc |f' x| ≤ |f' c|+|f' x-f' c| := by
        simpa only [add_sub_cancel] using abs_add_le (f' c) (f' x-f' c)
    _ ≤ 2*K/(b-a)+H*(b-a)^β := add_le_add hfc htop

end CriticalCollapse.Upg277

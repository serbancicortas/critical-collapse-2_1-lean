module

public import CriticalCollapse.Proofs.Remainder.ChartWeights

@[expose] public section
namespace CriticalCollapse.Remainder
open Set

/-- EXT-BOOT and EXT-C1, EXTE-CLOSE §3.1: positive lapse
values differ by at most their larger value times the log difference.
This uses no smallness assumption on the log difference. -/
theorem positive_lapse_log_difference {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |b-a| ≤ max a b*|Real.log b-Real.log a| := by
  let I := Icc (min (Real.log a) (Real.log b)) (max (Real.log a) (Real.log b))
  have hd : ∀ z ∈ I, HasDerivWithinAt Real.exp (Real.exp z) I z :=
    fun z _ => (Real.hasDerivAt_exp z).hasDerivWithinAt
  have hbnd : ∀ z ∈ I, ‖Real.exp z‖ ≤ max a b := by
    intro z hz
    rw [Real.norm_eq_abs,Real.abs_exp]
    calc
      _ ≤ Real.exp (max (Real.log a) (Real.log b)) := Real.exp_le_exp.mpr hz.2
      _ = max a b := by rw [Real.exp_monotone.map_max,Real.exp_log ha,Real.exp_log hb]
  have H := (convex_Icc (min (Real.log a) (Real.log b)) (max (Real.log a) (Real.log b))).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd hbnd (show Real.log a ∈ I from ⟨min_le_left _ _,le_max_left _ _⟩)
    (show Real.log b ∈ I from ⟨min_le_right _ _,le_max_right _ _⟩)
  simpa only [Real.norm_eq_abs,Real.exp_log ha,Real.exp_log hb] using H

/-- EXT-BOOT and EXT-C1, EXTE-CLOSE §§3.1,3.6: the source
pointwise log-lapse estimate and the two lapse size bounds imply the
strong eta-loss lapse difference, uniformly in epsilon. -/
theorem exterior_lapse_from_log {x q η ε S D a b : ℝ}
    (hx : 0 < x) (hε : 0 ≤ ε) (hS : 0 ≤ S) (hD : 0 ≤ D)
    (ha : 0 < a) (hb : 0 < b) (hsa : a ≤ S*x^q) (hsb : b ≤ S*x^q)
    (hlog : |Real.log b-Real.log a| ≤ D*ε*x^(-η)) :
    |b-a| ≤ S*D*ε*x^(q-η) := by
  have hmax : max a b ≤ S*x^q := max_le hsa hsb
  have H := weighted_mul hx hS (mul_nonneg hD hε)
    (show |max a b| ≤ S*x^q by rw [abs_of_nonneg (le_max_left a b |>.trans' ha.le)]; exact hmax) hlog
  have hbase := positive_lapse_log_difference ha hb
  have hn : 0 ≤ max a b := ha.le.trans (le_max_left _ _)
  rw [abs_mul,abs_of_nonneg hn] at H
  exact hbase.trans (H.trans_eq (by congr 1 <;> ring))

end CriticalCollapse.Remainder

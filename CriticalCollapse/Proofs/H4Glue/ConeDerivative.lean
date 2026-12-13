module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.H4Glue
open Set Filter Topology

/-- Graph nodes H4-GLUE and H4-AREA (H4-CHECK L253–273): away
from zero the third full-cone jet has the fourth full-cone jet as its
within-domain derivative. The source one-sided C4 regularity suffices;
no compatibility premise for derivatives on the full cone is required. -/
theorem h4Glue_fourth_derivative {a b : ℝ} {f : ℝ → ℝ}
    (ha : a < 0) (hb : 0 < b)
    (hneg : ContDiffOn ℝ 4 f (Ico a 0))
    (hpos : ContDiffOn ℝ 4 f (Icc 0 b)) :
    ∀ x ∈ Icc a b, x ≠ 0 →
      HasDerivWithinAt (iteratedDerivWithin 3 f (Icc a b))
        (iteratedDerivWithin 4 f (Icc a b) x) (Icc a b) x := by
  intro x hx hx0
  have hJ : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc (ha.trans hb)
  have hf4 : ContDiffWithinAt ℝ 4 f (Icc a b) x := by
    by_cases hxneg : x < 0
    · apply (hneg x ⟨hx.1,hxneg⟩).congr_set
      filter_upwards [Iio_mem_nhds hxneg] with y hy
      apply propext
      exact ⟨fun h => ⟨h.1,hy.le.trans hb.le⟩,fun h => ⟨h.1,hy⟩⟩
    · have hxpos : 0 < x := lt_of_le_of_ne (le_of_not_gt hxneg) (Ne.symm hx0)
      apply (hpos x ⟨hxpos.le,hx.2⟩).congr_set
      filter_upwards [Ioi_mem_nhds hxpos] with y hy
      apply propext
      exact ⟨fun h => ⟨ha.le.trans h.1,h.2⟩,fun h => ⟨hy.le,h.2⟩⟩
  have hd := hf4.differentiableWithinAt_iteratedDerivWithin
    (by norm_num : (3:WithTop ℕ∞) < 4) (by simpa only [insert_eq_of_mem hx] using hJ)
  simpa only [iteratedDerivWithin_succ] using hd.hasDerivWithinAt

end CriticalCollapse.H4Glue

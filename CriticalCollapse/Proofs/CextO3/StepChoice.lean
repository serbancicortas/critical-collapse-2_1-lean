module

public import CriticalCollapse.Proofs.CextO3.Recurrence

@[expose] public section

namespace CriticalCollapse.CextO3

/-- Graph node GT-CT-PERS-L, fixed step choice from the positive
level-two thresholds. `δnear` packages the
centre estimate threshold and `δabs` the absorption threshold; both
are fixed from lower-order data before the fields and time. -/
theorem gtCtPersL_fixedStepChoice {a δnear δabs : ℝ}
    (ha : 0 < a) (hn : 0 < δnear) (hb : 0 < δabs) :
    ∃ ε : ℝ, 0 < ε ∧ 3*ε ≤ a ∧ 3*ε ≤ δnear ∧ 3*ε ≤ δabs := by
  refine ⟨min (a/6) (min (δnear/6) (δabs/6)),?_,?_,?_,?_⟩
  · exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  · have h := min_le_left (a/6) (min (δnear/6) (δabs/6))
    linarith
  · have h := (min_le_right (a/6) (min (δnear/6) (δabs/6))).trans
      (min_le_left (δnear/6) (δabs/6))
    linarith
  · have h := (min_le_right (a/6) (min (δnear/6) (δabs/6))).trans
      (min_le_right (δnear/6) (δabs/6))
    linarith

end CriticalCollapse.CextO3

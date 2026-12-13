module

public import CriticalCollapse.Proofs.Elem.BN01

@[expose] public section

namespace CriticalCollapse.Cond

open Set Elem

set_option autoImplicit false

/-- Exactly the scales at which the prescribed test coordinate lies strictly
between the two incoming endpoints. -/
theorem rrF1FA_testCoordinate_interior_iff {c eps uIn δ : ℝ}
    (hu : uIn < 0) (heps : 0 < eps) (hδ : 0 < δ) :
    -min |uIn| ((δ*eps)^(1/(c^2+1))) ∈ Ioo uIn (uEps eps) ↔
      δ*eps ∈ Ioo ((-uEps eps)^(c^2+1)) (|uIn|^(c^2+1)) := by
  let a := c^2+1
  let x := (δ*eps)^(1/a)
  have ha : 0 < a := by dsimp [a]; positivity
  have hx : 0 ≤ x := Real.rpow_nonneg (mul_nonneg hδ.le heps.le) _
  have hxa : x^a = δ*eps := by
    dsimp only [x]
    rw [one_div, Real.rpow_inv_rpow (mul_nonneg hδ.le heps.le) ha.ne']
  have ht : -uEps eps < x ↔ (-uEps eps)^a < δ*eps := by
    rw [← hxa]
    exact (Real.rpow_lt_rpow_iff (neg_nonneg.mpr (uEps_neg heps).le) hx ha).symm
  have hi : x < |uIn| ↔ δ*eps < |uIn|^a := by
    rw [← hxa]
    exact (Real.rpow_lt_rpow_iff hx (abs_nonneg _) ha).symm
  change -min |uIn| x ∈ Ioo uIn (uEps eps) ↔ δ*eps ∈ Ioo ((-uEps eps)^a) (|uIn|^a)
  constructor
  · rintro ⟨hLeft, hRight⟩
    have hMin : min |uIn| x < |uIn| := by simpa [abs_of_neg hu] using neg_lt_neg hLeft
    have hEnd : -uEps eps < min |uIn| x := by simpa using neg_lt_neg hRight
    exact ⟨ht.mp (hEnd.trans_le (min_le_right ..)),
      hi.mp ((min_lt_iff.mp hMin).resolve_left (lt_irrefl _))⟩
  · rintro ⟨hLow, hHigh⟩
    have hLeft := hi.mpr hHigh
    rw [min_eq_right hLeft.le]
    exact ⟨by simpa [abs_of_neg hu] using neg_lt_neg hLeft, by simpa using neg_lt_neg (ht.mpr hLow)⟩

/-- At fixed positive ε the prescribed test coordinate lies above the first
strip for arbitrarily small positive δ. -/
theorem rrF1FA_testCoordinateAbove {c eps uIn δ₀ : ℝ}
    (heps : 0 < eps) (hδ₀ : 0 < δ₀) :
    ∃ δ ∈ Ioo (0 : ℝ) δ₀, uEps eps < -min |uIn| ((δ*eps)^(1/(c^2+1))) := by
  let a := c^2+1
  have ha : 0 < a := by dsimp [a]; positivity
  have ht := uEps_neg heps
  let δ := min (δ₀/2) ((-uEps eps)^a/(2*eps))
  have hpow : 0 < (-uEps eps)^a := Real.rpow_pos_of_pos (neg_pos.mpr ht) _
  have hδ : 0 < δ := lt_min (half_pos hδ₀) (div_pos hpow (by positivity))
  refine ⟨δ, ⟨hδ, (min_le_left ..).trans_lt (half_lt_self hδ₀)⟩, ?_⟩
  have hSmall : δ*eps < (-uEps eps)^a := by
    have h := (le_div_iff₀ (show 0 < 2*eps by positivity)).mp
      (min_le_right (δ₀/2) ((-uEps eps)^a/(2*eps)))
    nlinarith only [h,hpow]
  have hRoot := Real.rpow_lt_rpow (mul_nonneg hδ.le heps.le) hSmall (one_div_pos.mpr ha)
  rw [← Real.rpow_mul (neg_nonneg.mpr ht.le), mul_one_div_cancel ha.ne', Real.rpow_one] at hRoot
  rw [← neg_neg (uEps eps)]
  exact neg_lt_neg ((min_le_right |uIn| ((δ*eps)^(1/a))).trans_lt hRoot)

end CriticalCollapse.Cond

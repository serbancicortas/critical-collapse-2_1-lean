module

public import CriticalCollapse.Proofs.DoubleNull.Diffeo

@[expose] public section

namespace CriticalCollapse.MiscBGB
open Set DoubleNull

/-- Paper L2565: the real-power V-epsilon coordinate is a smooth
increasing diffeomorphism on the negative axis, including nonintegral
n-epsilon. Its inverse and all first-strip chart regularity follow
from the literal power formulas. -/
theorem negative_power_chart {s : ℝ} (hs : 0 < s) :
    IsIncrDiffeoOn 3 (fun v : ℝ => -|v| ^ s)
      (fun V : ℝ => -|V| ^ (1 / s)) (Iio 0) (Iio 0) := by
  have hpos : ∀ t : ℝ, 0 < t → MapsTo (fun v : ℝ => -|v| ^ t) (Iio 0) (Iio 0) := by
    intro t ht v hv
    exact neg_neg_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr hv.ne) t)
  have hinv : ∀ t : ℝ, 0 < t → LeftInvOn (fun V : ℝ => -|V| ^ (1 / t))
      (fun v : ℝ => -|v| ^ t) (Iio 0) := by
    intro t ht v hv
    dsimp only
    rw [abs_neg, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg v) t),
      ← Real.rpow_mul (abs_nonneg v), mul_one_div_cancel ht.ne', Real.rpow_one,
      abs_of_neg hv, neg_neg]
  have hcd : ∀ t : ℝ, ContDiffOn ℝ 3 (fun v : ℝ => -|v| ^ t) (Iio 0) := by
    intro t
    have hh : ContDiffOn ℝ 3 (fun v : ℝ => -(-v) ^ t) (Iio 0) :=
      ((contDiffOn_id.neg).rpow_const_of_ne (fun v hv => (neg_pos.mpr hv).ne')).neg
    exact hh.congr (fun v hv => by rw [abs_of_neg hv])
  refine ⟨ordConnected_Iio, ordConnected_Iio,
    ⟨-1, by norm_num, -2, by norm_num, by norm_num⟩,
    hpos s hs, hpos (1 / s) (by positivity), hinv s hs, ?_, hcd s, hcd (1 / s), ?_⟩
  · intro v hv
    have hi := hinv (1 / s) (by positivity) hv
    simpa only [one_div_one_div] using hi
  · intro v hv w hw hvw
    apply neg_lt_neg
    exact Real.rpow_lt_rpow (abs_nonneg w)
      (by rw [abs_of_neg hv, abs_of_neg hw]; linarith) hs

end CriticalCollapse.MiscBGB

module

public import CriticalCollapse.Proofs.BpChainB.Constants

@[expose] public section
namespace CriticalCollapse.BpChainB

/-- BP-PERT-a#cone-inequalities, (F7),:
the power comparison used in the incoming-cone integral. -/
theorem bpPertA_cone_power {u t : ℝ} (htu : t ≤ u) (hu : u < 0) :
    |t| ^ (3 / 2 : ℝ) ≤ t ^ 2 * |u| ^ (-1 / 2 : ℝ) := by
  have ht : t < 0 := htu.trans_lt hu
  have habs : |u| ≤ |t| := by rw [abs_of_neg hu, abs_of_neg ht]; linarith
  have hpow := Real.rpow_le_rpow_of_nonpos (abs_pos.mpr hu.ne) habs (show (-1 / 2 : ℝ) ≤ 0 by norm_num)
  calc
    |t| ^ (3 / 2 : ℝ) = |t| ^ (2 : ℝ) * |t| ^ (-1 / 2 : ℝ) := by
      rw [← Real.rpow_add (abs_pos.mpr ht.ne)]
      norm_num
    _ ≤ |t| ^ (2 : ℝ) * |u| ^ (-1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by rw [Real.rpow_two, sq_abs]

/-- BP-PERT-a#cone-inequalities, (F8d),:
the pointwise consequence of F1 and |u|≤U. -/
theorem bpPertA_cone_F8d {u gamma b A U : ℝ} (hA : 0 ≤ A)
    (hU : |u| ≤ U) (hF1 : Real.exp (-b) * gamma ≤ 2 * A) :
    |u| * gamma ≤ 2 * A * U * Real.exp b := by
  have he : Real.exp (-b) * Real.exp b = 1 := by rw [← Real.exp_add]; simp
  calc
    |u| * gamma = (|u| * (Real.exp (-b) * gamma)) * Real.exp b := by
      calc
        _ = |u| * gamma * (Real.exp (-b) * Real.exp b) := by rw [he, mul_one]
        _ = _ := by ring
    _ ≤ (|u| * (2 * A)) * Real.exp b :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hF1 (abs_nonneg _)) (Real.exp_pos _).le
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right hU (show 0 ≤ 2 * A by positivity)
      have h' := mul_le_mul_of_nonneg_right h (Real.exp_pos b).le
      simpa only [mul_comm U (2 * A)] using h'

end CriticalCollapse.BpChainB

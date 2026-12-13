module

public import CriticalCollapse.Section4.UCurve

@[expose] public section

namespace CriticalCollapse.O2Chain

/-- Graph node O2-ID (RR-O2 §2, O2-ID2 and O2-ID3): the powers
of the actual perturbed matching endpoint give the four printed
prefactors for the two representations. This identity also holds at
a matching-boundary observation. -/
theorem o2Id_matchingPrefactors {c Λ v ε : ℝ}
    (hc : c ≠ 0) (hΛ : Λ < 0) (hv : v < 0) (hε : ε < 1) :
    let ce := (1 - ε) * c
    let z := |uCurve ce Λ v|
    let kε := ce ^ 2 * (ce ^ 2 + 2)
    let kbg := c ^ 2 * (ce ^ 2 + 2)
    let A := (4 : ℝ) ^ (2 * ce ^ 2 - 1 / 2) * (4 / |Λ|)
    let B := (4 : ℝ) ^ (-2 * ce ^ 2 - 1 / 2) * |Λ|
    z ^ kε = A * |v| ^ (ce ^ 2) ∧
    z ^ kbg = A ^ (1 / (1 - ε) ^ 2) * |v| ^ (c ^ 2) ∧
    z ^ (-kε) = B * |v| ^ (-(ce ^ 2)) ∧
    z ^ (-kbg) = B ^ (1 / (1 - ε) ^ 2) * |v| ^ (-(c ^ 2)) := by
  intro ce z kε kbg A B
  have hΛa := abs_pos.mpr hΛ.ne
  have hva := abs_pos.mpr hv.ne
  have h4 : (0 : ℝ) < 4 := by norm_num
  have he : (1 - ε) ≠ 0 := (sub_pos.mpr hε).ne'
  have hce : ce ≠ 0 := mul_ne_zero he hc
  have hk : 0 < kε := mul_pos (sq_pos_of_ne_zero hce) (by positivity)
  have hden : ce ^ 2 + alphaC ce = kε := by dsimp [alphaC, kε]; ring
  have hzpos : 0 < z := by
    dsimp only [z, uCurve]
    rw [abs_neg]
    exact abs_pos.mpr (mul_pos
      (mul_pos (Real.rpow_pos_of_pos h4 _) (Real.rpow_pos_of_pos hΛa _))
      (Real.rpow_pos_of_pos hva _)).ne'
  have hbase : z ^ kε = (4 : ℝ) ^ (2 * ce ^ 2 + 1 / 2) * |Λ|⁻¹ * |v| ^ (ce ^ 2) := by
    dsimp only [z, uCurve]
    rw [hden, abs_neg, abs_of_pos (by positivity), Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul h4.le,
      ← Real.rpow_mul hΛa.le, ← Real.rpow_mul hva.le]
    rw [div_mul_cancel₀ _ hk.ne', div_mul_cancel₀ _ hk.ne', div_mul_cancel₀ _ hk.ne',
      Real.rpow_neg_one]
    congr 2
    unfold zC
    field_simp [pow_ne_zero 2 hce]
    ring
  have hA : z ^ kε = A * |v| ^ (ce ^ 2) := by
    rw [hbase]
    dsimp only [A]
    rw [show 2 * ce ^ 2 + 1 / 2 = (2 * ce ^ 2 - 1 / 2) + 1 by ring,
      Real.rpow_add h4, Real.rpow_one]
    ring
  have hB : z ^ (-kε) = B * |v| ^ (-(ce ^ 2)) := by
    rw [Real.rpow_neg hzpos.le, hbase, mul_inv, mul_inv, inv_inv, ← Real.rpow_neg h4.le,
      ← Real.rpow_neg hva.le]
    dsimp only [B]
    rw [show -(2 * ce ^ 2 + 1 / 2) = -2 * ce ^ 2 - 1 / 2 by ring]
  let w := 1 / (1 - ε) ^ 2
  have hq : ce ^ 2 * w = c ^ 2 := by
    dsimp only [ce, w]
    field_simp [he]
  have hkbg : kε * w = kbg := by
    dsimp only [kε, kbg]
    rw [mul_right_comm, hq]
  have hA0 : 0 ≤ A := by dsimp only [A]; positivity
  have hB0 : 0 ≤ B := by dsimp only [B]; positivity
  refine ⟨hA, ?_, hB, ?_⟩
  · rw [← hkbg, Real.rpow_mul hzpos.le, hA, Real.mul_rpow hA0 (by positivity),
      ← Real.rpow_mul hva.le, hq]
  · rw [← hkbg, ← neg_mul, Real.rpow_mul hzpos.le, hB, Real.mul_rpow hB0 (by positivity),
      ← Real.rpow_mul hva.le, neg_mul, hq]

end CriticalCollapse.O2Chain

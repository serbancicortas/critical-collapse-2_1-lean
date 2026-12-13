module

public import CriticalCollapse.Proofs.CtxSmall.Levels

@[expose] public section

namespace CriticalCollapse.CtxSmall2

/-- Graph node CTX-L1: the precise source
width threshold makes the coefficient of the level-one norm at most
one half. Here `β = α - 1/2` in the source. -/
theorem ctxL1_threshold_coefficient {k δ β : ℝ} (hk : 0 < k)
    (hδ : 0 ≤ δ) (hβ : β < 1)
    (hwidth : δ ≤ (1500 * k ^ 5) ^ (-(1 / (1 - β)))) :
    750 * k ^ 5 * δ ^ (1 - β) ≤ 1 / 2 := by
  have hbase : 0 < 1500 * k ^ 5 := by positivity
  have hexp : 0 ≤ 1 - β := by linarith
  have hp := Real.rpow_le_rpow hδ hwidth hexp
  have heq : ((1500 * k ^ 5) ^ (-(1 / (1 - β)))) ^ (1 - β) =
      (1500 * k ^ 5)⁻¹ := by
    rw [← Real.rpow_mul hbase.le]
    have he : -(1 / (1 - β)) * (1 - β) = (-1 : ℝ) := by
      have hne : 1 - β ≠ 0 := by linarith
      field_simp [hne]
    rw [he, Real.rpow_neg_one]
  rw [heq] at hp
  have hmul := mul_le_mul_of_nonneg_left hp (show 0 ≤ 750 * k ^ 5 by positivity)
  have hcancel : (750 * k ^ 5) * (1500 * k ^ 5)⁻¹ = 1 / 2 := by
    field_simp
    ring
  nlinarith

/-- Graph node CTX-L1: the numerical absorption
after the representation and source estimates have yielded their displayed
`750 k⁵ δ^(1-β)` coefficient. This is a proof step, not an added premise
to the node. -/
theorem ctxL1_absorb {C Z ε : ℝ} (hZ : 0 ≤ Z)
    (hsmall : 750 * ε ≤ 1 / 2)
    (hestimate : Z ≤ C + 750 * ε * (1 + Z)) :
    Z ≤ 2 * C + 1 := by
  have hmul := mul_le_mul_of_nonneg_right hsmall hZ
  nlinarith

/-- Graph node CTX-L1: the `S[N]` bound follows
numerically from the `S1`, `S3a`, `DS` estimates and the source bound
`‖N‖_Z ≤ 8 k³(1+Z₁)`. -/
theorem ctxL1_sourceNorm_arithmetic {k δ β Z N₀ N𝒵 S : ℝ}
    (hk : 0 ≤ k) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hZ : 0 ≤ Z)
    (hN₀ : N₀ ≤ 2 * k ^ 3)
    (hN𝒵 : N𝒵 ≤ 8 * k ^ 3 * (1 + Z))
    (hS : S ≤ 2 * δ * N₀ + 9 * δ ^ (1 - β) * N𝒵) :
    S ≤ 80 * k ^ 3 * δ ^ (1 - β) * (1 + Z) := by
  have hδpow : δ ≤ δ ^ (1 - β) := by
    by_cases he : δ = 0
    · subst δ
      simp [Real.zero_rpow (ne_of_gt (show 0 < 1 - β by linarith))]
    · have hpos : 0 < δ := lt_of_le_of_ne hδ (Ne.symm he)
      have hh := Real.rpow_le_rpow_of_exponent_ge hpos hδ1 (show 1 - β ≤ 1 by linarith)
      simpa only [Real.rpow_one] using hh
  have hk3 : 0 ≤ k ^ 3 := pow_nonneg hk _
  have hp : 0 ≤ δ ^ (1 - β) := Real.rpow_nonneg hδ _
  have hfirst := mul_le_mul_of_nonneg_left hN₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hδ)
  have hsecond := mul_le_mul_of_nonneg_left hN𝒵 (mul_nonneg (by norm_num : (0:ℝ) ≤ 9) hp)
  have hthird := mul_le_mul_of_nonneg_left hδpow (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hk3)
  nlinarith [mul_nonneg hk3 (by linarith : 0 ≤ Z)]

/-- Graph node CTX-MT2: the final level-two
absorption once the source estimates give the displayed coefficient
`c_T2 δ^(1-β)`. The same calculation also applies to the level-one
iteration. -/
theorem ctxMt2_absorb {A S c ε : ℝ} (hS : 0 ≤ S)
    (hsmall : c * ε ≤ 1 / 2)
    (hestimate : S ≤ A + c * ε * (1 + S)) :
    S ≤ 2 * A + 1 := by
  have hmul := mul_le_mul_of_nonneg_right hsmall hS
  nlinarith

/-- Graph node CTX-MT2: the exact width
threshold for `c_T2` makes its final coefficient at most one half. -/
theorem ctxMt2_threshold_coefficient {c δ β : ℝ} (hc : 0 < c)
    (hδ : 0 ≤ δ) (hβ : β < 1)
    (hwidth : δ ≤ (2 * c) ^ (-(1 / (1 - β)))) :
    c * δ ^ (1 - β) ≤ 1 / 2 := by
  have hbase : 0 < 2 * c := by positivity
  have hexp : 0 ≤ 1 - β := by linarith
  have hp := Real.rpow_le_rpow hδ hwidth hexp
  have heq : ((2 * c) ^ (-(1 / (1 - β)))) ^ (1 - β) =
      (2 * c)⁻¹ := by
    rw [← Real.rpow_mul hbase.le]
    have he : -(1 / (1 - β)) * (1 - β) = (-1 : ℝ) := by
      have hne : 1 - β ≠ 0 := by linarith
      field_simp [hne]
    rw [he, Real.rpow_neg_one]
  rw [heq] at hp
  have hmul := mul_le_mul_of_nonneg_left hp hc.le
  have hcancel : c * (2 * c)⁻¹ = 1 / 2 := by
    field_simp
  nlinarith

/-- Graph node CTX-MT2: the numerical
absorption of the top-order supremum estimate, with the source's
`28 k³ δ ≤ 1` smallness. -/
theorem ctxMt2_sup_absorb {k δ κ T : ℝ} (hk : 1 ≤ k)
    (hκ : 0 ≤ κ) (hT : 0 ≤ T) (_hδ : 0 ≤ δ)
    (hsmall : 28 * k ^ 3 * δ ≤ 1)
    (hestimate : T ≤ κ + 8 * k ^ 4 + δ * (10 * k ^ 3 * T + 14 * k ^ 5)) :
    T ≤ 2 * κ + 30 * k ^ 5 := by
  have hk0 : 0 ≤ k := by linarith
  have hk4 : k ^ 4 ≤ k ^ 5 := pow_le_pow_right₀ hk (by norm_num)
  have hk2 : k ^ 2 ≤ k ^ 5 := pow_le_pow_right₀ hk (by norm_num)
  have hc : 10 * k ^ 3 * δ ≤ 5 / 14 := by nlinarith [hsmall]
  have hterm := mul_le_mul_of_nonneg_right hc hT
  have hsource := mul_le_mul_of_nonneg_left hsmall (sq_nonneg k)
  have hδ5 : 14 * k ^ 5 * δ ≤ k ^ 5 / 2 := by nlinarith
  nlinarith

end CriticalCollapse.CtxSmall2

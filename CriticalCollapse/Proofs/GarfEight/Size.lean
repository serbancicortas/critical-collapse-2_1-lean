module

public import CriticalCollapse.Proofs.GarfExact.Exact

@[expose] public section

namespace CriticalCollapse.GarfEight

open GarfExact

/-- GARF-CLOSE L306-L320: the scale X=|u|/|v| in the lapse size comparison. -/
noncomputable def scaleRatio (p : ℝ × ℝ) : ℝ := |p.1|/|p.2|

/-- GARF-CLOSE L306-L320: t=b/a is the dimensionless ratio in (0,1]. -/
noncomputable def rootRatio (p : ℝ × ℝ) : ℝ := b p/a p

/-- Graph node GARF-EIGHT (GARF-CLOSE L306-L320): exact lapse ratio and its
sharp constant bounds, valid without any restriction on the real parameter c. -/
theorem garfEight_lapseSize (c : ℝ) {p : ℝ × ℝ} (hp : p ∈ D0) :
    lapse c p / (scaleRatio p)^(c^2) =
      (((1+rootRatio p)^2/4):ℝ)^(2*c^2) ∧
    (4:ℝ)^(-2*c^2)*(scaleRatio p)^(c^2) ≤ lapse c p ∧
    lapse c p ≤ (scaleRatio p)^(c^2) ∧ 1 ≤ lapse c p := by
  obtain ⟨ha, hb, hau, hbv⟩ := garfExact_roots hp
  have hs := add_pos ha hb
  have hba : b p ≤ a p := by have := hp.1; nlinarith
  have hd : 0 < a p/b p := div_pos ha hb
  have he : 0 ≤ 2*c^2 := by positivity
  let s := (a p+b p)^2/(4*(a p)^2)
  have hspos : 0 < s := by dsimp [s]; positivity
  have hslo : (1:ℝ)/4 ≤ s := by
    dsimp [s]
    apply (le_div_iff₀ (by positivity)).2
    nlinarith [mul_pos ha hb, sq_nonneg (b p)]
  have hshi : s ≤ 1 := by
    dsimp [s]
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [mul_nonneg (sub_nonneg.2 hba) hs.le,
      mul_nonneg ha.le (sub_nonneg.2 hba)]
  have hbase : base p = (a p/b p)*s := by
    dsimp [base, s]
    field_simp [ha.ne', hb.ne']
  have hX : scaleRatio p = (a p/b p)^2 := by
    dsimp [scaleRatio]
    rw [abs_of_neg (lt_of_le_of_lt hp.1 hp.2), abs_of_neg hp.2, ← hau, ← hbv]
    ring
  have hXP : (scaleRatio p)^(c^2) = (a p/b p)^(2*c^2) := by
    rw [hX, ← Real.rpow_natCast (a p/b p) 2, ← Real.rpow_mul hd.le]
    norm_num
  have hQ : lapse c p = (scaleRatio p)^(c^2)*s^(2*c^2) := by
    rw [garfExact_lapse_power c hp, hbase, Real.mul_rpow hd.le hspos.le, hXP]
  have hXpos : 0 < (scaleRatio p)^(c^2) := by rw [hXP]; positivity
  have hslow : (4:ℝ)^(-2*c^2) ≤ s^(2*c^2) := by
    have hh := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1/4) hslo he
    have hhpow : (4:ℝ)^(-2*c^2) = ((1:ℝ)/4)^(2*c^2) := by
      rw [show -2*c^2 = -(2*c^2) by ring, Real.rpow_neg (by norm_num)]
      rw [one_div, Real.inv_rpow (by norm_num : (0:ℝ) ≤ 4)]
    exact hhpow ▸ hh
  have hshigh : s^(2*c^2) ≤ 1 := by
    simpa using Real.rpow_le_rpow hspos.le hshi he
  have hbase1 : 1 ≤ base p := by
    unfold base
    apply (le_div_iff₀ (by positivity)).2
    nlinarith [sq_nonneg (a p-b p)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hst : s = (1+rootRatio p)^2/4 := by
      dsimp [s, rootRatio]
      field_simp [ha.ne']
    rw [hQ, mul_div_cancel_left₀ _ hXpos.ne', hst]
  · rw [hQ]
    nlinarith [mul_le_mul_of_nonneg_left hslow hXpos.le]
  · rw [hQ]
    nlinarith [mul_le_mul_of_nonneg_left hshigh hXpos.le]
  · rw [garfExact_lapse_power c hp]
    simpa using Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1) hbase1 he

/-- Graph node GARF-EIGHT (GARF-CLOSE L314-L320): gamma has the stated size
ratio, uniformly in the point, with the explicit parameter dependent lower constant. -/
theorem garfEight_gammaSize (c : ℝ) {p : ℝ × ℝ} (hp : p ∈ D0) :
    2*(4:ℝ)^(-2*c^2) ≤ gamma c p/(scaleRatio p)^(c^2) ∧
    gamma c p/(scaleRatio p)^(c^2) ≤ 2 := by
  have hX : 0 < scaleRatio p := by
    unfold scaleRatio
    exact div_pos (abs_pos.2 (ne_of_lt (lt_of_le_of_lt hp.1 hp.2)))
      (abs_pos.2 (ne_of_lt hp.2))
  have hXP := Real.rpow_pos_of_pos hX (c^2)
  have h := garfEight_lapseSize c hp
  unfold gamma
  constructor
  · apply (le_div_iff₀ hXP).2
    nlinarith [h.2.1]
  · apply (div_le_iff₀ hXP).2
    nlinarith [h.2.2.1]

/-- Graph node GARF-EIGHT (GARF-CLOSE L314-L320): gamma/X^(c²) lies in
[1/8,2] simultaneously for all |c|≤1, with no dependence on the point. -/
theorem garfEight_gammaSize_uniform (c : ℝ) (hc : |c| ≤ 1)
    {p : ℝ × ℝ} (hp : p ∈ D0) :
    (1:ℝ)/8 ≤ gamma c p/(scaleRatio p)^(c^2) ∧
    gamma c p/(scaleRatio p)^(c^2) ≤ 2 := by
  have hc2 : c^2 ≤ 1 := by
    nlinarith [sq_abs c, abs_nonneg c,
      mul_nonneg (sub_nonneg.2 hc) (show 0 ≤ 1+|c| by positivity)]
  have he : (-2:ℝ) ≤ -2*c^2 := by linarith
  have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4) he
  have hval : (4:ℝ)^(-2:ℝ) = 1/16 := by norm_num
  rw [hval] at hpow
  have h := garfEight_gammaSize c hp
  exact ⟨by linarith [h.1], h.2⟩

end CriticalCollapse.GarfEight

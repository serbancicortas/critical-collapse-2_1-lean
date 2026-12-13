module

public import CriticalCollapse.Proofs.NonColl.Margins
public import CriticalCollapse.Proofs.RiiX2.RealMGeometry

@[expose] public section

namespace CriticalCollapse.NonColl

open Set RiiX2

/-- L1294-CLOSE §0: the real-m chart on the open negative v axis.
The endpoint v=0 is outside the source remark's continuation domain. -/
noncomputable def l94VChart (m v : ℝ) : ℝ := -|v| ^ (1 / (2 * m))

/-- Graph node L94-AUDIT (L1294-CLOSE §0 and §2): the forward real-power
chart is smooth on v<0, with no integrality assumption. -/
theorem l94Audit_chartSmooth (m : ℝ) :
    ContDiffOn ℝ ⊤ (l94VChart m) (Iio 0) := by
  have hneg : ContDiffOn ℝ ⊤ (fun v : ℝ => -v) (Iio 0) := contDiffOn_id.neg
  have hpow := (hneg.rpow_const_of_ne
    (p := 1 / (2 * m)) (fun v hv => neg_ne_zero.mpr (ne_of_lt hv))).neg
  apply hpow.congr
  intro v hv
  simp only [l94VChart, abs_of_neg hv]

/-- Graph node L94-AUDIT (L1294-CLOSE §0 and §2): the inverse chart
is smooth on V<0 for every real m; extension through V=0 is not asserted. -/
theorem l94Audit_inverseSmooth (m : ℝ) :
    ContDiffOn ℝ ⊤ (inverseVChart m) (Iio 0) := by
  have hneg : ContDiffOn ℝ ⊤ (fun V : ℝ => -V) (Iio 0) := contDiffOn_id.neg
  have hpow := (hneg.rpow_const_of_ne
    (p := 2 * m) (fun V hV => neg_ne_zero.mpr (ne_of_lt hV))).neg
  apply hpow.congr
  intro V hV
  simp only [inverseVChart, abs_of_neg hV]

/-- Graph node L94-AUDIT (L1294-CLOSE §0): both real-power charts map
the negative axis to itself and are mutual inverses whenever m>0. -/
theorem l94Audit_chartInverse {m : ℝ} (hm : 0 < m) :
    MapsTo (l94VChart m) (Iio 0) (Iio 0) ∧
    MapsTo (inverseVChart m) (Iio 0) (Iio 0) ∧
    (∀ v ∈ Iio (0 : ℝ), inverseVChart m (l94VChart m v) = v) ∧
    (∀ V ∈ Iio (0 : ℝ), l94VChart m (inverseVChart m V) = V) := by
  have hm0 : 2 * m ≠ 0 := ne_of_gt (mul_pos (by norm_num) hm)
  have hforward : ∀ v ∈ Iio (0 : ℝ), 0 < |v| ^ (1 / (2 * m)) :=
    fun v hv => Real.rpow_pos_of_pos (abs_pos.mpr (ne_of_lt hv)) _
  have hback : ∀ V ∈ Iio (0 : ℝ), 0 < |V| ^ (2 * m) :=
    fun V hV => Real.rpow_pos_of_pos (abs_pos.mpr (ne_of_lt hV)) _
  refine ⟨fun v hv => neg_neg_of_pos (hforward v hv),
    fun V hV => neg_neg_of_pos (hback V hV), ?_, ?_⟩
  · intro v hv
    simp only [inverseVChart, l94VChart, abs_neg, abs_of_pos (hforward v hv)]
    rw [← Real.rpow_mul (abs_nonneg v), one_div_mul_cancel hm0,
      Real.rpow_one, abs_of_neg hv, neg_neg]
  · intro V hV
    simp only [inverseVChart, l94VChart, abs_neg, abs_of_pos (hback V hV)]
    rw [← Real.rpow_mul (abs_nonneg V), mul_one_div_cancel hm0,
      Real.rpow_one, abs_of_neg hV, neg_neg]

/-- Graph node L94-AUDIT (L1294-CLOSE §0, I1–I4): the identities used
by the continuation computations hold for every real m≥2. -/
theorem l94Audit_realIdentities {m : ℝ} (hm : 2 ≤ m) :
    let t := 1 / (2 * m)
    2 * m * l94Q t = 2 * m - 1 ∧
    l94Beta t = (l94Q t + 2) / (2 * m) ∧
    l94Beta t * (4 * m - 1) = l94Alpha t + 2 * l94Q t + 2 ∧
    l94Beta t * (2 * m - 1) = l94Alpha t + l94Q t ∧
    l94Beta t * m = (l94Q t + 2) / 2 := by
  have hm0 : m ≠ 0 := by linarith
  dsimp [l94Q, l94Beta, l94Alpha]
  and_intros <;> field_simp <;> ring

end CriticalCollapse.NonColl

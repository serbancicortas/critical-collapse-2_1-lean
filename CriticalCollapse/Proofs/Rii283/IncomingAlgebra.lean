module

public import CriticalCollapse.Proofs.Rii283.Algebra

@[expose] public section

namespace CriticalCollapse.Rii283

/-- Graph node P:main-proposition-region-ii#scalar-approx-on-curve-C
(arXiv v1 L.1498–1500): transfer of the outgoing multiplicative error through the
curve chain rule. The conclusion remains valid when the incoming derivative vanishes. -/
lemma incoming_relative_error {fU gU fV gV k e M C t : ℝ}
    (hM : 0 ≤ M) (hC : 0 ≤ C) (ht : 0 ≤ t)
    (hU : gU = fU + k * (fV - gV)) (hV : gV = fV * (1 + e))
    (hk : |k * fV| ≤ M * |fU|) (he : |e| ≤ C * t) :
    ∃ eU : ℝ, |eU| ≤ (M * C) * t ∧ gU = fU * (1 + eU) := by
  by_cases hf : fU = 0
  · have hk0 : k * fV = 0 := by
      have ha : |k * fV| ≤ 0 := by simpa [hf] using hk
      exact abs_eq_zero.mp (le_antisymm ha (abs_nonneg _))
    refine ⟨0, by simpa only [abs_zero] using mul_nonneg (mul_nonneg hM hC) ht, ?_⟩
    rw [hU, hV, hf]
    have heq : k * (fV - fV * (1 + e)) = -(k * fV) * e := by ring
    rw [heq, hk0]
    ring
  · refine ⟨-(k * fV) * e / fU, ?_, ?_⟩
    · rw [abs_div, abs_mul, abs_neg]
      apply (div_le_iff₀ (abs_pos.mpr hf)).2
      have hh := mul_le_mul hk he (abs_nonneg e) (mul_nonneg hM (abs_nonneg fU))
      nlinarith [hh]
    · rw [hU, hV]
      field_simp
      ring

/-- Graph node P:main-proposition-region-ii#scalar-approx-on-curve-C
(arXiv v1 L.1498–1500): simultaneous coordinate smallness with a cutoff chosen before
all curve points. -/
lemma curve_smallness_cutoff {β A K : ℝ} (hβ : 0 < β) (hA : 0 < A) (hK : 0 < K) :
    ∃ U > 0, ∀ u : ℝ, -U ≤ u → u < 0 →
      |u| ≤ 1 ∧ A * |u| ^ β ≤ 1 / 8 ∧ K ^ (1 / 2 : ℝ) * |u| ^ β ≤ 1 / 2 := by
  let ε := min (1 / (8 * A)) (1 / (2 * K ^ (1 / 2 : ℝ)))
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  let U := min 1 (ε ^ (1 / β))
  refine ⟨U, lt_min (by norm_num) (Real.rpow_pos_of_pos hε _), ?_⟩
  intro u hu hu0
  have hXu : |u| ≤ U := by rw [abs_of_neg hu0]; linarith
  have hp : |u| ^ β ≤ ε := by
    have he : (ε ^ (1 / β)) ^ β = ε := by
      simpa only [one_div] using Real.rpow_inv_rpow hε.le hβ.ne'
    exact (Real.rpow_le_rpow (abs_nonneg u) (hXu.trans (min_le_right _ _)) hβ.le).trans_eq he
  refine ⟨hXu.trans (min_le_left _ _), ?_, ?_⟩
  · have hh := mul_le_mul_of_nonneg_left (hp.trans (min_le_left _ _)) hA.le
    have he : A * (1 / (8 * A)) = 1 / 8 := by field_simp
    linarith
  · have hh := mul_le_mul_of_nonneg_left (hp.trans (min_le_right _ _))
      (Real.rpow_pos_of_pos hK (1 / 2 : ℝ)).le
    have he : K ^ (1 / 2 : ℝ) * (1 / (2 * K ^ (1 / 2 : ℝ))) = 1 / 2 := by field_simp
    linarith

end CriticalCollapse.Rii283

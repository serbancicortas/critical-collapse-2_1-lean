module

public import Mathlib

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

/-- Graph nodes RII-C0B and P:main-proposition-region-ii#c0-estimates-II
(arXiv v1 L.1744–1745): both signs of the canonical c give the same exact chart
weight |v|^(c²)=|V|^(2n−1), with v=-|V|^(2n). -/
theorem canonical_chart_weight {n : ℕ} (hn : 1 ≤ n) {c V : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hV : V < 0) :
    |- |V| ^ (2 * n)| ^ (c ^ 2) = |V| ^ (2 * (n : ℝ) - 1) ∧
    |- |V| ^ (2 * n)| ^ (-c ^ 2) = (|V| ^ (2 * (n : ℝ) - 1))⁻¹ := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hY : 0 < |V| := abs_pos.mpr hV.ne
  have hnc : (2 * (n : ℝ)) * c ^ 2 = 2 * (n : ℝ) - 1 := by rw [hc]; field_simp
  have hpos := pow_pos hY (2 * n)
  constructor
  · rw [abs_neg, abs_of_pos hpos, ← Real.rpow_natCast, ← Real.rpow_mul hY.le]
    push_cast
    rw [hnc]
  · rw [abs_neg, abs_of_pos hpos, ← Real.rpow_natCast, ← Real.rpow_mul hY.le]
    push_cast
    rw [show (2 * (n : ℝ)) * (-c ^ 2) = -(2 * (n : ℝ) - 1) by nlinarith only [hnc],
      Real.rpow_neg hY.le]

/-- Graph nodes RII-C0B and P:main-proposition-region-ii#c0-estimates-II
(arXiv v1 L.1744–1745): the complete three non-radius C0 comparisons under the
source chart scaling, from the literal three preliminary comparisons. The
single output coefficient 2n C works simultaneously for all three estimates.
This analytic adapter does not assert continuous extension at V=0. -/
theorem c0_comparisons_chart {n : ℕ} (hn : 1 ≤ n) {c u V C Ω2 rv : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hV : V < 0)
    (hC : 0 < C)
    (hg : C⁻¹ * (|- |V| ^ (2 * n)| ^ (c ^ 2) * |u| ^ (-c ^ 2) + |u| ^ (2 : ℕ))⁻¹ ≤ Ω2 / rv ∧
      Ω2 / rv ≤ C * (|- |V| ^ (2 * n)| ^ (c ^ 2) * |u| ^ (-c ^ 2) + |u| ^ (2 : ℕ))⁻¹)
    (hr : C⁻¹ * (1 + |u| ^ (c ^ 2 + 2) * |- |V| ^ (2 * n)| ^ (-c ^ 2)) ≤ rv ∧
      rv ≤ C * (1 + |u| ^ (c ^ 2 + 2) * |- |V| ^ (2 * n)| ^ (-c ^ 2)))
    (hΩ : C⁻¹ * (|u| ^ (c ^ 2) * |- |V| ^ (2 * n)| ^ (-c ^ 2)) ≤ Ω2 ∧
      Ω2 ≤ C * (|u| ^ (c ^ 2) * |- |V| ^ (2 * n)| ^ (-c ^ 2))) :
    let J := 2 * (n : ℝ) * |V| ^ (2 * (n : ℝ) - 1)
    let C₀ := 2 * (n : ℝ) * C
    let W := (|u| ^ (2 : ℕ) + |V| ^ (2 * (n : ℝ) - 1) * |u| ^ (-c ^ 2))⁻¹
    0 < C₀ ∧
    (C₀⁻¹ * W ≤ (J * Ω2) / (J * rv) ∧ (J * Ω2) / (J * rv) ≤ C₀ * W) ∧
    (C₀⁻¹ * (|u| ^ (c ^ 2 + 2) + |V| ^ (2 * (n : ℝ) - 1)) ≤ J * rv ∧
      J * rv ≤ C₀ * (|u| ^ (c ^ 2 + 2) + |V| ^ (2 * (n : ℝ) - 1))) ∧
    (C₀⁻¹ * |u| ^ (c ^ 2) ≤ J * Ω2 ∧ J * Ω2 ≤ C₀ * |u| ^ (c ^ 2)) := by
  intro J C₀ W
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hN : 0 < 2 * (n : ℝ) := by positivity
  have hw : 0 < |V| ^ (2 * (n : ℝ) - 1) := Real.rpow_pos_of_pos (abs_pos.mpr hV.ne) _
  have hJ : 0 < J := mul_pos hN hw
  have hC₀ : 0 < C₀ := mul_pos hN hC
  have hCC : C ≤ C₀ := by dsimp [C₀]; nlinarith
  have hCi : C₀⁻¹ ≤ C⁻¹ := inv_anti₀ hC hCC
  have hCiN : C₀⁻¹ ≤ (2 * (n : ℝ)) * C⁻¹ :=
    hCi.trans (by nlinarith [inv_pos.mpr hC])
  obtain ⟨hwpos, hwneg⟩ := canonical_chart_weight hn hc hV
  rw [hwpos] at hg
  rw [hwneg] at hr hΩ
  have heq : (J * Ω2) / (J * rv) = Ω2 / rv := by exact mul_div_mul_left _ _ hJ.ne'
  have hscaleR : J * (1 + |u| ^ (c ^ 2 + 2) * (|V| ^ (2 * (n : ℝ) - 1))⁻¹) =
      (2 * (n : ℝ)) * (|u| ^ (c ^ 2 + 2) + |V| ^ (2 * (n : ℝ) - 1)) := by
    dsimp [J]
    field_simp [hw.ne']
    ring
  have hscaleΩ : J * (|u| ^ (c ^ 2) * (|V| ^ (2 * (n : ℝ) - 1))⁻¹) =
      (2 * (n : ℝ)) * |u| ^ (c ^ 2) := by dsimp [J]; field_simp [hw.ne']
  have hRlo := mul_le_mul_of_nonneg_left hr.1 hJ.le
  have hRhi := mul_le_mul_of_nonneg_left hr.2 hJ.le
  have hΩlo := mul_le_mul_of_nonneg_left hΩ.1 hJ.le
  have hΩhi := mul_le_mul_of_nonneg_left hΩ.2 hJ.le
  rw [mul_left_comm J C⁻¹, hscaleR] at hRlo
  rw [mul_left_comm J C, hscaleR] at hRhi
  rw [mul_left_comm J C⁻¹, hscaleΩ] at hΩlo
  rw [mul_left_comm J C, hscaleΩ] at hΩhi
  refine ⟨hC₀, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [heq]
    exact (mul_le_mul_of_nonneg_right hCi (by positivity)).trans
      (by simpa only [add_comm, W] using hg.1)
  · rw [heq]
    have hgammaUpper : Ω2 / rv ≤ C * W := by simpa only [add_comm, W] using hg.2
    exact hgammaUpper.trans (mul_le_mul_of_nonneg_right hCC (by positivity))
  · exact (mul_le_mul_of_nonneg_right hCiN (by positivity)).trans (by nlinarith only [hRlo])
  · dsimp [C₀]
    nlinarith only [hRhi]
  · exact (mul_le_mul_of_nonneg_right hCiN (by positivity)).trans (by nlinarith only [hΩlo])
  · dsimp [C₀]
    nlinarith only [hΩhi]

end CriticalCollapse.RiiOwnerB

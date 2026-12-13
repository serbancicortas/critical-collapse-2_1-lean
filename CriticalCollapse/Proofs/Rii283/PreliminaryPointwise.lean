module

public import CriticalCollapse.Proofs.Rii283.PreliminaryFactors

@[expose] public section

namespace CriticalCollapse.Rii283

/-- Graph node P:main-proposition-region-ii#preliminary-bounds-II
(arXiv v1 L.1604–1606): pointwise algebra of the A3–A4 bootstrap perturbations,
including positivity needed to recover the lapse from its quotient definition. -/
lemma preliminaryBoundsII_perturbation {S Z z a b k s e ga Ω d : ℝ}
    (hS : 0 < S) (hZ : 0 ≤ Z) (hz : 0 ≤ z) (ha : 0 < a) (hb : 0 < b) (hk : 0 < k)
    (he : |e| ≤ 1 / 2) (hga : ga = (a * S + b * Z)⁻¹ * (1 + e))
    (hsG : s ≤ 1 / (4 * max a b)) (hsD : s ≤ min (1 / 2) k / 2)
    (hA3 : |Ω / d - ga| ≤ s * (S + Z)⁻¹)
    (hA4 : |d - (1 / 2 + k * z)| ≤ s * (1 + z)) :
    (1 / (4 * max a b) * (S + Z)⁻¹ ≤ Ω / d ∧
      Ω / d ≤ (3 / (2 * min a b) + s) * (S + Z)⁻¹) ∧
    (min (1 / 2) k / 2 * (1 + z) ≤ d ∧
      d ≤ (max (1 / 2) k + s) * (1 + z)) ∧
    0 < d ∧ Ω = (Ω / d) * d := by
  have hW : 0 < (S + Z)⁻¹ := by positivity
  have hT : 0 < 1 + z := by positivity
  have hM : 0 < max a b := lt_max_of_lt_left ha
  have hm : 0 < min a b := lt_min ha hb
  have hmd : 0 < min (1 / 2 : ℝ) k := lt_min (by norm_num) hk
  have hgA := reciprocal_model_comparison hS hZ ha hb he
  rw [← hga] at hgA
  have hg := comparison_of_perturbation hW.le hgA.1 hgA.2 hA3
  have hdA := outgoing_radius_model_comparison hz hk
  have hd := comparison_of_perturbation hT.le hdA.1 hdA.2 hA4
  have hhalf : 1 / (2 * max a b) = 2 * (1 / (4 * max a b)) := by ring
  have hgl : 1 / (4 * max a b) * (S + Z)⁻¹ ≤ Ω / d := by
    have hh := mul_le_mul_of_nonneg_right hsG hW.le
    rw [hhalf] at hg
    nlinarith only [hg.1, hh]
  have hdl : min (1 / 2) k / 2 * (1 + z) ≤ d := by
    have hh := mul_le_mul_of_nonneg_right hsD hT.le
    nlinarith only [hd.1, hh]
  have hd0 : 0 < d := (mul_pos (half_pos hmd) hT).trans_le hdl
  exact ⟨⟨hgl, hg.2⟩, ⟨hdl, hd.2⟩, hd0, (div_mul_cancel₀ _ hd0.ne').symm⟩

/-- Graph node P:main-proposition-region-ii#preliminary-bounds-II
(arXiv v1 L.1606): multiplication of the positive comparison intervals for `γ` and `∂v r`. -/
lemma preliminaryBoundsII_lapse_comparison {W T P gl gh dl dh γ d Ω : ℝ}
    (hW : 0 < W) (hT : 0 < T) (hgl : 0 < gl) (hdl : 0 < dl)
    (hprod : W * T = P) (hΩ : Ω = γ * d)
    (hg : gl * W ≤ γ ∧ γ ≤ gh * W) (hd : dl * T ≤ d ∧ d ≤ dh * T) :
    gl * dl * P ≤ Ω ∧ Ω ≤ gh * dh * P := by
  have hd0 : 0 < d := (mul_pos hdl hT).trans_le hd.1
  have hg0 : 0 < γ := (mul_pos hgl hW).trans_le hg.1
  have hup : 0 ≤ gh * W := hg0.le.trans hg.2
  constructor
  · rw [hΩ]
    calc
      _ = (gl * W) * (dl * T) := by rw [← hprod]; ring
      _ ≤ _ := mul_le_mul hg.1 hd.1 (mul_pos hdl hT).le hg0.le
  · rw [hΩ]
    calc
      _ ≤ (gh * W) * (dh * T) := mul_le_mul hg.2 hd.2 hd0.le hup
      _ = _ := by rw [← hprod]; ring

end CriticalCollapse.Rii283

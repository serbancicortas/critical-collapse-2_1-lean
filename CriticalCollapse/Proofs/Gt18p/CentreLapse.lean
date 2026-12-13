module

public import CriticalCollapse.Proofs.Gt18p.DifferenceEquations

@[expose] public section

namespace CriticalCollapse
namespace Gt18p

open Set DoubleNull

/-- Graph node GT-18p#delta-geometry-log-estimates:
the centre log-lapse difference is controlled by the outgoing radius difference.
The positive lower slopes and all coefficient bounds are derived from the two
regular-centre solutions on the compact diagonal. -/
theorem gt18p_centre_lapse_estimate {Λ d : ℝ} (hd : 0 < d)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (h₁ : IsDoubleNullSolution 2 Λ (CentreExt.centreTriangle 0 d) Ω₁ r₁ φ₁)
    (h₂ : IsDoubleNullSolution 2 Λ (CentreExt.centreTriangle 0 d) Ω₂ r₂ φ₂)
    (hRC₁ : BPIds2.RegularCentre Λ (CentreExt.centreTriangle 0 d) Ω₁ r₁ φ₁)
    (hRC₂ : BPIds2.RegularCentre Λ (CentreExt.centreTriangle 0 d) Ω₂ r₂ φ₂) :
    ∃ C ≥ 0, ∀ t ∈ Icc 0 d,
      |Real.log (Ω₁ (t, t)) - Real.log (Ω₂ (t, t))| ≤
        C * |partialV (CentreExt.centreTriangle 0 d) (delta r₁ r₂) (t, t)| := by
  let D := CentreExt.centreTriangle 0 d
  let a₁ := fun t => partialV D r₁ (t, t)
  let a₂ := fun t => partialV D r₂ (t, t)
  have hm : MapsTo (fun t : ℝ => (t, t)) (Icc 0 d) D := fun t ht => ⟨ht.1, le_rfl, ht.2⟩
  have hr₁ : ContDiffOn ℝ 2 r₁ D := h₁.2.2.2.1.of_le (by norm_num)
  have hr₂ : ContDiffOn ℝ 2 r₂ D := h₂.2.2.2.1.of_le (by norm_num)
  have hc₁ : ContinuousOn a₁ (Icc 0 d) :=
    (contDiffOn_partialV (n := 1) hr₁ h₁.2.1).continuousOn.comp
      (continuous_id.prodMk continuous_id).continuousOn hm
  have hc₂ : ContinuousOn a₂ (Icc 0 d) :=
    (contDiffOn_partialV (n := 1) hr₂ h₂.2.1).continuousOn.comp
      (continuous_id.prodMk continuous_id).continuousOn hm
  have hp₁ : ∀ t ∈ Icc 0 d, 0 < a₁ t := fun t ht =>
    (BPIds2.gt04_centre_firstOrder hRC₁ (hm ht)).2.1
  have hp₂ : ∀ t ∈ Icc 0 d, 0 < a₂ t := fun t ht =>
    (BPIds2.gt04_centre_firstOrder hRC₂ (hm ht)).2.1
  have hne : (Icc (0 : ℝ) d).Nonempty := ⟨0, le_rfl, hd.le⟩
  obtain ⟨t₁, ht₁, hmin₁⟩ := isCompact_Icc.exists_isMinOn hne hc₁
  obtain ⟨t₂, ht₂, hmin₂⟩ := isCompact_Icc.exists_isMinOn hne hc₂
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.bddAbove_image hc₁
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.bddAbove_image hc₂
  let m := min (a₁ t₁) (a₂ t₂)
  let M := max M₁ M₂
  have hmpos : 0 < m := lt_min (hp₁ t₁ ht₁) (hp₂ t₂ ht₂)
  have ha₁ : ∀ t ∈ Icc 0 d, a₁ t ∈ Icc m M := by
    intro t ht
    exact ⟨(min_le_left _ _).trans (hmin₁ ht), (hM₁ ⟨t, ht, rfl⟩).trans (le_max_left _ _)⟩
  have ha₂ : ∀ t ∈ Icc 0 d, a₂ t ∈ Icc m M := by
    intro t ht
    exact ⟨(min_le_right _ _).trans (hmin₂ ht), (hM₂ ⟨t, ht, rfl⟩).trans (le_max_right _ _)⟩
  have hF : ContDiffOn ℝ 1 (fun x : ℝ => Real.log (4 * x ^ 2)) (Icc m M) := by
    apply (contDiffOn_const.mul (contDiffOn_id.pow 2)).log
    intro x hx
    have hxpos : 0 < x := hmpos.trans_le hx.1
    exact ne_of_gt (mul_pos (by norm_num) (sq_pos_of_pos hxpos))
  obtain ⟨K, hK⟩ := hF.exists_lipschitzOnWith one_ne_zero (convex_Icc m M) isCompact_Icc
  refine ⟨K, K.coe_nonneg, ?_⟩
  intro t ht
  have hLip := (lipschitzOnWith_iff_norm_sub_le.mp hK) (ha₁ t ht) (ha₂ t ht)
  have hΩ₁ := (BPIds2.gt04_centre_firstOrder hRC₁ (hm ht)).2.2.1
  have hΩ₂ := (BPIds2.gt04_centre_firstOrder hRC₂ (hm ht)).2.2.1
  have hdv : partialV D (delta r₁ r₂) (t, t) = a₁ t - a₂ t :=
    partialV_sub (h₁.2.1 _ (hm ht)) (hr₁.differentiableOn (by norm_num) _ (hm ht))
      (hr₂.differentiableOn (by norm_num) _ (hm ht))
  rw [hΩ₁, hΩ₂, hdv]
  exact hLip

end Gt18p
end CriticalCollapse

module

public import CriticalCollapse.Proofs.Gt18p.Restriction

@[expose] public section

namespace CriticalCollapse
namespace Gt18p

open Set DoubleNull

/-- Graph node GT-18p#delta-geometry-log-estimates:
the positive radius-to-gap lower bound can be fixed on an ambient triangle before
choosing any smaller triangle. -/
theorem gt18p_radius_lower_uniform {Λ d : ℝ} (hd : 0 < d)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (H : CentreComparison Λ d Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    ∃ c > 0, ∀ a, 0 < a → a ≤ d → ∀ p ∈ CentreExt.centreTriangle 0 a,
      c * (p.2 - p.1) ≤ r₁ p := by
  obtain ⟨c, hc, hbound⟩ := gt18p_radius_lower hd H.left H.regular_left H.radius_left_positive
  exact ⟨c, hc, fun a _ had p hp => hbound p ⟨hp.1, hp.2.1, hp.2.2.trans had⟩⟩

/-- Graph node GT-18p#delta-geometry-log-estimates:
the normalized-radius constant is fixed from the ambient solutions before restricting
the width; the supremum and derivatives are those of the smaller triangle. -/
theorem gt18p_normalized_radius_uniform {Λ d : ℝ} (hd : 0 < d)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (H : CentreComparison Λ d Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    ∃ C ≥ 0, ∀ a, 0 < a → a ≤ d → ∀ s ∈ Icc 0 a, ∀ p ∈ pastTriangle s a,
      |delta r₁ r₂ p| / r₁ p ≤ C * radiusDerivativeMax (CentreExt.centreTriangle 0 a) r₁ r₂ s a := by
  obtain ⟨c, hc, hambient⟩ := gt18p_radius_lower hd H.left H.regular_left H.radius_left_positive
  refine ⟨c⁻¹, inv_nonneg.mpr hc.le, ?_⟩
  intro a ha had
  let D := CentreExt.centreTriangle 0 a
  have h := H.restrict ha had
  have hlower : ∀ p ∈ D, c * (p.2 - p.1) ≤ r₁ p := by
    intro p hp
    exact hambient p ⟨hp.1, hp.2.1, hp.2.2.trans had⟩
  have hr₁ : ContDiffOn ℝ 2 r₁ D := h.left.2.2.2.1.of_le (by norm_num)
  have hr₂ : ContDiffOn ℝ 2 r₂ D := h.right.2.2.2.1.of_le (by norm_num)
  have hrv := (contDiffOn_partialV (n := 1) (hr₁.sub hr₂) h.left.2.1).continuousOn
  intro s hs p hp
  let M := radiusDerivativeMax D r₁ r₂ s a
  have hMb : BddAbove ((fun q => |partialV D (delta r₁ r₂) q|) '' pastTriangle s a) :=
    (isCompact_pastTriangle s a).bddAbove_image (hrv.abs.mono (pastTriangle_subset s a))
  have hMn : 0 ≤ M := by
    have h0 : ((0 : ℝ), (0 : ℝ)) ∈ pastTriangle s a := ⟨le_rfl, hs.1, le_rfl, ha.le⟩
    exact (abs_nonneg _).trans (le_csSup hMb ⟨(0, 0), h0, rfl⟩)
  have hpD := pastTriangle_subset s a hp
  have hdiag : (p.1, p.1) ∈ D := ⟨hp.1, le_rfl, hp.2.2.1.trans hp.2.2.2⟩
  have hz : delta r₁ r₂ (p.1, p.1) = 0 := by
    simp [delta, h.regular_left.radiusZero p.1 hdiag, h.regular_right.radiusZero p.1 hdiag]
  have hrec := gt18p_diagonal_reconstruction h.left.2.1 (hr₁.of_le (by norm_num))
    (hr₂.of_le (by norm_num)) hpD
  rw [hz, zero_add] at hrec
  have hn := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := p.1) (b := p.2) (C := M)
    (f := fun x => partialV D (delta r₁ r₂) (p.1, x)) (by
      intro x hx
      rw [uIoc_of_le hp.2.2.1] at hx
      have hq : (p.1, x) ∈ pastTriangle s a := ⟨hp.1, hp.2.1, hx.1.le, hx.2.trans hp.2.2.2⟩
      exact le_csSup hMb ⟨(p.1, x), hq, rfl⟩)
  have hrad : |delta r₁ r₂ p| ≤ M * (p.2 - p.1) := by
    rw [hrec]
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hp.2.2.1)] using hn
  by_cases he : p.1 = p.2
  · have hpdiag : p = (p.1, p.1) := by ext <;> simp [he]
    rw [hpdiag, hz]
    simp only [abs_zero, zero_div]
    exact mul_nonneg (inv_nonneg.mpr hc.le) hMn
  · have hrpos := h.radius_left_positive p hpD (lt_of_le_of_ne hp.2.2.1 he)
    apply (div_le_iff₀ hrpos).2
    have hi := mul_le_mul_of_nonneg_left (hlower p hpD) (div_nonneg hMn hc.le)
    have heq : (M / c) * (c * (p.2 - p.1)) = M * (p.2 - p.1) := by field_simp
    rw [heq] at hi
    calc
      _ ≤ M * (p.2 - p.1) := hrad
      _ ≤ (M / c) * r₁ p := hi
      _ = _ := by ring

/-- Graph node GT-18p#delta-geometry-log-estimates:
the centre lapse constant is chosen on the ambient triangle before restricting the width. -/
theorem gt18p_centre_lapse_uniform {Λ d : ℝ} (hd : 0 < d)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (H : CentreComparison Λ d Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    ∃ C ≥ 0, ∀ a, 0 < a → a ≤ d → ∀ t ∈ Icc 0 a,
      |Real.log (Ω₁ (t, t)) - Real.log (Ω₂ (t, t))| ≤
        C * |partialV (CentreExt.centreTriangle 0 a) (delta r₁ r₂) (t, t)| := by
  obtain ⟨C, hC, hbound⟩ := gt18p_centre_lapse_estimate hd H.left H.right H.regular_left H.regular_right
  refine ⟨C, hC, ?_⟩
  intro a ha had t ht
  have hsub : CentreExt.centreTriangle 0 a ⊆ CentreExt.centreTriangle 0 d := by
    intro p hp
    exact ⟨hp.1, hp.2.1, hp.2.2.trans had⟩
  have hp : (t, t) ∈ CentreExt.centreTriangle 0 a := ⟨ht.1, le_rfl, ht.2⟩
  have hr : ContDiffOn ℝ 2 (delta r₁ r₂) (CentreExt.centreTriangle 0 d) :=
    (H.left.2.2.2.1.of_le (by norm_num)).sub (H.right.2.2.2.1.of_le (by norm_num))
  rw [Model2.partialV_subset hsub (CentreExt.uniqueDiffOn_centreTriangle ha) hp
    (hr.differentiableOn (by norm_num) _ (hsub hp))]
  exact hbound t ⟨ht.1, ht.2.trans had⟩

/-- Graph node GT-18p#delta-geometry-log-estimates:
the log-lapse forcing coefficient is fixed on an ambient triangle before restricting its width. -/
theorem gt18p_lapse_source_sq_uniform {Λ d : ℝ}
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (H : CentreComparison Λ d Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    ∃ Q ≥ 0, ∀ a, 0 < a → a ≤ d → ∀ p ∈ CentreExt.centreTriangle 0 a,
      lapseSource (CentreExt.centreTriangle 0 a) Λ Ω₁ Ω₂ φ₁ φ₂ p ^ 2 ≤
        Q * (partialU (CentreExt.centreTriangle 0 a) (delta φ₁ φ₂) p ^ 2 +
          partialV (CentreExt.centreTriangle 0 a) (delta φ₁ φ₂) p ^ 2 +
          (Real.log (Ω₁ p) - Real.log (Ω₂ p)) ^ 2) := by
  obtain ⟨Q, hQ, hforce⟩ := gt18p_lapse_source_sq_bound H.left H.right
  refine ⟨Q, hQ, ?_⟩
  intro a ha had p hp
  have hsub : CentreExt.centreTriangle 0 a ⊆ CentreExt.centreTriangle 0 d := by
    intro q hq
    exact ⟨hq.1, hq.2.1, hq.2.2.trans had⟩
  have hQu := CentreExt.uniqueDiffOn_centreTriangle ha
  have hψ : ContDiffOn ℝ 2 (delta φ₁ φ₂) (CentreExt.centreTriangle 0 d) :=
    H.left.2.2.2.2.1.sub H.right.2.2.2.2.1
  have hdu := Model2.partialU_subset hsub hQu hp (hψ.differentiableOn (by norm_num) p (hsub hp))
  have hdv := Model2.partialV_subset hsub hQu hp (hψ.differentiableOn (by norm_num) p (hsub hp))
  have hv₁ := Model2.partialV_subset hsub hQu hp (H.left.2.2.2.2.1.differentiableOn (by norm_num) p (hsub hp))
  have hu₂ := Model2.partialU_subset hsub hQu hp (H.right.2.2.2.2.1.differentiableOn (by norm_num) p (hsub hp))
  have he : lapseSource (CentreExt.centreTriangle 0 a) Λ Ω₁ Ω₂ φ₁ φ₂ p =
      lapseSource (CentreExt.centreTriangle 0 d) Λ Ω₁ Ω₂ φ₁ φ₂ p := by
    unfold lapseSource
    rw [hdu, hdv, hv₁, hu₂]
  rw [he, hdu, hdv]
  exact hforce p (hsub hp)

/-- Graph node GT-18p#delta-geometry-log-estimates:
the weighted forcing-energy constant is fixed before the restricted width and slice. -/
theorem gt18p_lapse_forcing_energy_uniform {Λ d : ℝ} (hd : 0 < d)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (H : CentreComparison Λ d Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    ∃ K ≥ 0, ∀ a, 0 < a → a ≤ d → ∀ s ∈ Icc 0 a,
      (∫ u in 0..s, ∫ v in u..a, (v - u) *
        lapseSource (CentreExt.centreTriangle 0 a) Λ Ω₁ Ω₂ φ₁ φ₂ (u, v) ^ 2) ≤
      K * scalarBulk (CentreExt.centreTriangle 0 a) r₁ (delta φ₁ φ₂) s a +
        K * a ^ 3 * logLapseMax Ω₁ Ω₂ s a ^ 2 := by
  obtain ⟨c, hc, hlowerU⟩ := gt18p_radius_lower_uniform hd H
  obtain ⟨Q, hQ, hforceU⟩ := gt18p_lapse_source_sq_uniform H
  have hQc : 0 ≤ Q / c := div_nonneg hQ hc.le
  let K := Q / c + Q
  have hK : 0 ≤ K := add_nonneg hQc hQ
  have hK₁ : Q / c ≤ K := le_add_of_nonneg_right hQ
  have hK₂ : Q ≤ K := le_add_of_nonneg_left hQc
  refine ⟨K, hK, ?_⟩
  intro a ha had
  let D := CentreExt.centreTriangle 0 a
  let F := lapseSource D Λ Ω₁ Ω₂ φ₁ φ₂
  let E := fun p => r₁ p * (partialU D (delta φ₁ φ₂) p ^ 2 + partialV D (delta φ₁ φ₂) p ^ 2)
  have h := H.restrict ha had
  have hlower := hlowerU a ha had
  have hforce := hforceU a ha had
  have hFc : ContinuousOn F D := continuousOn_lapseSource h.left h.right
  have hψ := h.left.2.2.2.2.1.sub h.right.2.2.2.2.1
  have huc := (contDiffOn_partialU (n := 1) hψ h.left.2.1).continuousOn
  have hvc := (contDiffOn_partialV (n := 1) hψ h.left.2.1).continuousOn
  have hEc : ContinuousOn E D := h.left.2.2.2.1.continuousOn.mul ((huc.pow 2).add (hvc.pow 2))
  have hωc := (h.left.2.2.1.log (fun p hp => (h.left.2.2.2.2.2.1 p hp).ne')).continuousOn.sub
    (h.right.2.2.1.log (fun p hp => (h.right.2.2.2.2.2.1 p hp).ne')).continuousOn
  intro s hs
  let M := logLapseMax Ω₁ Ω₂ s a
  have hMb : BddAbove ((fun p => |Real.log (Ω₁ p) - Real.log (Ω₂ p)|) '' pastTriangle s a) :=
    (isCompact_pastTriangle s a).bddAbove_image (hωc.abs.mono (pastTriangle_subset s a))
  have hMn : 0 ≤ M := by
    have h0 : ((0 : ℝ), (0 : ℝ)) ∈ pastTriangle s a := ⟨le_rfl, hs.1, le_rfl, ha.le⟩
    exact (abs_nonneg _).trans (le_csSup hMb ⟨(0, 0), h0, rfl⟩)
  have hpoint : ∀ p ∈ pastTriangle s a,
      (p.2 - p.1) * F p ^ 2 ≤ (Q / c) * E p + Q * a * M ^ 2 := by
    intro p hp
    have hpD := pastTriangle_subset s a hp
    have hg : 0 ≤ p.2 - p.1 := sub_nonneg.mpr hp.2.2.1
    have hgd : p.2 - p.1 ≤ a := by linarith [hp.1, hp.2.2.2]
    have hgr : p.2 - p.1 ≤ r₁ p / c := (le_div_iff₀ hc).2 (by simpa only [mul_comm] using hlower p hpD)
    have hm : |Real.log (Ω₁ p) - Real.log (Ω₂ p)| ≤ M := le_csSup hMb ⟨p, hp, rfl⟩
    have hm2 : (Real.log (Ω₁ p) - Real.log (Ω₂ p)) ^ 2 ≤ M ^ 2 := by
      have ht := mul_self_le_mul_self (abs_nonneg (Real.log (Ω₁ p) - Real.log (Ω₂ p))) hm
      nlinarith [sq_abs (Real.log (Ω₁ p) - Real.log (Ω₂ p))]
    have h₁ := mul_le_mul_of_nonneg_left (hforce p hpD) hg
    have h₂ := mul_le_mul_of_nonneg_right hgr
      (mul_nonneg hQ (add_nonneg (sq_nonneg (partialU D (delta φ₁ φ₂) p))
        (sq_nonneg (partialV D (delta φ₁ φ₂) p))))
    have h₃ : Q * (p.2 - p.1) * (Real.log (Ω₁ p) - Real.log (Ω₂ p)) ^ 2 ≤ Q * a * M ^ 2 := by
      gcongr
    calc
      _ ≤ (p.2 - p.1) * (Q * (partialU D (delta φ₁ φ₂) p ^ 2 +
          partialV D (delta φ₁ φ₂) p ^ 2 + (Real.log (Ω₁ p) - Real.log (Ω₂ p)) ^ 2)) := h₁
      _ = (p.2 - p.1) * (Q * (partialU D (delta φ₁ φ₂) p ^ 2 +
          partialV D (delta φ₁ φ₂) p ^ 2)) + Q * (p.2 - p.1) *
          (Real.log (Ω₁ p) - Real.log (Ω₂ p)) ^ 2 := by ring
      _ ≤ (r₁ p / c) * (Q * (partialU D (delta φ₁ φ₂) p ^ 2 +
          partialV D (delta φ₁ φ₂) p ^ 2)) + Q * a * M ^ 2 := add_le_add h₂ h₃
      _ = _ := by dsimp [E]; ring
  have hforceInt := past_integral_mono hs.1 hs.2
    ((continuous_snd.sub continuous_fst).continuousOn.mul (hFc.pow 2))
    ((hEc.const_mul (Q / c)).add continuousOn_const) hpoint
  change (∫ u in 0..s, ∫ v in u..a, (v - u) * F (u, v) ^ 2) ≤
    ∫ u in 0..s, ∫ v in u..a, ((Q / c) * E (u, v) + Q * a * M ^ 2) at hforceInt
  rw [past_integral_add hs.1 hs.2 (hEc.const_mul (Q / c)) continuousOn_const] at hforceInt
  simp only [intervalIntegral.integral_const_mul] at hforceInt
  have harea := past_integral_const_le hs.1 hs.2 (mul_nonneg (mul_nonneg hQ ha.le) (sq_nonneg M))
  have hbulk : 0 ≤ scalarBulk D r₁ (delta φ₁ φ₂) s a := by
    apply intervalIntegral.integral_nonneg hs.1
    intro u hu
    apply intervalIntegral.integral_nonneg (hu.2.trans hs.2)
    intro v hv
    exact mul_nonneg (h.regular_left.radiusNonneg (u, v) ⟨hu.1, hv.1, hv.2⟩)
      (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hforceBound : (∫ u in 0..s, ∫ v in u..a, (v - u) * F (u, v) ^ 2) ≤
      (Q / c) * scalarBulk D r₁ (delta φ₁ φ₂) s a + Q * a ^ 3 * M ^ 2 := by
    calc
      _ ≤ (Q / c) * (∫ u in 0..s, ∫ v in u..a, E (u, v)) +
          (∫ u in 0..s, ∫ v in u..a, Q * a * M ^ 2) := by
            simpa only [intervalIntegral.integral_const_mul] using hforceInt
      _ ≤ _ := by dsimp [scalarBulk, E]; nlinarith [harea]
  have hcoeff₁ := mul_le_mul_of_nonneg_right hK₁ hbulk
  have hcoeff₂ := mul_le_mul_of_nonneg_right hK₂ (mul_nonneg (pow_nonneg ha.le 3) (sq_nonneg M))
  exact hforceBound.trans (by nlinarith)

end Gt18p
end CriticalCollapse

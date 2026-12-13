module

public import CriticalCollapse.Proofs.Gt18Fix.SourceBounds

@[expose] public section

namespace CriticalCollapse.Gt18Fix.Analysis

open Set MeasureTheory DoubleNull Gt18p

/-- Graph node GT-18p#source-L2-gronwall-closure:
compact suprema on all smaller past triangles, with ambient-domain derivatives. -/
lemma componentMax_bounds {d a s : ℝ} (ha : a ∈ Icc 0 d) (hs : s ∈ Icc 0 a)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (CentreExt.centreTriangle 0 d)) :
    0 ≤ sSup ((fun p => |f p|) '' pastTriangle s a) ∧
    ∀ p ∈ pastTriangle s a, |f p| ≤ sSup ((fun p => |f p|) '' pastTriangle s a) := by
  have hsub : pastTriangle s a ⊆ CentreExt.centreTriangle 0 d :=
    fun p hp => ⟨hp.1, hp.2.2.1, hp.2.2.2.trans ha.2⟩
  have hb := (isCompact_pastTriangle s a).bddAbove_image (hf.abs.mono hsub)
  have hpoint : ∀ p ∈ pastTriangle s a, |f p| ≤ sSup ((fun p => |f p|) '' pastTriangle s a) :=
    fun p hp => le_csSup hb ⟨p, hp, rfl⟩
  exact ⟨(abs_nonneg _).trans (hpoint (0, 0) ⟨le_rfl, hs.1, le_rfl, ha.1⟩), hpoint⟩

/-- Graph node GT-18p#source-L2-gronwall-closure: normalized radius difference, with a single ambient constant and supremum
on each actual smaller past triangle. -/
theorem gt18p_normalized_radius_ambient {Λ d : ℝ} (hd : 0 < d)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (H : CentreComparison Λ d Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    ∃ N ≥ 0, ∀ a ∈ Icc 0 d, ∀ s ∈ Icc 0 a, ∀ p ∈ pastTriangle s a,
      |delta r₁ r₂ p| / r₁ p ≤ N * radiusDerivativeMax (CentreExt.centreTriangle 0 d) r₁ r₂ s a := by
  let D := CentreExt.centreTriangle 0 d
  obtain ⟨c, hc, hlower⟩ := gt18p_radius_lower hd H.left H.regular_left H.radius_left_positive
  have hr₁ : ContDiffOn ℝ 2 r₁ D := H.left.2.2.2.1.of_le (by norm_num)
  have hr₂ : ContDiffOn ℝ 2 r₂ D := H.right.2.2.2.1.of_le (by norm_num)
  have hrv := (contDiffOn_partialV (n := 1) (hr₁.sub hr₂) H.left.2.1).continuousOn
  refine ⟨c⁻¹, inv_nonneg.mpr hc.le, ?_⟩
  intro a ha s hs p hp
  let M := radiusDerivativeMax D r₁ r₂ s a
  obtain ⟨hMn, hMb⟩ := componentMax_bounds ha hs hrv
  change 0 ≤ M at hMn
  have hpD : p ∈ D := ⟨hp.1, hp.2.2.1, hp.2.2.2.trans ha.2⟩
  have hdiag : (p.1, p.1) ∈ D := ⟨hp.1, le_rfl, hp.2.2.1.trans hpD.2.2⟩
  have hz : delta r₁ r₂ (p.1, p.1) = 0 := by
    simp [delta, H.regular_left.radiusZero p.1 hdiag, H.regular_right.radiusZero p.1 hdiag]
  have hrec := gt18p_diagonal_reconstruction H.left.2.1 (hr₁.of_le (by norm_num))
    (hr₂.of_le (by norm_num)) hpD
  rw [hz, zero_add] at hrec
  have hn := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := p.1) (b := p.2) (C := M)
    (f := fun x => partialV D (delta r₁ r₂) (p.1, x)) (by
      intro x hx
      rw [uIoc_of_le hp.2.2.1] at hx
      exact hMb (p.1, x) ⟨hp.1, hp.2.1, hx.1.le, hx.2.trans hp.2.2.2⟩)
  have hrad : |delta r₁ r₂ p| ≤ M * (p.2 - p.1) := by
    rw [hrec]
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hp.2.2.1)] using hn
  by_cases he : p.1 = p.2
  · have ep : p = (p.1, p.1) := by ext <;> simp [he]
    rw [ep, hz]
    simp only [abs_zero, zero_div]
    exact mul_nonneg (inv_nonneg.mpr hc.le) hMn
  · have hrpos := H.radius_left_positive p hpD (lt_of_le_of_ne hp.2.2.1 he)
    apply (div_le_iff₀ hrpos).2
    have hi := mul_le_mul_of_nonneg_left (hlower p hpD) (div_nonneg hMn hc.le)
    have heq : (M / c) * (c * (p.2 - p.1)) = M * (p.2 - p.1) := by field_simp
    rw [heq] at hi
    calc
      _ ≤ M * (p.2 - p.1) := hrad
      _ ≤ (M / c) * r₁ p := hi
      _ = _ := by ring

/-- Graph node GT-18p#source-L2-gronwall-closure:
geometry component suprema are controlled by the full geometry supremum. -/
theorem gt18p_components_le_geometry {Λ d a s : ℝ} (hd : 0 < d)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (H : CentreComparison Λ d Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) (ha : a ∈ Icc 0 d) (hs : s ∈ Icc 0 a) :
    0 ≤ geometryMax (CentreExt.centreTriangle 0 d) Ω₁ Ω₂ r₁ r₂ s a ∧
    radiusDerivativeMax (CentreExt.centreTriangle 0 d) r₁ r₂ s a + logLapseMax Ω₁ Ω₂ s a ≤
      2 * geometryMax (CentreExt.centreTriangle 0 d) Ω₁ Ω₂ r₁ r₂ s a := by
  let D := CentreExt.centreTriangle 0 d
  let M := radiusDerivativeMax D r₁ r₂ s a
  let W := logLapseMax Ω₁ Ω₂ s a
  let Y := geometryMax D Ω₁ Ω₂ r₁ r₂ s a
  have hr : ContDiffOn ℝ 2 (delta r₁ r₂) D :=
    (H.left.2.2.2.1.of_le (by norm_num)).sub (H.right.2.2.2.1.of_le (by norm_num))
  have hrv := (contDiffOn_partialV (n := 1) hr H.left.2.1).continuousOn
  have hω := (H.left.2.2.1.log (fun p hp => (H.left.2.2.2.2.2.1 p hp).ne')).continuousOn.sub
    (H.right.2.2.1.log (fun p hp => (H.right.2.2.2.2.2.1 p hp).ne')).continuousOn
  obtain ⟨hM, hMb⟩ := componentMax_bounds ha hs hrv
  obtain ⟨hW, hWb⟩ := componentMax_bounds ha hs hω
  obtain ⟨N, hN, hNb⟩ := gt18p_normalized_radius_ambient hd H
  have hb : BddAbove ((fun p => |partialV D (delta r₁ r₂) p| + |delta r₁ r₂ p| / r₁ p +
      |Real.log (Ω₁ p) - Real.log (Ω₂ p)|) '' pastTriangle s a) := by
    refine ⟨M + N * M + W, ?_⟩
    rintro r ⟨p, hp, rfl⟩
    exact add_le_add (add_le_add (hMb p hp) (hNb a ha s hs p hp)) (hWb p hp)
  have hpoint : ∀ p ∈ pastTriangle s a,
      |partialV D (delta r₁ r₂) p| + |delta r₁ r₂ p| / r₁ p +
      |Real.log (Ω₁ p) - Real.log (Ω₂ p)| ≤ Y := fun p hp => le_csSup hb ⟨p, hp, rfl⟩
  have hnorm : ∀ p ∈ pastTriangle s a, 0 ≤ |delta r₁ r₂ p| / r₁ p := by
    intro p hp
    exact div_nonneg (abs_nonneg _) (H.regular_left.radiusNonneg p
      ⟨hp.1, hp.2.2.1, hp.2.2.2.trans ha.2⟩)
  have hMY : M ≤ Y := by
    apply csSup_le
    · exact ⟨_, ⟨(0, 0), ⟨le_rfl, hs.1, le_rfl, ha.1⟩, rfl⟩⟩
    · rintro r ⟨p, hp, rfl⟩
      have := hpoint p hp
      linarith only [this, hnorm p hp, abs_nonneg (Real.log (Ω₁ p) - Real.log (Ω₂ p))]
  have hWY : W ≤ Y := by
    apply csSup_le
    · exact ⟨_, ⟨(0, 0), ⟨le_rfl, hs.1, le_rfl, ha.1⟩, rfl⟩⟩
    · rintro r ⟨p, hp, rfl⟩
      have := hpoint p hp
      linarith only [this, hnorm p hp, abs_nonneg (partialV D (delta r₁ r₂) p)]
  exact ⟨hM.trans hMY, by linarith only [hMY, hWY]⟩

end CriticalCollapse.Gt18Fix.Analysis

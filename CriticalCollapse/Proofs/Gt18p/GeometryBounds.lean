module

public import CriticalCollapse.Proofs.Gt18p.FluxAndSource
public import CriticalCollapse.Proofs.Gt18p.CentreLapse

@[expose] public section

namespace CriticalCollapse
namespace Gt18p

open Set DoubleNull

/--: bulk scalar-difference energy on `Δ_s`. -/
noncomputable def scalarBulk (D : Set (ℝ × ℝ)) (r ψ : ℝ × ℝ → ℝ) (s d : ℝ) : ℝ :=
  ∫ u in 0..s, ∫ v in u..d, r (u, v) *
    (partialU D ψ (u, v) ^ 2 + partialV D ψ (u, v) ^ 2)

/--: the outgoing radius-difference component of the
geometric supremum on `Δ_s`. -/
noncomputable def radiusDerivativeMax (D : Set (ℝ × ℝ)) (r₁ r₂ : ℝ × ℝ → ℝ) (s d : ℝ) : ℝ :=
  sSup ((fun p => |partialV D (delta r₁ r₂) p|) '' pastTriangle s d)

/--: the log-lapse difference supremum on `Δ_s`. -/
noncomputable def logLapseMax (Ω₁ Ω₂ : ℝ × ℝ → ℝ) (s d : ℝ) : ℝ :=
  sSup ((fun p => |Real.log (Ω₁ p) - Real.log (Ω₂ p)|) '' pastTriangle s d)

/--: the geometric norm `Y(s)`. The quotient has Lean's
total value zero at the centre, where both radius differences vanish. -/
noncomputable def geometryMax (D : Set (ℝ × ℝ)) (Ω₁ Ω₂ r₁ r₂ : ℝ × ℝ → ℝ)
    (s d : ℝ) : ℝ :=
  sSup ((fun p => |partialV D (delta r₁ r₂) p| + |delta r₁ r₂ p| / r₁ p +
    |Real.log (Ω₁ p) - Real.log (Ω₂ p)|) '' pastTriangle s d)

/-- Graph node GT-18p#delta-geometry-log-estimates:
the truncated past triangle is contained in the full triangle. -/
theorem pastTriangle_subset (s d : ℝ) : pastTriangle s d ⊆ CentreExt.centreTriangle 0 d := by
  intro p hp
  exact ⟨hp.1, hp.2.2.1, hp.2.2.2⟩

/-- Graph node GT-18p#delta-geometry-log-estimates:
the truncated past triangle is compact, so continuous source norms have finite suprema. -/
theorem isCompact_pastTriangle (s d : ℝ) : IsCompact (pastTriangle s d) := by
  have hz : IsClosed (pastTriangle s d) :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_const).inter
        ((isClosed_le continuous_fst continuous_snd).inter
          (isClosed_le continuous_snd continuous_const)))
  exact (isCompact_centreTriangle d).of_isClosed_subset hz (pastTriangle_subset s d)

/-- Graph node GT-18p#delta-geometry-log-estimates:
the normalized radius difference is controlled by the outgoing radius derivative supremum,
with no additional estimate hypotheses. -/
theorem gt18p_normalized_radius_bound {Λ d : ℝ} (hd : 0 < d)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (h : CentreComparison Λ d Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    ∃ C ≥ 0, ∀ s ∈ Icc 0 d, ∀ p ∈ pastTriangle s d,
      |delta r₁ r₂ p| / r₁ p ≤
        C * radiusDerivativeMax (CentreExt.centreTriangle 0 d) r₁ r₂ s d := by
  let D := CentreExt.centreTriangle 0 d
  obtain ⟨c, hc, hlower⟩ := gt18p_radius_lower hd h.left h.regular_left h.radius_left_positive
  have hr₁ : ContDiffOn ℝ 2 r₁ D := h.left.2.2.2.1.of_le (by norm_num)
  have hr₂ : ContDiffOn ℝ 2 r₂ D := h.right.2.2.2.1.of_le (by norm_num)
  have hrv := (contDiffOn_partialV (n := 1) (hr₁.sub hr₂) h.left.2.1).continuousOn
  refine ⟨c⁻¹, inv_nonneg.mpr hc.le, ?_⟩
  intro s hs p hp
  let M := radiusDerivativeMax D r₁ r₂ s d
  have hMb : BddAbove ((fun q => |partialV D (delta r₁ r₂) q|) '' pastTriangle s d) :=
    (isCompact_pastTriangle s d).bddAbove_image (hrv.abs.mono (pastTriangle_subset s d))
  have hMn : 0 ≤ M := by
    have h0 : ((0 : ℝ), (0 : ℝ)) ∈ pastTriangle s d := ⟨le_rfl, hs.1, le_rfl, hd.le⟩
    exact (abs_nonneg _).trans (le_csSup hMb ⟨(0, 0), h0, rfl⟩)
  have hpD := pastTriangle_subset s d hp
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
      have hq : (p.1, x) ∈ pastTriangle s d := ⟨hp.1, hp.2.1, hx.1.le, hx.2.trans hp.2.2.2⟩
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
the log-lapse difference is controlled by the outgoing radius-derivative supremum
and the outgoing integral of its lapse derivative. All centre estimates are derived. -/
theorem gt18p_lapse_outgoing_bound {Λ d : ℝ} (hd : 0 < d)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (h : CentreComparison Λ d Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    ∃ C ≥ 0, ∀ s ∈ Icc 0 d, ∀ p ∈ pastTriangle s d,
      |Real.log (Ω₁ p) - Real.log (Ω₂ p)| ≤
        C * radiusDerivativeMax (CentreExt.centreTriangle 0 d) r₁ r₂ s d +
        ∫ v in p.1..p.2,
          |partialV (CentreExt.centreTriangle 0 d)
            (delta (fun q => Real.log (Ω₁ q)) (fun q => Real.log (Ω₂ q))) (p.1, v)| := by
  let D := CentreExt.centreTriangle 0 d
  obtain ⟨C, hC, hcentre⟩ := gt18p_centre_lapse_estimate hd h.left h.right h.regular_left h.regular_right
  have hr₁ : ContDiffOn ℝ 2 r₁ D := h.left.2.2.2.1.of_le (by norm_num)
  have hr₂ : ContDiffOn ℝ 2 r₂ D := h.right.2.2.2.1.of_le (by norm_num)
  have hrv := (contDiffOn_partialV (n := 1) (hr₁.sub hr₂) h.left.2.1).continuousOn
  have hω₁ := h.left.2.2.1.log (fun p hp => (h.left.2.2.2.2.2.1 p hp).ne')
  have hω₂ := h.right.2.2.1.log (fun p hp => (h.right.2.2.2.2.2.1 p hp).ne')
  refine ⟨C, hC, ?_⟩
  intro s hs p hp
  have hMb : BddAbove ((fun q => |partialV D (delta r₁ r₂) q|) '' pastTriangle s d) :=
    (isCompact_pastTriangle s d).bddAbove_image (hrv.abs.mono (pastTriangle_subset s d))
  have hdiag : (p.1, p.1) ∈ pastTriangle s d :=
    ⟨hp.1, hp.2.1, le_rfl, hp.2.2.1.trans hp.2.2.2⟩
  have hMd : |partialV D (delta r₁ r₂) (p.1, p.1)| ≤ radiusDerivativeMax D r₁ r₂ s d :=
    le_csSup hMb ⟨(p.1, p.1), hdiag, rfl⟩
  have hc := (hcentre p.1 ⟨hp.1, hp.2.2.1.trans hp.2.2.2⟩).trans
    (mul_le_mul_of_nonneg_left hMd hC)
  have hrec := gt18p_diagonal_reconstruction h.left.2.1
    (hω₁.of_le (by norm_num)) (hω₂.of_le (by norm_num)) (pastTriangle_subset s d hp)
  change |delta (fun q => Real.log (Ω₁ q)) (fun q => Real.log (Ω₂ q)) p| ≤ _
  rw [hrec]
  exact (abs_add_le _ _).trans (add_le_add hc
    (intervalIntegral.abs_integral_le_integral_abs hp.2.2.1))

end Gt18p
end CriticalCollapse

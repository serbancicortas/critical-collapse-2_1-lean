module

public import CriticalCollapse.Proofs.Gt18p.LapseL1

@[expose] public section

namespace CriticalCollapse
namespace Gt18p

open Set DoubleNull

/-- Graph node GT-18p#delta-geometry-log-estimates:
the outgoing radius derivative supremum is nonnegative and bounds every point of `Δ_s`. -/
theorem radiusDerivativeMax_bounds {Λ d s : ℝ} {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (h : CentreComparison Λ d Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) (hs : s ∈ Icc 0 d) :
    0 ≤ radiusDerivativeMax (CentreExt.centreTriangle 0 d) r₁ r₂ s d ∧
    ∀ p ∈ pastTriangle s d, |partialV (CentreExt.centreTriangle 0 d) (delta r₁ r₂) p| ≤
      radiusDerivativeMax (CentreExt.centreTriangle 0 d) r₁ r₂ s d := by
  have hr : ContDiffOn ℝ 2 (delta r₁ r₂) (CentreExt.centreTriangle 0 d) :=
    (h.left.2.2.2.1.of_le (by norm_num)).sub (h.right.2.2.2.1.of_le (by norm_num))
  have hc := (contDiffOn_partialV (n := 1) hr h.left.2.1).continuousOn
  have hb : BddAbove ((fun p => |partialV (CentreExt.centreTriangle 0 d) (delta r₁ r₂) p|) '' pastTriangle s d) :=
    (isCompact_pastTriangle s d).bddAbove_image (hc.abs.mono (pastTriangle_subset s d))
  have hpbound : ∀ p ∈ pastTriangle s d, |partialV (CentreExt.centreTriangle 0 d) (delta r₁ r₂) p| ≤
      radiusDerivativeMax (CentreExt.centreTriangle 0 d) r₁ r₂ s d := fun p hp => le_csSup hb ⟨p, hp, rfl⟩
  exact ⟨(abs_nonneg _).trans (hpbound (0, 0) ⟨le_rfl, hs.1, le_rfl, hs.1.trans hs.2⟩), hpbound⟩

/-- Graph node GT-18p#delta-geometry-log-estimates:
the logarithmic lapse supremum bounds every point of `Δ_s`. -/
theorem logLapseMax_point_bound {Λ d s : ℝ} {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (h : CentreComparison Λ d Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) {p : ℝ × ℝ} (hp : p ∈ pastTriangle s d) :
    |Real.log (Ω₁ p) - Real.log (Ω₂ p)| ≤ logLapseMax Ω₁ Ω₂ s d := by
  have hc := (h.left.2.2.1.log (fun p hp => (h.left.2.2.2.2.2.1 p hp).ne')).continuousOn.sub
    (h.right.2.2.1.log (fun p hp => (h.right.2.2.2.2.2.1 p hp).ne')).continuousOn
  have hb : BddAbove ((fun p => |Real.log (Ω₁ p) - Real.log (Ω₂ p)|) '' pastTriangle s d) :=
    (isCompact_pastTriangle s d).bddAbove_image (hc.abs.mono (pastTriangle_subset s d))
  exact le_csSup hb ⟨p, hp, rfl⟩

/-- Graph node GT-18p#delta-geometry-log-estimates:
the full geometric norm is controlled by the radius-derivative and log-lapse suprema. -/
theorem gt18p_geometry_components {Λ d : ℝ} (hd : 0 < d)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (h : CentreComparison Λ d Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    ∃ A ≥ 0, ∀ s ∈ Icc 0 d,
      geometryMax (CentreExt.centreTriangle 0 d) Ω₁ Ω₂ r₁ r₂ s d ≤
        (1 + A) * radiusDerivativeMax (CentreExt.centreTriangle 0 d) r₁ r₂ s d + logLapseMax Ω₁ Ω₂ s d := by
  obtain ⟨A, hA, hnorm⟩ := gt18p_normalized_radius_bound hd h
  refine ⟨A, hA, ?_⟩
  intro s hs
  apply csSup_le
  · exact ⟨_, ⟨(0, 0), ⟨le_rfl, hs.1, le_rfl, hd.le⟩, rfl⟩⟩
  · rintro b ⟨p, hp, rfl⟩
    have hr := (radiusDerivativeMax_bounds h hs).2 p hp
    have hn := hnorm s hs p hp
    have hω := logLapseMax_point_bound h hp
    nlinarith

/-- Graph node GT-18p#delta-geometry-log-estimates:
the actual log-lapse supremum satisfies the bootstrap inequality needed for closing `Y`. -/
theorem gt18p_lapse_sup_bootstrap {Λ d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (h : CentreComparison Λ d Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    ∃ A ≥ 0, ∃ C ≥ 0, ∀ s ∈ Icc 0 d,
      logLapseMax Ω₁ Ω₂ s d ≤
        A * radiusDerivativeMax (CentreExt.centreTriangle 0 d) r₁ r₂ s d +
        C * Real.sqrt (scalarBulk (CentreExt.centreTriangle 0 d) r₁ (delta φ₁ φ₂) s d) +
        C * d * logLapseMax Ω₁ Ω₂ s d := by
  obtain ⟨A, hA, hout⟩ := gt18p_lapse_outgoing_bound hd h
  obtain ⟨C, hC, hint⟩ := gt18p_lapse_L1_small hd hd1 h
  refine ⟨A, hA, C, hC, ?_⟩
  intro s hs
  apply csSup_le
  · exact ⟨_, ⟨(0, 0), ⟨le_rfl, hs.1, le_rfl, hd.le⟩, rfl⟩⟩
  · rintro b ⟨p, hp, rfl⟩
    exact (hout s hs p hp).trans (by linarith [hint s hs p hp])

/-- Graph node GT-18p#delta-geometry-log-estimates:
continuous coefficients on the closed triangle have a derived nonnegative uniform bound. -/
theorem continuousOn_triangle_abs_bound {d : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (CentreExt.centreTriangle 0 d)) :
    ∃ M ≥ 0, ∀ p ∈ CentreExt.centreTriangle 0 d, |f p| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_centreTriangle d).bddAbove_image hf.abs
  exact ⟨|M|, abs_nonneg _, fun p hp => (hM ⟨p, hp, rfl⟩).trans (le_abs_self M)⟩

/-- Graph node GT-18p#delta-geometry-log-estimates:
the outgoing radius derivative supremum is bounded by `s` times the two geometric
suprema. This estimate is derived from the frozen radius wave equation and equal cone data. -/
theorem gt18p_radius_sup_bootstrap {Λ d : ℝ} (hd : 0 < d)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (h : CentreComparison Λ d Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    ∃ K ≥ 0, ∀ s ∈ Icc 0 d,
      radiusDerivativeMax (CentreExt.centreTriangle 0 d) r₁ r₂ s d ≤
        K * s * (radiusDerivativeMax (CentreExt.centreTriangle 0 d) r₁ r₂ s d + logLapseMax Ω₁ Ω₂ s d) := by
  let D := CentreExt.centreTriangle 0 d
  obtain ⟨N, hN, hnorm⟩ := gt18p_normalized_radius_bound hd h
  obtain ⟨L, hL, hlog⟩ := gt18p_lapse_log_lipschitz h.left h.right
  obtain ⟨U, hU, hUb⟩ := continuousOn_triangle_abs_bound h.left.2.2.1.continuousOn
  obtain ⟨R₁, hR₁, hR₁b⟩ := continuousOn_triangle_abs_bound h.left.2.2.2.1.continuousOn
  obtain ⟨R₂, hR₂, hR₂b⟩ := continuousOn_triangle_abs_bound h.right.2.2.2.1.continuousOn
  let A := |Λ / 2| * U * N * R₁
  let B := |Λ / 2| * R₂ * L
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let K := A + B
  have hK : 0 ≤ K := add_nonneg hA hB
  have hAK : A ≤ K := le_add_of_nonneg_right hB
  have hBK : B ≤ K := le_add_of_nonneg_left hA
  refine ⟨K, hK, ?_⟩
  intro s hs
  let M := radiusDerivativeMax D r₁ r₂ s d
  let W := logLapseMax Ω₁ Ω₂ s d
  have hM : 0 ≤ M := (radiusDerivativeMax_bounds h hs).1
  have hW : 0 ≤ W := logLapseMax_nonneg h hs
  have hforce : ∀ q ∈ pastTriangle s d,
      |(Λ / 2) * (Ω₁ q * delta r₁ r₂ q + r₂ q * delta Ω₁ Ω₂ q)| ≤ K * (M + W) := by
    intro q hq
    have hqD := pastTriangle_subset s d hq
    have hr : |delta r₁ r₂ q| ≤ N * R₁ * M := by
      by_cases he : q.1 = q.2
      · have hdiag : q = (q.1, q.1) := by ext <;> simp [he]
        have hz : delta r₁ r₂ q = 0 := by
          rw [hdiag]
          simp [delta, h.regular_left.radiusZero q.1
            ⟨hq.1, le_rfl, hq.2.2.1.trans hq.2.2.2⟩,
            h.regular_right.radiusZero q.1 ⟨hq.1, le_rfl, hq.2.2.1.trans hq.2.2.2⟩]
        rw [hz, abs_zero]
        positivity
      · have hp := h.radius_left_positive q hqD (lt_of_le_of_ne hq.2.2.1 he)
        have hi := (div_le_iff₀ hp).1 (hnorm s hs q hq)
        have hb : r₁ q ≤ R₁ := (le_abs_self _).trans (hR₁b q hqD)
        have hm := mul_le_mul_of_nonneg_left hb (mul_nonneg hN hM)
        nlinarith
    have hΩ : |delta Ω₁ Ω₂ q| ≤ L * W :=
      (hlog q hqD).trans (mul_le_mul_of_nonneg_left (logLapseMax_point_bound h hq) hL)
    have hUq := hUb q hqD
    have hR₂q := hR₂b q hqD
    have htri : |Ω₁ q * delta r₁ r₂ q + r₂ q * delta Ω₁ Ω₂ q| ≤
        |Ω₁ q| * |delta r₁ r₂ q| + |r₂ q| * |delta Ω₁ Ω₂ q| := by
      simpa only [abs_mul] using abs_add_le (Ω₁ q * delta r₁ r₂ q) (r₂ q * delta Ω₁ Ω₂ q)
    calc
      _ = |Λ / 2| * |Ω₁ q * delta r₁ r₂ q + r₂ q * delta Ω₁ Ω₂ q| := abs_mul _ _
      _ ≤ |Λ / 2| * (|Ω₁ q| * |delta r₁ r₂ q| + |r₂ q| * |delta Ω₁ Ω₂ q|) :=
        mul_le_mul_of_nonneg_left htri (abs_nonneg _)
      _ ≤ |Λ / 2| * (U * (N * R₁ * M) + R₂ * (L * W)) := by gcongr
      _ = A * M + B * W := by dsimp [A, B]; ring
      _ ≤ K * M + K * W := add_le_add (mul_le_mul_of_nonneg_right hAK hM)
        (mul_le_mul_of_nonneg_right hBK hW)
      _ = _ := by ring
  have hpoint : ∀ p ∈ pastTriangle s d, |partialV D (delta r₁ r₂) p| ≤ K * s * (M + W) := by
    intro p hp
    have hrec := gt18p_radius_integral (u := p.1) (v := p.2) hd h.left h.right h.same_radius
      (pastTriangle_subset s d hp)
    have hn := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := p.1) (C := K * (M + W))
      (f := fun x => (Λ / 2) * (Ω₁ (x, p.2) * delta r₁ r₂ (x, p.2) +
        r₂ (x, p.2) * delta Ω₁ Ω₂ (x, p.2))) (by
        intro x hx
        rw [uIoc_of_le hp.1] at hx
        exact hforce (x, p.2) ⟨hx.1.le, hx.2.trans hp.2.1,
          hx.2.trans hp.2.2.1, hp.2.2.2⟩)
    have hi : |partialV D (delta r₁ r₂) p| ≤ K * (M + W) * p.1 := by
      rw [hrec]
      simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg hp.1] using hn
    have hm := mul_le_mul_of_nonneg_left hp.2.1 (mul_nonneg hK (add_nonneg hM hW))
    nlinarith
  apply csSup_le
  · exact ⟨_, ⟨(0, 0), ⟨le_rfl, hs.1, le_rfl, hd.le⟩, rfl⟩⟩
  · rintro b ⟨p, hp, rfl⟩
    exact hpoint p hp

/-- Graph node GT-18p#delta-geometry-log-estimates:
the full geometric norm is controlled by scalar bulk energy under the two explicit
numerical smallness conditions on the derived bootstrap constants. These conditions
are displayed to keep the source's remaining uniform `δ₁` packaging separate. -/
theorem gt18p_geometry_bound_of_smallness {Λ d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (h : CentreComparison Λ d Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    ∃ N ≥ 0, ∃ A ≥ 0, ∃ R ≥ 0, ∃ C ≥ 0, ∀ s ∈ Icc 0 d,
      C * d ≤ 1 / 2 → (1 + 2 * R) * A * s ≤ 1 / 2 →
      geometryMax (CentreExt.centreTriangle 0 d) Ω₁ Ω₂ r₁ r₂ s d ≤
        4 * (1 + N) * C * Real.sqrt (scalarBulk (CentreExt.centreTriangle 0 d) r₁ (delta φ₁ φ₂) s d) := by
  obtain ⟨N, hN, hY⟩ := gt18p_geometry_components hd h
  obtain ⟨A, hA, hrad⟩ := gt18p_radius_sup_bootstrap hd h
  obtain ⟨R, hR, C, hC, hlapse⟩ := gt18p_lapse_sup_bootstrap hd hd1 h
  refine ⟨N, hN, A, hA, R, hR, C, hC, ?_⟩
  intro s hs hCd hAs
  let M := radiusDerivativeMax (CentreExt.centreTriangle 0 d) r₁ r₂ s d
  let W := logLapseMax Ω₁ Ω₂ s d
  let B := scalarBulk (CentreExt.centreTriangle 0 d) r₁ (delta φ₁ φ₂) s d
  have hM : 0 ≤ M := (radiusDerivativeMax_bounds h hs).1
  have hW : 0 ≤ W := logLapseMax_nonneg h hs
  have hMr := hrad s hs
  have hWr := hlapse s hs
  have hsmallW := mul_le_mul_of_nonneg_right hCd hW
  have hWbound : W ≤ 2 * R * M + 2 * C * Real.sqrt B := by nlinarith
  have hstep := mul_le_mul_of_nonneg_left hMr (show 0 ≤ 1 + 2 * R by positivity)
  have hsmallSum := mul_le_mul_of_nonneg_right hAs (add_nonneg hM hW)
  have hsum : M + W ≤ 4 * C * Real.sqrt B := by nlinarith
  calc
    _ ≤ (1 + N) * M + W := hY s hs
    _ ≤ (1 + N) * (M + W) := by nlinarith [mul_nonneg hN hW]
    _ ≤ (1 + N) * (4 * C * Real.sqrt B) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

/-- Graph node GT-18p#delta-geometry-log-estimates:
a positive numerical width can be chosen from the already derived bootstrap constants.
This elementary choice does not itself assert their uniformity under domain restriction. -/
theorem gt18p_bootstrap_width {A R C : ℝ} (hA : 0 ≤ A) (hR : 0 ≤ R) (hC : 0 ≤ C) :
    ∃ ε > 0, C * ε ≤ 1 / 2 ∧ (1 + 2 * R) * A * ε ≤ 1 / 2 := by
  let T := 1 + C + (1 + 2 * R) * A
  have hT : 0 < T := by dsimp [T]; positivity
  let ε := (2 * T)⁻¹
  have hε : 0 < ε := by dsimp [ε]; positivity
  have heq : T * ε = 1 / 2 := by
    dsimp [ε]
    field_simp
  have hCT : C ≤ T := by dsimp [T]; nlinarith [mul_nonneg (show 0 ≤ 1 + 2 * R by positivity) hA]
  have hUT : (1 + 2 * R) * A ≤ T := by dsimp [T]; linarith
  refine ⟨ε, hε, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right hCT hε.le).trans_eq heq
  · exact (mul_le_mul_of_nonneg_right hUT hε.le).trans_eq heq

end Gt18p
end CriticalCollapse

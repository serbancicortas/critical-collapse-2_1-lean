module

public import CriticalCollapse.Proofs.Gt18p.FluxAndSource
public import CriticalCollapse.Proofs.Gt18p.VolterraTriangle

@[expose] public section

namespace CriticalCollapse
namespace Gt18p

open Set DoubleNull

/--: the mixed log-lapse difference source. -/
noncomputable def lapseSource (D : Set (ℝ × ℝ)) (Λ : ℝ)
    (Ω₁ Ω₂ φ₁ φ₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -partialU D (delta φ₁ φ₂) p * partialV D φ₁ p -
    partialU D φ₂ p * partialV D (delta φ₁ φ₂) p + (Λ / 2) * delta Ω₁ Ω₂ p

/-- Graph node GT-18p#delta-geometry-log-estimates:
positive lapse differences are uniformly controlled by their log differences on the
compact triangle. The Lipschitz coefficient is derived rather than assumed. -/
theorem gt18p_lapse_log_lipschitz {Λ d : ℝ}
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (h₁ : IsDoubleNullSolution 2 Λ (CentreExt.centreTriangle 0 d) Ω₁ r₁ φ₁)
    (h₂ : IsDoubleNullSolution 2 Λ (CentreExt.centreTriangle 0 d) Ω₂ r₂ φ₂) :
    ∃ K ≥ 0, ∀ p ∈ CentreExt.centreTriangle 0 d,
      |delta Ω₁ Ω₂ p| ≤ K * |Real.log (Ω₁ p) - Real.log (Ω₂ p)| := by
  let D := CentreExt.centreTriangle 0 d
  have hc₁ := (h₁.2.2.1.log (fun p hp => (h₁.2.2.2.2.2.1 p hp).ne')).continuousOn
  have hc₂ := (h₂.2.2.1.log (fun p hp => (h₂.2.2.2.2.2.1 p hp).ne')).continuousOn
  obtain ⟨M₁, hM₁⟩ := (isCompact_centreTriangle d).bddAbove_image hc₁.abs
  obtain ⟨M₂, hM₂⟩ := (isCompact_centreTriangle d).bddAbove_image hc₂.abs
  let M := max |M₁| |M₂|
  have hlog₁ : ∀ p ∈ D, Real.log (Ω₁ p) ∈ Icc (-M) M := by
    intro p hp
    exact abs_le.mp (((hM₁ ⟨p, hp, rfl⟩).trans (le_abs_self M₁)).trans (le_max_left _ _))
  have hlog₂ : ∀ p ∈ D, Real.log (Ω₂ p) ∈ Icc (-M) M := by
    intro p hp
    exact abs_le.mp (((hM₂ ⟨p, hp, rfl⟩).trans (le_abs_self M₂)).trans (le_max_right _ _))
  obtain ⟨K, hK⟩ := (Real.contDiff_exp.contDiffOn : ContDiffOn ℝ 1 Real.exp (Icc (-M) M)).exists_lipschitzOnWith
    one_ne_zero (convex_Icc (-M) M) isCompact_Icc
  refine ⟨K, K.coe_nonneg, ?_⟩
  intro p hp
  have hi := (lipschitzOnWith_iff_norm_sub_le.mp hK) (hlog₁ p hp) (hlog₂ p hp)
  rw [Real.exp_log (h₁.2.2.2.2.2.1 p hp), Real.exp_log (h₂.2.2.2.2.2.1 p hp)] at hi
  exact hi

/-- Graph node GT-18p#delta-geometry-log-estimates:
continuity of the exact log-lapse difference source. -/
theorem continuousOn_lapseSource {Λ d : ℝ} {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (h₁ : IsDoubleNullSolution 2 Λ (CentreExt.centreTriangle 0 d) Ω₁ r₁ φ₁)
    (h₂ : IsDoubleNullSolution 2 Λ (CentreExt.centreTriangle 0 d) Ω₂ r₂ φ₂) :
    ContinuousOn (lapseSource (CentreExt.centreTriangle 0 d) Λ Ω₁ Ω₂ φ₁ φ₂)
      (CentreExt.centreTriangle 0 d) := by
  have hψ := h₁.2.2.2.2.1.sub h₂.2.2.2.2.1
  have hdu := (contDiffOn_partialU (n := 1) hψ h₁.2.1).continuousOn
  have hdv := (contDiffOn_partialV (n := 1) hψ h₁.2.1).continuousOn
  have hv₁ := (contDiffOn_partialV (n := 1) h₁.2.2.2.2.1 h₁.2.1).continuousOn
  have hu₂ := (contDiffOn_partialU (n := 1) h₂.2.2.2.2.1 h₂.2.1).continuousOn
  exact ((hdu.neg.mul hv₁).sub (hu₂.mul hdv)).add
    ((h₁.2.2.1.continuousOn.sub h₂.2.2.1.continuousOn).const_mul (Λ / 2))

/-- Graph node GT-18p#delta-geometry-log-estimates:
the mixed log-lapse source is controlled by scalar first differences and log-lapse difference. -/
theorem gt18p_lapse_source_bound {Λ d : ℝ}
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (h₁ : IsDoubleNullSolution 2 Λ (CentreExt.centreTriangle 0 d) Ω₁ r₁ φ₁)
    (h₂ : IsDoubleNullSolution 2 Λ (CentreExt.centreTriangle 0 d) Ω₂ r₂ φ₂) :
    ∃ C ≥ 0, ∀ p ∈ CentreExt.centreTriangle 0 d,
      |lapseSource (CentreExt.centreTriangle 0 d) Λ Ω₁ Ω₂ φ₁ φ₂ p| ≤
        C * (|partialU (CentreExt.centreTriangle 0 d) (delta φ₁ φ₂) p| +
          |partialV (CentreExt.centreTriangle 0 d) (delta φ₁ φ₂) p| +
          |Real.log (Ω₁ p) - Real.log (Ω₂ p)|) := by
  let D := CentreExt.centreTriangle 0 d
  obtain ⟨K, hK, hlog⟩ := gt18p_lapse_log_lipschitz h₁ h₂
  have hv₁ := (contDiffOn_partialV (n := 1) h₁.2.2.2.2.1 h₁.2.1).continuousOn
  have hu₂ := (contDiffOn_partialU (n := 1) h₂.2.2.2.2.1 h₂.2.1).continuousOn
  obtain ⟨M₁, hM₁⟩ := (isCompact_centreTriangle d).bddAbove_image hv₁.abs
  obtain ⟨M₂, hM₂⟩ := (isCompact_centreTriangle d).bddAbove_image hu₂.abs
  let C := |M₁| + |M₂| + |Λ / 2| * K + 1
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hC₁ : |M₁| ≤ C := by dsimp [C]; nlinarith [abs_nonneg M₂, mul_nonneg (abs_nonneg (Λ / 2)) hK]
  have hC₂ : |M₂| ≤ C := by dsimp [C]; nlinarith [abs_nonneg M₁, mul_nonneg (abs_nonneg (Λ / 2)) hK]
  have hC₃ : |Λ / 2| * K ≤ C := by dsimp [C]; linarith [abs_nonneg M₁, abs_nonneg M₂]
  refine ⟨C, hC, ?_⟩
  intro p hp
  have hb₁ : |partialV D φ₁ p| ≤ |M₁| := (hM₁ ⟨p, hp, rfl⟩).trans (le_abs_self M₁)
  have hb₂ : |partialU D φ₂ p| ≤ |M₂| := (hM₂ ⟨p, hp, rfl⟩).trans (le_abs_self M₂)
  have hb₃ := hlog p hp
  have htri : |lapseSource D Λ Ω₁ Ω₂ φ₁ φ₂ p| ≤
      |partialU D (delta φ₁ φ₂) p| * |partialV D φ₁ p| +
      |partialU D φ₂ p| * |partialV D (delta φ₁ φ₂) p| + |Λ / 2| * |delta Ω₁ Ω₂ p| := by
    unfold lapseSource
    calc
      _ ≤ |-partialU D (delta φ₁ φ₂) p * partialV D φ₁ p -
          partialU D φ₂ p * partialV D (delta φ₁ φ₂) p| + |(Λ / 2) * delta Ω₁ Ω₂ p| := abs_add_le _ _
      _ ≤ (|-partialU D (delta φ₁ φ₂) p * partialV D φ₁ p| +
          |partialU D φ₂ p * partialV D (delta φ₁ φ₂) p|) + |(Λ / 2) * delta Ω₁ Ω₂ p| :=
        add_le_add (abs_sub _ _) le_rfl
      _ = _ := by simp only [abs_mul, abs_neg]
  calc
    _ ≤ _ := htri
    _ ≤ |partialU D (delta φ₁ φ₂) p| * |M₁| + |M₂| * |partialV D (delta φ₁ φ₂) p| +
        |Λ / 2| * (K * |Real.log (Ω₁ p) - Real.log (Ω₂ p)|) := by gcongr
    _ ≤ C * |partialU D (delta φ₁ φ₂) p| + C * |partialV D (delta φ₁ φ₂) p| +
        C * |Real.log (Ω₁ p) - Real.log (Ω₂ p)| := by
      have hu := mul_le_mul_of_nonneg_right hC₁ (abs_nonneg (partialU D (delta φ₁ φ₂) p))
      have hv := mul_le_mul_of_nonneg_right hC₂ (abs_nonneg (partialV D (delta φ₁ φ₂) p))
      have hω := mul_le_mul_of_nonneg_right hC₃ (abs_nonneg (Real.log (Ω₁ p) - Real.log (Ω₂ p)))
      nlinarith
    _ = _ := by ring

/-- Graph node GT-18p#delta-geometry-log-estimates:
the exact outgoing log-lapse derivative is the incoming integral of `lapseSource`. -/
theorem gt18p_lapse_volterra {Λ d : ℝ} (hd : 0 < d)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (h : CentreComparison Λ d Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) {p : ℝ × ℝ}
    (hp : p ∈ CentreExt.centreTriangle 0 d) :
    partialV (CentreExt.centreTriangle 0 d)
      (delta (fun q => Real.log (Ω₁ q)) (fun q => Real.log (Ω₂ q))) p =
      incomingIntegral (lapseSource (CentreExt.centreTriangle 0 d) Λ Ω₁ Ω₂ φ₁ φ₂) p := by
  exact gt18p_lapse_integral hd h.left h.right
    (fun t ht => h.same_squaredLapse ht) hp

end Gt18p
end CriticalCollapse

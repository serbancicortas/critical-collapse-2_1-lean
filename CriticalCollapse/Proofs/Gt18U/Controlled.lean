module

public import CriticalCollapse.Proofs.Gt18U.Coefficients
public import CriticalCollapse.Proofs.Gt18U.Restriction

@[expose] public section

namespace CriticalCollapse.Gt18U

open Set DoubleNull Gt18p

/-- GENERAL-THEORY L.1214, L.1228–1250: internal coefficient interface.
Every field is derived from BoundedComparison on the explicit local width.
The lower radius and lapse bounds are conclusions of the centre argument. -/
structure ControlledComparison (Λ d K c m : ℝ)
    (Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ) : Prop where
  comparison : CentreComparison Λ d Ω₁ Ω₂ r₁ r₂ φ₁ φ₂
  lapse_left : C2Bound (CentreExt.centreTriangle 0 d) K Ω₁
  lapse_right : C2Bound (CentreExt.centreTriangle 0 d) K Ω₂
  radius_left : C2Bound (CentreExt.centreTriangle 0 d) K r₁
  radius_right : C2Bound (CentreExt.centreTriangle 0 d) K r₂
  scalar_left : C2Bound (CentreExt.centreTriangle 0 d) K φ₁
  scalar_right : C2Bound (CentreExt.centreTriangle 0 d) K φ₂
  radius_lower : ∀ p ∈ CentreExt.centreTriangle 0 d, c * (p.2 - p.1) ≤ r₁ p
  lapse_lower_left : ∀ p ∈ CentreExt.centreTriangle 0 d, m ≤ Ω₁ p
  lapse_lower_right : ∀ p ∈ CentreExt.centreTriangle 0 d, m ≤ Ω₂ p

/-- Graph node GT-18p (GENERAL-THEORY L.1214): all internal lower bounds
and coefficient sup bounds follow on an explicit width depending only on K,c₀. -/
theorem gt18p_uniform_controlled {Λ d K c₀ a : ℝ}
    (hK : 0 < K) (hc : 0 < c₀) (ha : 0 < a) (had : a ≤ d)
    (har : a ≤ radiusWidth K c₀) (hal : a ≤ lapseWidth K c₀)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (H : BoundedComparison Λ d K c₀ Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    ControlledComparison Λ a K (c₀ / 4) (c₀ ^ 2 / 2) Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ := by
  obtain ⟨hcmp, hl, -⟩ := gt18p_uniform_comparison hK hc ha had har H
  exact ⟨hcmp,
    H.lapse_left.restrict ha had H.source.left.2.2.1,
    H.lapse_right.restrict ha had H.source.right.2.2.1,
    H.radius_left.restrict ha had (H.source.left.2.2.2.1.of_le (by norm_num)),
    H.radius_right.restrict ha had (H.source.right.2.2.2.1.of_le (by norm_num)),
    H.scalar_left.restrict ha had H.source.left.2.2.2.2.1,
    H.scalar_right.restrict ha had H.source.right.2.2.2.2.1,
    hl,
    gt18p_uniform_lapse_lower hK hc had hal H.source.left H.source.regular_left
      H.lapse_left (fun t ht => (H.radial_at_centre ht).1),
    gt18p_uniform_lapse_lower hK hc had hal H.source.right H.source.regular_right
      H.lapse_right (fun t ht => (H.radial_at_centre ht).2)⟩

/-- Graph node GT-18p (GENERAL-THEORY L.1214): controlled comparisons
restrict with precisely the same numerical bounds. -/
theorem ControlledComparison.restrict {Λ d K c m a : ℝ}
    (ha : 0 < a) (had : a ≤ d) {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (H : ControlledComparison Λ d K c m Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    ControlledComparison Λ a K c m Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ := by
  have hsub : CentreExt.centreTriangle 0 a ⊆ CentreExt.centreTriangle 0 d :=
    fun p hp => ⟨hp.1, hp.2.1, hp.2.2.trans had⟩
  exact ⟨H.comparison.restrict ha had,
    H.lapse_left.restrict ha had H.comparison.left.2.2.1,
    H.lapse_right.restrict ha had H.comparison.right.2.2.1,
    H.radius_left.restrict ha had (H.comparison.left.2.2.2.1.of_le (by norm_num)),
    H.radius_right.restrict ha had (H.comparison.right.2.2.2.1.of_le (by norm_num)),
    H.scalar_left.restrict ha had H.comparison.left.2.2.2.2.1,
    H.scalar_right.restrict ha had H.comparison.right.2.2.2.2.1,
    (fun p hp => H.radius_lower p (hsub hp)),
    (fun p hp => H.lapse_lower_left p (hsub hp)),
    (fun p hp => H.lapse_lower_right p (hsub hp))⟩

end CriticalCollapse.Gt18U

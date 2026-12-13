module

public import CriticalCollapse.Proofs.Gt18p.PastIntegration
public import CriticalCollapse.Proofs.Gt18p.RadiusComparison

@[expose] public section

namespace CriticalCollapse
namespace Gt18p

open Set DoubleNull

/--, with RC as defined at L.74:
two classical `C²` regular-centre solutions in the same diagonal coordinates,
with equal cone traces. The full equations and regularity use the frozen carrier;
the centre equations use the landed GT-04 carrier. Strict radius positivity is
retained explicitly because the weaker GT-04 carrier only needs nonnegativity.
No estimates, flux identities, or uniqueness statements are fields. -/
structure CentreComparison (Λ d : ℝ) (Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ) : Prop where
  left : IsDoubleNullSolution 2 Λ (CentreExt.centreTriangle 0 d) Ω₁ r₁ φ₁
  right : IsDoubleNullSolution 2 Λ (CentreExt.centreTriangle 0 d) Ω₂ r₂ φ₂
  regular_left : BPIds2.RegularCentre Λ (CentreExt.centreTriangle 0 d) Ω₁ r₁ φ₁
  regular_right : BPIds2.RegularCentre Λ (CentreExt.centreTriangle 0 d) Ω₂ r₂ φ₂
  radius_left_positive : ∀ p ∈ CentreExt.centreTriangle 0 d, p.1 < p.2 → 0 < r₁ p
  radius_right_positive : ∀ p ∈ CentreExt.centreTriangle 0 d, p.1 < p.2 → 0 < r₂ p
  same_radius : ∀ t ∈ Icc 0 d, r₁ (0, t) = r₂ (0, t)
  same_logLapse : ∀ t ∈ Icc 0 d, Real.log (Ω₁ (0, t)) = Real.log (Ω₂ (0, t))
  same_scalar : ∀ t ∈ Icc 0 d, φ₁ (0, t) = φ₂ (0, t)

/-- Graph node GT-18p#delta-geometry-log-estimates:
equal logarithmic lapse traces give equal positive squared-lapse traces. -/
theorem CentreComparison.same_squaredLapse {Λ d : ℝ}
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (h : CentreComparison Λ d Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) {t : ℝ} (ht : t ∈ Icc 0 d) :
    Ω₁ (0, t) = Ω₂ (0, t) := by
  have hp : ((0 : ℝ), t) ∈ CentreExt.centreTriangle 0 d := ⟨le_rfl, ht.1, ht.2⟩
  exact Real.log_injOn_pos (h.left.2.2.2.2.2.1 _ hp) (h.right.2.2.2.2.2.1 _ hp)
    (h.same_logLapse t ht)

/-- Graph node GT-18p#flux-identity-and-source:
the exact past-triangle flux identity and the uniform source structure estimate,
with the two regular-centre coefficient estimates used in that structure bound. -/
theorem gt18p_fluxIdentityAndSource {Λ d : ℝ} (hd : 0 < d)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (h : CentreComparison Λ d Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    ∃ C ≥ 0, ∀ u v, (u, v) ∈ CentreExt.centreTriangle 0 d →
      weightedFlux (CentreExt.centreTriangle 0 d) r₁ (delta φ₁ φ₂) u v =
        (∫ x in 0..u, ∫ y in x..v,
          (-partialT (CentreExt.centreTriangle 0 d) r₁ (x, y) *
            partialU (CentreExt.centreTriangle 0 d) (delta φ₁ φ₂) (x, y) *
            partialV (CentreExt.centreTriangle 0 d) (delta φ₁ φ₂) (x, y) +
          (partialU (CentreExt.centreTriangle 0 d) (delta φ₁ φ₂) (x, y) +
            partialV (CentreExt.centreTriangle 0 d) (delta φ₁ φ₂) (x, y)) *
            scalarSource (CentreExt.centreTriangle 0 d) r₁ r₂ φ₂ (x, y))) ∧
      |scalarSource (CentreExt.centreTriangle 0 d) r₁ r₂ φ₂ (u, v)| ≤
        C * (|delta r₁ r₂ (u, v)| +
          |partialT (CentreExt.centreTriangle 0 d) (delta r₁ r₂) (u, v)| +
          r₁ (u, v) * |partialV (CentreExt.centreTriangle 0 d) (delta r₁ r₂) (u, v)|) ∧
      |partialT (CentreExt.centreTriangle 0 d) r₁ (u, v)| ≤ C * r₁ (u, v) ∧
      |partialU (CentreExt.centreTriangle 0 d) φ₂ (u, v) -
        partialV (CentreExt.centreTriangle 0 d) φ₂ (u, v)| ≤ C * r₁ (u, v) := by
  obtain ⟨C, hC, hsource⟩ := gt18p_source_structure hd h.left h.right
    h.regular_left h.regular_right h.radius_left_positive
  refine ⟨C, hC, ?_⟩
  intro u v hp
  exact ⟨gt18p_flux_identity hd h.left h.right
    (fun t ht => h.regular_left.radiusZero t ⟨ht.1, le_rfl, ht.2⟩) h.same_scalar hp,
    hsource (u, v) hp⟩

end Gt18p
end CriticalCollapse

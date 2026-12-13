module

public import CriticalCollapse.Proofs.Gt18Fix.Source
public import CriticalCollapse.Proofs.Gt18Fix.LocalClosure

@[expose] public section

namespace CriticalCollapse.Gt18U

open Set DoubleNull Gt18p

/-- GENERAL-THEORY L.1214: explicit sup bounds for a field and
all its within-domain coordinate derivatives of orders at most two. -/
structure C2Bound (D : Set (ℝ × ℝ)) (K : ℝ) (f : ℝ × ℝ → ℝ) : Prop where
  value : ∀ p ∈ D, |f p| ≤ K
  du : ∀ p ∈ D, |partialU D f p| ≤ K
  dv : ∀ p ∈ D, |partialV D f p| ≤ K
  duu : ∀ p ∈ D, |partialU D (partialU D f) p| ≤ K
  duv : ∀ p ∈ D, |partialU D (partialV D f) p| ≤ K
  dvu : ∀ p ∈ D, |partialV D (partialU D f) p| ≤ K
  dvv : ∀ p ∈ D, |partialV D (partialV D f) p| ≤ K

/-- GENERAL-THEORY L.1210–1214: the two source solutions with a fixed common
radial lower bound near Γ and explicit C² sup bounds. No radius positivity away
from Γ or intermediate energy estimate is included. The frozen lapse variable
is the squared lapse appearing in the double-null equations. -/
structure BoundedComparison (Λ d K c₀ : ℝ)
    (Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ) : Prop where
  source : Gt18Fix.SourceComparison Λ d Ω₁ Ω₂ r₁ r₂ φ₁ φ₂
  lapse_left : C2Bound (CentreExt.centreTriangle 0 d) K Ω₁
  lapse_right : C2Bound (CentreExt.centreTriangle 0 d) K Ω₂
  radius_left : C2Bound (CentreExt.centreTriangle 0 d) K r₁
  radius_right : C2Bound (CentreExt.centreTriangle 0 d) K r₂
  scalar_left : C2Bound (CentreExt.centreTriangle 0 d) K φ₁
  scalar_right : C2Bound (CentreExt.centreTriangle 0 d) K φ₂
  radial_lower : ∃ U : Set (ℝ × ℝ), IsOpen U ∧
    (∀ t, (t, t) ∈ CentreExt.centreTriangle 0 d → (t, t) ∈ U) ∧
    ∀ p ∈ CentreExt.centreTriangle 0 d ∩ U,
      c₀ ≤ partialRho (CentreExt.centreTriangle 0 d) r₁ p ∧
      c₀ ≤ partialRho (CentreExt.centreTriangle 0 d) r₂ p

/-- Graph node GT-18p (GENERAL-THEORY L.1214): the fixed near-centre lower
bound applies at every point of the diagonal, including the vertex. -/
theorem BoundedComparison.radial_at_centre {Λ d K c₀ : ℝ}
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (H : BoundedComparison Λ d K c₀ Ω₁ Ω₂ r₁ r₂ φ₁ φ₂)
    {t : ℝ} (ht : t ∈ Icc 0 d) :
    c₀ ≤ partialRho (CentreExt.centreTriangle 0 d) r₁ (t, t) ∧
      c₀ ≤ partialRho (CentreExt.centreTriangle 0 d) r₂ (t, t) := by
  obtain ⟨U, -, hΓ, hb⟩ := H.radial_lower
  have hp : (t, t) ∈ CentreExt.centreTriangle 0 d := ⟨ht.1, le_rfl, ht.2⟩
  exact hb (t, t) ⟨hp, hΓ t hp⟩

end CriticalCollapse.Gt18U

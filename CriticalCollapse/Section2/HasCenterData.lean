module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import CriticalCollapse.Model.PartialU
public import CriticalCollapse.Model.PartialV
public import CriticalCollapse.Model.CenterLine

@[expose] public section

namespace CriticalCollapse

/-- Definition 2.4: on `D`, the double-null gauge of `(Ω², r, φ)` is centre normalized and the
smooth function `φΓ` represents initial data at the centre: `r ≥ 0` on `D` and `r = 0` exactly on
the centre `Γ = {u = v}`, and at every centre point `(u, u) ∈ D`: `∂_v r = 1/2`, `φ = φΓ(u)`,
`∂_u φ = ∂_v φ = φΓ'(u) / 2`, `Ω² = 1` and `∂_u Ω² = ∂_v Ω² = 0`. -/
def HasCenterData (D : Set (ℝ × ℝ)) (φΓ : ℝ → ℝ) (Ω2 r φ : ℝ × ℝ → ℝ) : Prop :=
  (∀ p ∈ D, 0 ≤ r p ∧ (r p = 0 ↔ p ∈ centerLine)) ∧
  ∀ p ∈ D, p.1 = p.2 →
    partialV D r p = 1 / 2 ∧
    φ p = φΓ p.1 ∧ partialU D φ p = deriv φΓ p.1 / 2 ∧ partialV D φ p = deriv φΓ p.1 / 2 ∧
    Ω2 p = 1 ∧ partialU D Ω2 p = 0 ∧ partialV D Ω2 p = 0

end CriticalCollapse

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.TangentCone.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import CriticalCollapse.Model.PartialU
public import CriticalCollapse.Model.PartialV

@[expose] public section

namespace CriticalCollapse

/-- `(Ω², r, φ)` is a `C^k` solution on `D`, for `k ≥ 2` (the range of paper Definition 2.3), of the
Einstein-scalar field system in double-null coordinates, `g = -Ω² du dv + r² dθ²`: `D` has
unique derivatives within it (so `partialU` and `partialV` are the classical partials), the
squared lapse `Ω2` is positive and `C^k`, the area radius `r` is `C^{k+1}`, the scalar field `φ`
is `C^k`, and the wave equations for `φ`, `r`, `log Ω²` and the two Raychaudhuri equations hold
at every point of `D`. -/
def IsDoubleNullSolution (k : ℕ) (Λ : ℝ) (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ) : Prop :=
  2 ≤ k ∧
  UniqueDiffOn ℝ D ∧
  ContDiffOn ℝ k Ω2 D ∧ ContDiffOn ℝ (k + 1 : ℕ) r D ∧ ContDiffOn ℝ k φ D ∧
  (∀ p ∈ D, 0 < Ω2 p) ∧
  ∀ p ∈ D,
    2 * r p * partialU D (partialV D φ) p =
        -(partialU D r p * partialV D φ p) - partialV D r p * partialU D φ p ∧
    2 * partialU D (partialV D r) p = Λ * Ω2 p * r p ∧
    2 * partialU D (partialV D (fun q => Real.log (Ω2 q))) p =
        -2 * partialU D φ p * partialV D φ p + Λ * Ω2 p ∧
    partialU D (fun q => (Ω2 q)⁻¹ * partialU D r q) p = -((Ω2 p)⁻¹ * r p * partialU D φ p ^ 2) ∧
    partialV D (fun q => (Ω2 q)⁻¹ * partialV D r q) p = -((Ω2 p)⁻¹ * r p * partialV D φ p ^ 2)

end CriticalCollapse

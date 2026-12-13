module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import CriticalCollapse.Model.PartialU
public import CriticalCollapse.Model.PartialV
public import CriticalCollapse.Section3.AlphaC
public import CriticalCollapse.Section4.CurveC

@[expose] public section

namespace CriticalCollapse

/-- The data on the matching curve `𝒞` recalled from Proposition 3.1 at the start of §4 (paper
L.1305–1311, `phi on C`, `du phi on C`, `dv phi on C`, `r on C`, `gamma on C`), with constant
`A`: at every point `(u, v_𝒞(u))` of `𝒞 = curveC c Λ u_in`, with `x = v_𝒞(u)/u`,
`φ = -c log(-u) - 2c log(½(1 + √x)) + O(|u|^{2-α+α/(2c²)})`,
`∂_u φ = -(c/u)(1 - √x) + O(|u|^{1-α+α/(2c²)})`,
`∂_v φ = c/(|v_𝒞(u)| + √(u v_𝒞(u))) + O(|u|^{1-α})`,
`θ² ∂_v r = c²/|v_𝒞(u)| + O(|u|^{2-α} |v_𝒞(u)|⁻¹)`, `r = (v_𝒞(u) - u)/2 + O(|u|³)`,
`∂_u r = -1/2 + O(|u|²)`, `∂_v r = 1/2 + O(|u|^{2-α})`,
`log γ = log 2 - 2c² log(4√x) + O(|u|^{2-α})`, where `α = alphaC c`, `θ = √r ∂_v φ / ∂_v r`,
`γ = Ω² / ∂_v r`, `A' = B + O(h)` is read as `|A' - B| ≤ A h`, and the partial derivatives are
taken within `D`. -/
noncomputable def HasCurveCData (c Λ uIn : ℝ) (D : Set (ℝ × ℝ)) (A : ℝ)
    (Ω2 r φ : ℝ × ℝ → ℝ) : Prop :=
  let α := alphaC c
  ∀ p ∈ curveC c Λ uIn,
    |φ p - (-c * Real.log (-p.1) - 2 * c * Real.log (1 / 2 * (1 + Real.sqrt (p.2 / p.1))))| ≤
      A * |p.1| ^ (2 - α + α / (2 * c ^ 2)) ∧
    |partialU D φ p - -c / p.1 * (1 - Real.sqrt (p.2 / p.1))| ≤
      A * |p.1| ^ (1 - α + α / (2 * c ^ 2)) ∧
    |partialV D φ p - c / (|p.2| + Real.sqrt (p.1 * p.2))| ≤ A * |p.1| ^ (1 - α) ∧
    |(Real.sqrt (r p) * partialV D φ p / partialV D r p) ^ 2 * partialV D r p -
        (c ^ 2 / |p.2|)| ≤
      A * (|p.1| ^ (2 - α) * |p.2| ^ (-1 : ℝ)) ∧
    |r p - (p.2 - p.1) / 2| ≤ A * |p.1| ^ 3 ∧
    |partialU D r p + 1 / 2| ≤ A * |p.1| ^ 2 ∧
    |partialV D r p - 1 / 2| ≤ A * |p.1| ^ (2 - α) ∧
    |Real.log (Ω2 p / partialV D r p) -
        (Real.log 2 - 2 * c ^ 2 * Real.log (4 * Real.sqrt (p.2 / p.1)))| ≤
      A * |p.1| ^ (2 - α)

end CriticalCollapse

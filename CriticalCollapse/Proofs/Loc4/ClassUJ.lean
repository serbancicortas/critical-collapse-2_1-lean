module

public import Mathlib
public import CriticalCollapse.Model.PartialU
public import CriticalCollapse.Model.PartialV

/-!
# LOC4-UC#class-UJ: the uniqueness class `𝒰_J` (setting L.56–69)

Coordinates are `(ρ, t)` (`t = (u+v)/2`, `ρ = (v−u)/2`); a point is `p = (ρ, t) : ℝ × ℝ`.
Derivatives are the within-set partials on `Δ_J`: `∂_ρ = partialU Δ_J` (first
coordinate) and `∂_t = partialV Δ_J` (second coordinate); `C^k(Δ_J)` is `ContDiffOn ℝ k · Δ_J`.
-/

@[expose] public section

namespace CriticalCollapse
namespace Loc4

open Set

/-- The triangle `Δ_J = {(ρ,t) : 0 ≤ ρ ≤ δ/2, t₀+ρ ≤ t ≤ t₀+δ−ρ}` over
`J = [t₀, t₀+δ]`. -/
def deltaJ (t₀ δ : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ δ / 2 ∧ t₀ + p.1 ≤ p.2 ∧ p.2 ≤ t₀ + δ - p.1}

/-- The centre `Γ = {ρ = 0}`. -/
def centreGamma : Set (ℝ × ℝ) := {p | p.1 = 0}

/-- LOC4-UC#class-UJ: the uniqueness class `𝒰_J` for the
centre-data problem with cosmological constant `Λ` (fixed, `Λ < 0` in the source) and centre
datum `F : J → ℝ`, `J = [t₀, t₀+δ]` (`0 < δ ≤ 1` in the source). It is the set of
`X = (r, ω, φ) ∈ C³(Δ_J) × C²(Δ_J) × C²(Δ_J)` such that
* `r > 0` on `Δ_J ∖ Γ`;
* (ρt 1) `φ_ρρ − φ_tt + (r_ρ/r) φ_ρ = (r_t/r) φ_t` on `Δ_J ∖ Γ`;
* (ρt 2) `r_ρρ − r_tt = 2|Λ| e^ω r` and (ρt 3) `ω_ρρ − ω_tt = φ_t² − φ_ρ² + 2|Λ| e^ω` on `Δ_J`;
* the centre data (L.841–843) `r = 0, ∂_ρ r = 1, ω = ∂_ρ ω = 0, φ = F,
  ∂_ρ φ = 0` on `Γ ∩ Δ_J`. -/
def classUJ (Λ : ℝ) (F : ℝ → ℝ) (t₀ δ : ℝ) :
    Set ((ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)) :=
  {X | let r := X.1; let ω := X.2.1; let φ := X.2.2; let D := deltaJ t₀ δ
    ContDiffOn ℝ 3 r D ∧ ContDiffOn ℝ 2 ω D ∧ ContDiffOn ℝ 2 φ D ∧
    (∀ p ∈ D \ centreGamma, 0 < r p) ∧
    (∀ p ∈ D \ centreGamma,
      partialU D (partialU D φ) p - partialV D (partialV D φ) p
          + (partialU D r p / r p) * partialU D φ p
        = (partialV D r p / r p) * partialV D φ p) ∧
    (∀ p ∈ D, partialU D (partialU D r) p - partialV D (partialV D r) p
        = 2 * |Λ| * Real.exp (ω p) * r p) ∧
    (∀ p ∈ D, partialU D (partialU D ω) p - partialV D (partialV D ω) p
        = partialV D φ p ^ 2 - partialU D φ p ^ 2 + 2 * |Λ| * Real.exp (ω p)) ∧
    (∀ p ∈ D ∩ centreGamma,
      r p = 0 ∧ partialU D r p = 1 ∧ ω p = 0 ∧ partialU D ω p = 0 ∧
        φ p = F p.2 ∧ partialU D φ p = 0)}

end Loc4
end CriticalCollapse

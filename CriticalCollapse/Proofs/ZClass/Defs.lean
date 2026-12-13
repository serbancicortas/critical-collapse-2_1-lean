module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The weighted Hölder class `𝒵` of C3-X §1.2

Source: §1.1 (L.47–56) and §1.2 (L.71–89).

Points of the `(ρ,t)` plane are pairs `p : ℝ × ℝ` with `p.1 = ρ` and `p.2 = t`.
All sup-type quantities (`sup`, Hölder seminorms) are `ℝ≥0∞`-valued suprema, so that they are
defined (possibly `∞`) for every function, exactly as the source's `sup` is. A supremum over an
empty index set is `0`.
-/

@[expose] public section

namespace CriticalCollapse
namespace ZClass

open scoped ENNReal

/--: "with the Euclidean distance in (ρ,t)". The Euclidean distance
`|x - y| = √((ρ_x - ρ_y)² + (t_x - t_y)²)` of two points `x = (ρ_x,t_x)`, `y = (ρ_y,t_y)`.
(Mathlib's `dist` on `ℝ × ℝ` is the sup distance, so the Euclidean one is defined here.) -/
noncomputable def zDist (x y : ℝ × ℝ) : ℝ :=
  Real.sqrt ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2)

/-- (and ): the sideways triangle of the
interval `J = [t₀, t₀+δ]`, `Δ_J = {(ρ,t) : 0 ≤ ρ ≤ δ/2, t₀ + ρ ≤ t ≤ t₀ + δ - ρ}`. -/
def sidewaysTriangle (t₀ δ : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ δ / 2 ∧ t₀ + p.1 ≤ p.2 ∧ p.2 ≤ t₀ + δ - p.1}

/-- (`‖f‖_𝒵 := sup|f| + ⟨f⟩`) and L.62 (`|f|₀`): the sup norm `sup_Ω |f|`
(`ℝ≥0∞`-valued). -/
noncomputable def supNorm (Ω : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ x ∈ Ω, ENNReal.ofReal |f x|

/--: `[f]_β := sup_{x≠y} |f(x) - f(y)| / |x-y|^β` (Euclidean distance, points of
`Ω`). In the source `β = α - 1/2`. -/
noncomputable def holderSemi (β : ℝ) (Ω : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ x ∈ Ω, ⨆ y ∈ Ω, ⨆ (_ : x ≠ y), ENNReal.ofReal (|f x - f y| / zDist x y ^ β)

/--: the weighted seminorm
`[f]_w := sup{ ρ(x)^{1/2} |f(x) - f(y)| / |x-y|^α : x, y ∈ Ω, 0 < |x-y| ≤ ρ(x)/2 }`. -/
noncomputable def weightedSemi (α : ℝ) (Ω : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ x ∈ Ω, ⨆ y ∈ Ω, ⨆ (_ : 0 < zDist x y ∧ zDist x y ≤ x.1 / 2),
    ENNReal.ofReal (x.1 ^ (1 / 2 : ℝ) * |f x - f y| / zDist x y ^ α)

/--: `⟨f⟩ := [f]_β + [f]_w`, with `β := α - 1/2`. -/
noncomputable def zSemi (α : ℝ) (Ω : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) : ℝ≥0∞ :=
  holderSemi (α - 1 / 2) Ω f + weightedSemi α Ω f

/--: `‖f‖_𝒵 := sup|f| + ⟨f⟩`. -/
noncomputable def zNorm (α : ℝ) (Ω : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) : ℝ≥0∞ :=
  supNorm Ω f + zSemi α Ω f

/--: the weighted Hölder class `𝒵(Ω)`: the `f ∈ C⁰(Ω)` with `‖f‖_𝒵 < ∞`.
(The source takes `Ω ⊂ {ρ ≥ 0}` closed; those are hypotheses on `Ω`, imposed where used.) -/
def zClassSet (α : ℝ) (Ω : Set (ℝ × ℝ)) : Set (ℝ × ℝ → ℝ) :=
  {f | ContinuousOn f Ω ∧ zNorm α Ω f < ⊤}

/-- (`|f|_j := max_{|γ|=j} sup|∂^γ f|`) at `j = 1`, on `Ω`, with the within-`Ω`
derivative (classical `C¹` on a closed set):
`|f|₁ = sup_{x ∈ Ω} max(|∂_ρ f(x)|, |∂_t f(x)|)`. -/
noncomputable def c1Semi (Ω : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ x ∈ Ω, ENNReal.ofReal
    (max |fderivWithin ℝ f Ω x ((1 : ℝ), (0 : ℝ))| |fderivWithin ℝ f Ω x ((0 : ℝ), (1 : ℝ))|)

/--: the `ρ`-averages `𝒜_k f(ρ,t) := ∫₀¹ s^k f(sρ,t) ds` (`k ≥ 0` real). -/
noncomputable def rhoAvg (k : ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, s ^ k * f (s * p.1, p.2)

/-- Sup norm of a function of one variable on `J` (`‖G‖₀` in C3X-END). -/
noncomputable def supNorm1 (J : Set ℝ) (G : ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ u ∈ J, ENNReal.ofReal |G u|

/-- Hölder seminorm of a function of one variable on `J`:
`[G]_β = sup_{u≠v ∈ J} |G(u) - G(v)| / |u-v|^β` (`G ∈ C^β(J)`). -/
noncomputable def holderSemi1 (β : ℝ) (J : Set ℝ) (G : ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ u ∈ J, ⨆ v ∈ J, ⨆ (_ : u ≠ v), ENNReal.ofReal (|G u - G v| / |u - v| ^ β)

/--: the arcsine averages
`T_a[G](ρ,t) := (1/π) ∫_{-1}^{1} s^a G(t+ρs) (1-s²)^{-1/2} ds`. -/
noncomputable def arcsineAvg (a : ℕ) (G : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 / Real.pi) * ∫ s in (-1 : ℝ)..1, s ^ a * G (p.2 + p.1 * s) * (1 - s ^ 2) ^ (-(1 / 2 : ℝ))

end ZClass
end CriticalCollapse

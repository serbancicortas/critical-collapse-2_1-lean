module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.Compact
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Order.CompletePartialOrder

/-!
# Vertex-weighted regularity classes `𝒴¹_α`, `𝒴_α`, `𝒴³_α` on `[0, ℓ]`

Function spaces of §1.1–1.2 (L.97, L.101–108),
 §1.1 (L.82–88) §1.3(a)
(L.87–92). The vertex is `0` and `x` is the distance to it.

Conventions: `C^k([0,ℓ])` is `ContDiffOn ℝ k f (Icc 0 ℓ)`, and the derivatives are the
within-domain derivatives `iteratedDerivWithin j f (Icc 0 ℓ)`. Norms follow: `‖·‖_C^k` is the *maximum* of the sup-norms of the derivatives of order `≤ k`.
All suprema are `sSup` of sets of reals; class membership includes boundedness of the relevant
set, so the `sSup` is the genuine supremum.
-/

@[expose] public section

namespace CriticalCollapse
namespace YClass

open Set

/-- The sup-norm `‖F‖ = ‖F‖_(C⁰([0,ℓ])) = sup_(x ∈ [0,ℓ]) |F x|`
(used for `‖f‴‖` at L.107 and `‖h⁗‖` at). -/
noncomputable def supNorm (ℓ : ℝ) (F : ℝ → ℝ) : ℝ :=
  sSup ((fun x => |F x|) '' Icc 0 ℓ)

/-- The set whose supremum is `‖f‖_(C^k([0,ℓ]))`: all values `|f^((j))(x)|`, `j ≤ k`,
`x ∈ [0,ℓ]` (within-domain derivatives). -/
def ckSet (k : ℕ) (ℓ : ℝ) (f : ℝ → ℝ) : Set ℝ :=
  {r | ∃ j ≤ k, ∃ x ∈ Icc (0 : ℝ) ℓ, r = |iteratedDerivWithin j f (Icc 0 ℓ) x|}

/-- `‖f‖_(C^k([0,ℓ]))`: the maximum of the sup-norms of all derivatives of order `≤ k`
( "Norms", L.97). -/
noncomputable def ckNorm (k : ℕ) (ℓ : ℝ) (f : ℝ → ℝ) : ℝ :=
  sSup (ckSet k ℓ f)

/-- The set of vertex-weighted difference quotients of the `m`-th derivative on `[0,ℓ]`:
`x^½|f^((m))(x) − f^((m))(y)| / |x−y|^α` over `0 < x ≤ ℓ`, `y ∈ [0,ℓ]`, `0 < |x−y| ≤ x/2`.
For `m = 2 m = 1`;
for `m = 3`. -/
def wSet (m : ℕ) (α ℓ : ℝ) (f : ℝ → ℝ) : Set ℝ :=
  {r | ∃ x y : ℝ, 0 < x ∧ x ≤ ℓ ∧ 0 ≤ y ∧ y ≤ ℓ ∧ 0 < |x - y| ∧ |x - y| ≤ x / 2 ∧
    r = x ^ (1 / 2 : ℝ) *
      |iteratedDerivWithin m f (Icc 0 ℓ) x - iteratedDerivWithin m f (Icc 0 ℓ) y| /
        |x - y| ^ α}

/-- The vertex-weighted seminorm of order `m` (supremum of `wSet m α ℓ f`). -/
noncomputable def wSemi (m : ℕ) (α ℓ : ℝ) (f : ℝ → ℝ) : ℝ :=
  sSup (wSet m α ℓ f)

/-- `[f]_𝒴` of the vertex-weighted cone class `𝒴_α([0,ℓ])` ( (b),
L.101–103): `sup( x^½|f″(x) − f″(y)| / |x−y|^α : 0 < x ≤ ℓ, y ∈ [0,ℓ], 0 < |x−y| ≤ x/2 )`. -/
noncomputable def ySemi (α ℓ : ℝ) (f : ℝ → ℝ) : ℝ :=
  wSemi 2 α ℓ f

/-- Membership `f ∈ 𝒴_α([0,ℓ]) f ∈ C²([0,ℓ])` and
`[f]_𝒴 < ∞` (the weighted quotient set is bounded above). -/
def MemY (α ℓ : ℝ) (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 f (Icc 0 ℓ) ∧ BddAbove (wSet 2 α ℓ f)

/-- `‖f‖_𝒴 := ‖f‖_(C²([0,ℓ])) + [f]_𝒴`. -/
noncomputable def yNorm (α ℓ : ℝ) (f : ℝ → ℝ) : ℝ :=
  ckNorm 2 ℓ f + ySemi α ℓ f

/-- `[f]_𝒴¹`:
`sup( x^½|f′(x) − f′(y)| / |x−y|^α : 0 < x ≤ ℓ, 0 < |x−y| ≤ x/2 )` (with `y ∈ [0,ℓ]`, the
domain of `f`). -/
noncomputable def y1Semi (α ℓ : ℝ) (f : ℝ → ℝ) : ℝ :=
  wSemi 1 α ℓ f

/-- Membership `f ∈ 𝒴¹_α([0,ℓ]) f ∈ C¹([0,ℓ])` with `[f]_𝒴¹ < ∞`. -/
def MemY1 (α ℓ : ℝ) (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 f (Icc 0 ℓ) ∧ BddAbove (wSet 1 α ℓ f)

/-- `‖f‖_𝒴¹ := ‖f‖_C¹ + [f]_𝒴¹`. -/
noncomputable def y1Norm (α ℓ : ℝ) (f : ℝ → ℝ) : ℝ :=
  ckNorm 1 ℓ f + y1Semi α ℓ f

/-- `[f]_𝒴³` ( (a), L.87–89):
`sup( x^½|f‴(x) − f‴(y)| / |x−y|^α : 0 < x ≤ ℓ, |x−y| ≤ x/2 )` (with `y ∈ [0,ℓ]`). The source
writes `|x−y| ≤ x/2`; the pair `x = y` contributes `0/0`, so we take `0 < |x−y|` as in
`𝒴_α` (L.103 of); identifies the seminorm with
that of `f′ ∈ 𝒴_α`. -/
noncomputable def y3Semi (α ℓ : ℝ) (f : ℝ → ℝ) : ℝ :=
  wSemi 3 α ℓ f

/-- Membership `f ∈ 𝒴³_α([0,ℓ]) f ∈ C³([0,ℓ])` with
`[f]_𝒴³ < ∞`. -/
def MemY3 (α ℓ : ℝ) (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 3 f (Icc 0 ℓ) ∧ BddAbove (wSet 3 α ℓ f)

/-- `‖f‖_𝒴³ := ‖f‖_C³ + [f]_𝒴³`. -/
noncomputable def y3Norm (α ℓ : ℝ) (f : ℝ → ℝ) : ℝ :=
  ckNorm 3 ℓ f + y3Semi α ℓ f

/-- The set of `γ`-Hölder quotients of `F` on `[0,ℓ]`. -/
def holderSet (γ ℓ : ℝ) (F : ℝ → ℝ) : Set ℝ :=
  {r | ∃ x ∈ Icc (0 : ℝ) ℓ, ∃ y ∈ Icc (0 : ℝ) ℓ, x ≠ y ∧ r = |F x - F y| / |x - y| ^ γ}

/-- The `γ`-Hölder seminorm `[F]_γ` on `[0,ℓ]`. -/
noncomputable def holderSemi (γ ℓ : ℝ) (F : ℝ → ℝ) : ℝ :=
  sSup (holderSet γ ℓ F)

/-- Membership `f ∈ C^(2,γ)([0,ℓ])`: `f ∈ C²([0,ℓ])` and `[f″]_γ < ∞`
. -/
def MemC2Holder (γ ℓ : ℝ) (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 f (Icc 0 ℓ) ∧ BddAbove (holderSet γ ℓ (iteratedDerivWithin 2 f (Icc 0 ℓ)))

/-- The chaining constant `c₁ := 2^(−α)/(1 − 2^(−β))`, `β = α − ½`. -/
noncomputable def yc1 (α : ℝ) : ℝ :=
  (2 : ℝ) ^ (-α) / (1 - (2 : ℝ) ^ (-(α - 1 / 2)))

/-- The Hölder constant `c₂ := max(1, 2^(1+β)c₁)`, `β = α − ½`. -/
noncomputable def yc2 (α : ℝ) : ℝ :=
  max 1 ((2 : ℝ) ^ (1 + (α - 1 / 2)) * yc1 α)

end YClass
end CriticalCollapse

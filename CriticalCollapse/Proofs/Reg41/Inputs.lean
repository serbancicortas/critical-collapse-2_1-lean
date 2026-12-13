module

public import CriticalCollapse.Model.IsDoubleNullSolution
public import CriticalCollapse.Proofs.B0.Regions

@[expose] public section

/-!
Input carrier for B0-REG41 (DEPGRAPH node B0-REG41 SOURCE_HYPOTHESES).
Everything is in the chart `(u,V)`: the region `ℛ^II` is the image `toUV n '' regionII n Λ uIn`
of the landed `(u,v)`-chart carrier (B0-REGIONS), and `C₀⁻ = coneC0minus uIn` is already in
`(u,V)`.  No premise constrains the values of `Ω2`, `r`, `φ` on `C₀⁻` (repair of D1/D2).
-/

namespace CriticalCollapse
namespace B0

open Set

/-- The ordered pure-V coordinate partial word of length `j`, formed with the chart-domain
within derivative `partialV`.  This is the literal `d_V^j f` convention in
BRANCH-ZERO L.302-326 and L.329-358. -/
noncomputable def reg41PureVWord (D : Set (ℝ × ℝ)) : ℕ → (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ)
  | 0, f => f
  | j + 1, f => partialV D (reg41PureVWord D j f)

/-- Source inputs (Q0), (Q1') of B0-REG41 (DEPGRAPH B0-REG41
SOURCE_HYPOTHESES; supplied by B0-IN41 (IN41-a,b)), in the chart `(u,V)` with
`ℛ^II = toUV n '' regionII n Λ uIn`:
* `smoothSolution`: (Q0), `(Ω̄², r, φ)` is a `C^∞` solution (every `C^k`, `k ≥ 2`, frozen
  `IsDoubleNullSolution`, which includes `Ω̄² > 0`) on `ℛ^II`;
* `radiusLowerBoundOnRectangles`: (Q0), `r` has a positive lower bound on each
  `[u_in, u₁] × [V₁, 0)`, `u₁ < 0`, `V₁ ∈ (V_𝒞(u₁), 0)` (half-open: no constraint on `C₀⁻`);
* `pureVExtensions`: (Q1'), the six clauses `∂_V^j φ`, `∂_V^j log Ω̄²` (`j = 1,2,3`) extend
  continuously from `ℛ^II` to `ℛ^II ∪ C₀⁻`. -/
structure Reg41Inputs (n : ℕ) (Λ uIn : ℝ) (Ω2 r φ : ℝ × ℝ → ℝ) : Prop where
  smoothSolution : ∀ k : ℕ, 2 ≤ k →
    IsDoubleNullSolution k Λ (toUV n '' regionII n Λ uIn) Ω2 r φ
  radiusLowerBoundOnRectangles : ∀ u1 : ℝ, u1 < 0 → ∀ V1 ∈ Ioo (b0VC n Λ u1) 0,
    ∃ c : ℝ, 0 < c ∧ ∀ p ∈ Icc uIn u1 ×ˢ Ico V1 0, c ≤ r p
  pureVExtensions : ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
    (∃ F : ℝ × ℝ → ℝ,
      ContinuousOn F (toUV n '' regionII n Λ uIn ∪ coneC0minus uIn) ∧
        EqOn F (reg41PureVWord (toUV n '' regionII n Λ uIn) j φ) (toUV n '' regionII n Λ uIn)) ∧
    (∃ F : ℝ × ℝ → ℝ,
      ContinuousOn F (toUV n '' regionII n Λ uIn ∪ coneC0minus uIn) ∧
        EqOn F (reg41PureVWord (toUV n '' regionII n Λ uIn) j (fun p => Real.log (Ω2 p)))
          (toUV n '' regionII n Λ uIn))

end B0
end CriticalCollapse

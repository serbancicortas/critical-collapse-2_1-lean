module

public import CriticalCollapse.Model.IsDoubleNullSolution
public import CriticalCollapse.Proofs.Loc4b.C3xGC

@[expose] public section

namespace CriticalCollapse.CtxHol

open Set CentreExt Loc4b ZClass
open scoped ENNReal

/-- The order-`j` pointwise derivative size, as the finite maximum over
all coordinate words. Derivatives are
within the closed domain. Coordinates on this carrier are `(rho,t)`. -/
noncomputable def pointDerivativeSize (j : ℕ) (D : Set (ℝ × ℝ))
    (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ≥0∞ :=
  ⨆ d : Fin j → Bool, ENNReal.ofReal |((List.ofFn d).foldr (fun b g => pd D b g) f) p|

/-- The sup norm of the order-`j` derivative family. Source: and L.480 (`k_Q` bounds the displayed derivative sups). -/
noncomputable def derivativeSup (j : ℕ) (D : Set (ℝ × ℝ))
    (f : ℝ × ℝ → ℝ) : ℝ≥0∞ := ⨆ p ∈ D, pointDerivativeSize j D f p

/-- The node's low-order size assumption, in the source's `(rho,t)`
coordinates and Euclidean metric. Source:.
The actual PDE remains the frozen double-null solution predicate on `Q`. -/
def BaseBounds (Λ r₀ k : ℝ) (Q : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ) : Prop :=
  let D := rhoTDomain Q
  let ω := pullbackRhoT (fun p => Real.log (Ω2 p))
  1 ≤ k ∧ |Λ| ≤ k ∧ (∀ p ∈ Q, r₀ ≤ r p) ∧
  derivativeSup 1 D (pullbackRhoT φ) ≤ ENNReal.ofReal k ∧
  derivativeSup 1 D ω ≤ ENNReal.ofReal k ∧
  derivativeSup 1 D (pullbackRhoT r) ≤ ENNReal.ofReal k ∧
  derivativeSup 2 D (pullbackRhoT r) ≤ ENNReal.ofReal k ∧
  supNorm Q r ≤ ENNReal.ofReal k ∧
  supNorm Q (fun p => Real.exp |Real.log (Ω2 p)|) ≤ ENNReal.ofReal k

/-- The six tangential edge Holder seminorms `E_1`. Source:
. Pure edge derivatives are within the closed edge intervals. -/
noncomputable def edgeOne (α u₀ u₁ v₀ v₁ : ℝ) (Ω2 r φ : ℝ × ℝ → ℝ) : ℝ≥0∞ :=
  let I := Icc u₀ u₁
  let J := Icc v₀ v₁
  holderSemi1 α I (iteratedDerivWithin 1 (fun u => φ (u, v₀)) I) +
  holderSemi1 α J (iteratedDerivWithin 1 (fun v => φ (u₀, v)) J) +
  holderSemi1 (α - 1 / 2) I (iteratedDerivWithin 1 (fun u => Real.log (Ω2 (u, v₀))) I) +
  holderSemi1 (α - 1 / 2) J (iteratedDerivWithin 1 (fun v => Real.log (Ω2 (u₀, v))) J) +
  holderSemi1 (α - 1 / 2) I (iteratedDerivWithin 2 (fun u => r (u, v₀)) I) +
  holderSemi1 (α - 1 / 2) J (iteratedDerivWithin 2 (fun v => r (u₀, v)) J)

/-- The six tangential edge sups `S_2`. Source:. -/
noncomputable def edgeTwoSup (u₀ u₁ v₀ v₁ : ℝ) (Ω2 r φ : ℝ × ℝ → ℝ) : ℝ≥0∞ :=
  let I := Icc u₀ u₁
  let J := Icc v₀ v₁
  supNorm1 I (iteratedDerivWithin 2 (fun u => φ (u, v₀)) I) +
  supNorm1 J (iteratedDerivWithin 2 (fun v => φ (u₀, v)) J) +
  supNorm1 I (iteratedDerivWithin 2 (fun u => Real.log (Ω2 (u, v₀))) I) +
  supNorm1 J (iteratedDerivWithin 2 (fun v => Real.log (Ω2 (u₀, v))) J) +
  supNorm1 I (iteratedDerivWithin 3 (fun u => r (u, v₀)) I) +
  supNorm1 J (iteratedDerivWithin 3 (fun v => r (u₀, v)) J)

/-- The six tangential edge Holder seminorms `E_2`. Source:
, with the same closed-edge convention as `edgeOne`. -/
noncomputable def edgeTwo (α u₀ u₁ v₀ v₁ : ℝ) (Ω2 r φ : ℝ × ℝ → ℝ) : ℝ≥0∞ :=
  let I := Icc u₀ u₁
  let J := Icc v₀ v₁
  holderSemi1 α I (iteratedDerivWithin 2 (fun u => φ (u, v₀)) I) +
  holderSemi1 α J (iteratedDerivWithin 2 (fun v => φ (u₀, v)) J) +
  holderSemi1 (α - 1 / 2) I (iteratedDerivWithin 2 (fun u => Real.log (Ω2 (u, v₀))) I) +
  holderSemi1 (α - 1 / 2) J (iteratedDerivWithin 2 (fun v => Real.log (Ω2 (u₀, v))) J) +
  holderSemi1 (α - 1 / 2) I (iteratedDerivWithin 3 (fun u => r (u, v₀)) I) +
  holderSemi1 (α - 1 / 2) J (iteratedDerivWithin 3 (fun v => r (u₀, v)) J)

/-- The interior Holder quantity at level `j=1,2`. It uses the finite derivative-family size and the source's Euclidean `(rho,t)` distance. -/
noncomputable def interiorHolder (j : ℕ) (α : ℝ) (Q : Set (ℝ × ℝ))
    (Ω2 r φ : ℝ × ℝ → ℝ) : ℝ≥0∞ :=
  let D := rhoTDomain Q
  c3xHolderDerivativeSize j α D (pullbackRhoT φ) +
  c3xHolderDerivativeSize j (α - 1 / 2) D (pullbackRhoT (fun p => Real.log (Ω2 p))) +
  c3xHolderDerivativeSize (j + 1) (α - 1 / 2) D (pullbackRhoT r)

/-- The interior top-order sup `T_Q := sup_Q (|d²phi|+|d²omega|+|d³r|)`.
Source:. The finite maxima are taken pointwise before the spatial supremum. -/
noncomputable def interiorTwoSup (Q : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ) : ℝ≥0∞ :=
  let D := rhoTDomain Q
  ⨆ p ∈ D, pointDerivativeSize 2 D (pullbackRhoT φ) p +
    pointDerivativeSize 2 D (pullbackRhoT (fun p => Real.log (Ω2 p))) p +
    pointDerivativeSize 3 D (pullbackRhoT r) p

/-- The complete short-side CTX-HOL contract.
The constants precede alpha, every rectangle, every solution and every edge datum.
They are therefore uniform in all those objects, as CONSTANT_SCOPE requires.
Uniformity over `|Lambda| ≤ LambdaBar` makes the allowed magnitude dependence explicit. -/
def Contract (Λbar r₀ k : ℝ) : Prop :=
  ∃ C_H1 C_H2 : ℝ, 0 ≤ C_H1 ∧ 0 ≤ C_H2 ∧
    ∀ Λ : ℝ, |Λ| ≤ Λbar →
    ∀ α : ℝ, 1 / 2 < α → α < 1 →
    ∀ u₀ v₀ a b : ℝ, 0 < a → a ≤ 1 → 0 < b → b ≤ 1 →
    ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    let Q := Icc u₀ (u₀ + a) ×ˢ Icc v₀ (v₀ + b)
    IsDoubleNullSolution 2 Λ Q Ω2 r φ → BaseBounds Λ r₀ k Q Ω2 r φ →
      interiorHolder 1 α Q Ω2 r φ ≤ ENNReal.ofReal C_H1 *
        (1 + edgeOne α u₀ (u₀ + a) v₀ (v₀ + b) Ω2 r φ) ∧
      interiorTwoSup Q Ω2 r φ ≤ ENNReal.ofReal C_H2 *
        (1 + edgeTwoSup u₀ (u₀ + a) v₀ (v₀ + b) Ω2 r φ) ∧
      interiorHolder 2 α Q Ω2 r φ ≤ ENNReal.ofReal C_H2 *
        (1 + edgeTwoSup u₀ (u₀ + a) v₀ (v₀ + b) Ω2 r φ +
          edgeTwo α u₀ (u₀ + a) v₀ (v₀ + b) Ω2 r φ)

/-- The long-side extension of CTX-HOL. For a fixed
bound `ell` on `a+b`, the constants precede both side lengths and depend only on
`(r0,k_Q,LambdaBar,ell)`. This records every clause of the source's longer-side remark. -/
def LongContract (Λbar r₀ k ell : ℝ) : Prop :=
  ∃ C_H1 C_H2 : ℝ, 0 ≤ C_H1 ∧ 0 ≤ C_H2 ∧
    ∀ Λ : ℝ, |Λ| ≤ Λbar →
    ∀ α : ℝ, 1 / 2 < α → α < 1 →
    ∀ u₀ v₀ a b : ℝ, 0 < a → 0 < b → a+b ≤ ell →
    ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    let Q := Icc u₀ (u₀+a) ×ˢ Icc v₀ (v₀+b)
    IsDoubleNullSolution 2 Λ Q Ω2 r φ → BaseBounds Λ r₀ k Q Ω2 r φ →
      interiorHolder 1 α Q Ω2 r φ ≤ ENNReal.ofReal C_H1 *
        (1 + edgeOne α u₀ (u₀+a) v₀ (v₀+b) Ω2 r φ) ∧
      interiorTwoSup Q Ω2 r φ ≤ ENNReal.ofReal C_H2 *
        (1 + edgeTwoSup u₀ (u₀+a) v₀ (v₀+b) Ω2 r φ) ∧
      interiorHolder 2 α Q Ω2 r φ ≤ ENNReal.ofReal C_H2 *
        (1 + edgeTwoSup u₀ (u₀+a) v₀ (v₀+b) Ω2 r φ +
          edgeTwo α u₀ (u₀+a) v₀ (v₀+b) Ω2 r φ)

end CriticalCollapse.CtxHol

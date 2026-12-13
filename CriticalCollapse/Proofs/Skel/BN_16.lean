module

public import CriticalCollapse.Proofs.BnChainC.D6RadialParametrization
public import CriticalCollapse.Proofs.BnChainA.LandedJacobian
public import CriticalCollapse.Proofs.RiiEps.BackgroundClosed

@[expose] public section

namespace CriticalCollapse.Skel

open Set Function B0 B0ChainB BnChainA BnChainB Elem

set_option autoImplicit false

/-- The first three within-interval scalar jets converge at the zero member at rate ε. -/
def BN_16 : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (Λ : ℝ), Λ < 0 →
    ∀ CE ≥ (1 : ℝ),
    let κ₁ := min 1 (kappaLN n (b0c n) Λ / (2 * CE)) * (4 : ℝ)^(-(b0c n ^ 2 + 2))
    ∀ uIn ∈ Ioo (-1 : ℝ) 0, ∀ V₀ > 0, ∀ V₆ ∈ Ioc 0 V₀,
    ∀ Ωb rb φb : ℝ × ℝ → ℝ,
    let VSharp := min (κ₁ * V₀ / 2) V₆
    let rIn := rb (uIn, VSharp / 2)
    let I := Icc 0 rIn
    let J := Icc 0 (rb (uIn, V₀))
    let φ₀ := initialScalar n uIn V₀ rb φb
    0 < rIn → rIn < rb (uIn, V₀) → ContDiffOn ℝ 3 φ₀ J →
    ∀ εFam > 0, ∀ (K : ℝ → ℝ → ℝ) (r φ : ℝ → ℝ × ℝ → ℝ),
      let T := bnTildeV n uIn V₀ Ωb rb
      let X := fun ε => K ε (invFunOn (T ε) (Icc 0 V₀) VSharp)
      let Jε := fun ε => Icc 0 (r ε (uIn, X ε))
      let d := fun ε => coneDatum uIn uIn (X ε) (r ε) (φ ε)
      (∀ ε ∈ Ioo 0 εFam, rIn < r ε (uIn, X ε) ∧ ContDiffOn ℝ 3 (d ε) (Jε ε)) →
      (∃ C > 0, ∀ ε ∈ Ioo 0 εFam,
        Jε ε ⊆ J ∧ ∀ ρ ∈ Jε ε, ∀ i : ℕ, i ≤ 2 →
          |iteratedDerivWithin i (d ε) (Jε ε) ρ -
            iteratedDerivWithin i (RiiEps.backgroundConeData n uIn V₀ rb φb) J ρ| ≤ C * ε) →
      ∃ C > 0, ∀ ε ∈ Ioo 0 εFam, ∀ i : ℕ, i ≤ 2 → ∀ ρ ∈ I,
        |iteratedDerivWithin i (d ε) I ρ - iteratedDerivWithin i φ₀ I ρ| ≤ C * ε

end CriticalCollapse.Skel

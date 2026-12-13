module

public import CriticalCollapse.Proofs.RiiEps.BackgroundCarrier
public import CriticalCollapse.Proofs.BnChainA.LandedJacobian
public import CriticalCollapse.Proofs.BnChainB.EqualRadius

@[expose] public section

namespace CriticalCollapse.Skel

open Set Function B0 BnChainA BnChainB Elem
open scoped BigOperators

set_option autoImplicit false

def P_main_noncollapsing_proposition_convergence_on_c_in : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (Λ : ℝ), Λ < 0 →
  ∀ CE ≥ (1 : ℝ), ∀ uIn ∈ Ioo (-1 : ℝ) 0, ∀ V₀ > 0, ∀ V₆ ∈ Ioc 0 V₀,
  ∀ Ωbg rbg φbg : ℝ × ℝ → ℝ,
  let κ := kappaLN n (b0c n) Λ
  let κ₁ := min 1 (κ / (2 * CE)) * (4 : ℝ)^(-(b0c n ^ 2 + 2))
  let VSharp := min (κ₁ * V₀ / 2) V₆
  let rIn := rbg (uIn, VSharp / 2)
  let J := Icc 0 (rbg (uIn, V₀))
  let f := RiiEps.backgroundConeData n uIn V₀ rbg φbg
  ContDiffOn ℝ 2 f J →
  ∀ (K : ℝ → ℝ → ℝ) (r φ : ℝ → ℝ × ℝ → ℝ),
  let T := bnTildeV n uIn V₀ Ωbg rbg
  let X := fun ε => K ε (invFunOn (T ε) (Icc 0 V₀) VSharp)
  let Jε := fun ε => Icc 0 (r ε (uIn, X ε))
  let fε := fun ε => coneDatum uIn uIn (X ε) (r ε) (φ ε)
  ∀ εI εS₁ εS₂ εE εR ε₂ : ℝ,
  0 < εI → 0 < εS₁ → 0 < εS₂ → 0 < εE → 0 < εR → 0 < ε₂ →
  let εStar := min (min 1 (eps1 uIn)) (min (min εI εS₁) (min (min εS₂ εE) εR))
  (∃ C > 0, ∀ ε ∈ Ioo 0 εStar,
    Jε ε ⊆ J ∧ ∀ ρ ∈ Jε ε, ∀ i : ℕ, i ≤ 2 →
      |iteratedDerivWithin i (fε ε) (Jε ε) ρ - iteratedDerivWithin i f J ρ| ≤ C * ε) →
  (∀ ε ∈ Ioo 0 εStar, ContDiffOn ℝ 3 (fε ε) (Jε ε)) →
  0 < rIn → (∀ ε ∈ Ioo 0 εStar, ε ≤ ε₂ → rIn < r ε (uIn, X ε)) →
  ∃ C > 0, ∀ ε ∈ Ioo 0 (min εStar ε₂),
    let I := Icc 0 rIn
    ∀ ρ ∈ I,
      (∑ i ∈ Finset.range 3,
        |iteratedDerivWithin i (fε ε) I ρ - iteratedDerivWithin i f I ρ|) ≤ C * ε

end CriticalCollapse.Skel

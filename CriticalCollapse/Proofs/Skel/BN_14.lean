module

public import CriticalCollapse.Proofs.BnChainC.D6RadialParametrization
public import CriticalCollapse.Proofs.BnChainC.Family
public import CriticalCollapse.Proofs.BnChainA.LandedJacobian

@[expose] public section

namespace CriticalCollapse.Skel

open Set Function B0 B0ChainB BnChainA BnChainC Elem

set_option autoImplicit false

/-- Classical closed-interval regularity of every member of the negative family. -/
def BN_14 : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (Λ : ℝ), Λ < 0 →
    ∀ CE ≥ (1 : ℝ),
    let κ₁ := min 1 (kappaLN n (b0c n) Λ / (2 * CE)) * (4 : ℝ)^(-(b0c n ^ 2 + 2))
    ∀ uIn ∈ Ioo (-1 : ℝ) 0, ∀ V₀ > 0, ∀ V₆ ∈ Ioc 0 V₀,
    ∀ Ωb rb φb : ℝ × ℝ → ℝ,
    let VSharp := min (κ₁ * V₀ / 2) V₆
    let rIn := rb (uIn, VSharp / 2)
    let I := Icc 0 rIn
    let φ₀ := initialScalar n uIn V₀ rb φb
    0 < rIn → ContDiffOn ℝ 3 φ₀ I →
    ∀ εFam > 0, ∀ (K : ℝ → ℝ → ℝ) (r φ : ℝ → ℝ × ℝ → ℝ),
      let T := bnTildeV n uIn V₀ Ωb rb
      let X := fun ε => K ε (invFunOn (T ε) (Icc 0 V₀) VSharp)
      let R := fun ε ξ => r ε (uIn, ξ)
      let J := fun ε => Icc uIn (X ε)
      let ξ := fun ε => invFunOn (R ε) (J ε)
      (∀ ε ∈ Ioo 0 εFam,
        ContDiffOn ℝ 3 (fun v => φ ε (uIn, v)) (J ε) ∧
        derivWithin (R ε) (J ε) uIn = 1 / 2) →
      (∀ ε ∈ Ioo 0 εFam,
        rIn < R ε (X ε) ∧ ContDiffOn ℝ 4 (ξ ε) (Icc 0 (R ε (X ε))) ∧
        MapsTo (ξ ε) I (J ε) ∧
        ∀ ρ ∈ I, 0 < derivWithin (ξ ε) (Icc 0 (R ε (X ε))) ρ) →
      let family := negativeFamily (fun ε v => φ ε (uIn, v)) ξ φ₀
      ∀ lam ∈ Ioc (-εFam) 0, ContDiffOn ℝ 3 (family lam) I

end CriticalCollapse.Skel

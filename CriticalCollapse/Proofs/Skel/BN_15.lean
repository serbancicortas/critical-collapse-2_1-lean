module

public import CriticalCollapse.Proofs.BnChainA.LandedJacobian
public import CriticalCollapse.Proofs.BnChainB.EqualRadius
public import CriticalCollapse.Proofs.BnChainC.Family
public import CriticalCollapse.Proofs.B0ChainB.Chain
public import CriticalCollapse.Proofs.YClass.Defs

@[expose] public section

namespace CriticalCollapse.Skel

open Set Function B0 B0ChainB BnChainA BnChainB BnChainC Elem

set_option autoImplicit false

def BN_15 : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (Λ : ℝ), Λ < 0 →
  ∀ CE ≥ (1 : ℝ), ∀ uIn ∈ Ioo (-1 : ℝ) 0, ∀ V₀ > 0, ∀ V₆ ∈ Ioc 0 V₀,
  ∀ Ωbg rbg φbg : ℝ × ℝ → ℝ,
    let κ := kappaLN n (b0c n) Λ
    let κ₁ := min 1 (κ / (2 * CE)) * (4 : ℝ)^(-(b0c n ^ 2 + 2))
    let VSharp := min (κ₁ * V₀ / 2) V₆
    let rIn := rbg (uIn, VSharp / 2)
    let I := Icc 0 rIn
    let φ₀ := initialScalar n uIn V₀ rbg φbg
    0 < rIn → ∀ εFam > 0,
    ∀ (K : ℝ → ℝ → ℝ) (r φ : ℝ → ℝ × ℝ → ℝ),
    let T := bnTildeV n uIn V₀ Ωbg rbg
    let X := fun ε => K ε (invFunOn (T ε) (Icc 0 V₀) VSharp)
    let Jε := fun ε => Icc 0 (r ε (uIn, X ε))
    let d := fun ε => coneDatum uIn uIn (X ε) (r ε) (φ ε)
    let ξ := fun ε => invFunOn (fun v => r ε (uIn, v)) (Icc uIn (X ε))
    let family := negativeFamily (fun ε v => φ ε (uIn, v)) ξ φ₀
    (∀ ε ∈ Ioo 0 εFam, rIn < r ε (uIn, X ε)) →
    (∃ B > 0, ∀ ε ∈ Ioo 0 εFam,
      ∀ j ∈ Icc (1 : ℕ) 3, ∀ ρ ∈ Jε ε,
        |iteratedDerivWithin j (d ε) (Jε ε) ρ| ≤ B) →
    (∃ C > 0, ∀ ε ∈ Ioo 0 εFam, ∀ ρ ∈ Jε ε,
      |d ε ρ - φ₀ ρ| ≤ C * ε) →
    (∀ lam ∈ Ioc (-εFam) 0, ContDiffOn ℝ 3 (family lam) I) →
    ∃ M : ℝ, ∀ lam ∈ Ioc (-εFam) 0,
      YClass.ckNorm 3 rIn (family lam) ≤ M

end CriticalCollapse.Skel

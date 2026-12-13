module

public import CriticalCollapse.Proofs.BnChainA.LandedJacobian
public import CriticalCollapse.Proofs.BnChainB.EqualRadius
public import CriticalCollapse.Proofs.BnChainC.Family
public import CriticalCollapse.Proofs.B0ChainB.Chain
public import CriticalCollapse.Proofs.YClass.Defs

@[expose] public section

namespace CriticalCollapse.Skel

open Set Filter Topology Function B0 B0ChainB BnChainA BnChainB BnChainC Elem

set_option autoImplicit false

def BN_REG : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (Λ : ℝ), Λ < 0 →
  ∀ CE ≥ (1 : ℝ), ∀ uIn ∈ Ioo (-1 : ℝ) 0, ∀ V₀ > 0, ∀ V₆ ∈ Ioc 0 V₀,
  ∀ Ωbg rbg φbg : ℝ × ℝ → ℝ,
    let κ := kappaLN n (b0c n) Λ
    let κ₁ := min 1 (κ / (2 * CE)) * (4 : ℝ)^(-(b0c n ^ 2 + 2))
    let VSharp := min (κ₁ * V₀ / 2) V₆
    let rIn := rbg (uIn, VSharp / 2)
    let I := Icc 0 rIn
    0 < rIn →
    ∀ (ε₂ ε₃ εStar εMG U_F : ℝ) (extra : List ℝ),
    let εFam := familyThreshold (eps1 uIn) ε₂ ε₃ εStar εMG (1 / Real.logb 2 (1 / U_F)) extra
    0 < εFam →
    ∀ (K : ℝ → ℝ → ℝ) (r φ : ℝ → ℝ × ℝ → ℝ),
    let T := bnTildeV n uIn V₀ Ωbg rbg
    let X := fun ε => K ε (invFunOn (T ε) (Icc 0 V₀) VSharp)
    let ξ := fun ε => invFunOn (fun v => r ε (uIn, v)) (Icc uIn (X ε))
    let φ₀ := initialScalar n uIn V₀ rbg φbg
    let d := fun ε => coneDatum uIn uIn (X ε) (r ε) (φ ε)
    let family := negativeFamily (fun ε v => φ ε (uIn, v)) ξ φ₀
    (∀ lam ∈ Ioc (-εFam) 0, ContDiffOn ℝ 3 (family lam) I) →
    (∃ M : ℝ, ∀ lam ∈ Ioc (-εFam) 0, YClass.ckNorm 3 rIn (family lam) ≤ M) →
    (∃ C > 0, ∀ ε ∈ Ioo 0 εFam, ∀ i : ℕ, i ≤ 2 → ∀ ρ ∈ I,
      |iteratedDerivWithin i (d ε) I ρ - iteratedDerivWithin i φ₀ I ρ| ≤ C * ε) →
    (∀ ε₀ ∈ Ioo 0 εFam,
      Tendsto (fun ε => YClass.ckNorm 2 rIn (d ε - d ε₀)) (𝓝[Ioo 0 εFam] ε₀) (𝓝 0)) →
    (∀ lam ∈ Ioc (-εFam) 0, ContDiffOn ℝ 3 (family lam) I) ∧
    (∃ M : ℝ, ∀ lam ∈ Ioc (-εFam) 0, YClass.ckNorm 3 rIn (family lam) ≤ M) ∧
    ∀ lam₀ ∈ Ioc (-εFam) 0,
      Tendsto (fun lam => YClass.ckNorm 2 rIn (family lam - family lam₀))
        (𝓝[Ioc (-εFam) 0] lam₀) (𝓝 0)

end CriticalCollapse.Skel

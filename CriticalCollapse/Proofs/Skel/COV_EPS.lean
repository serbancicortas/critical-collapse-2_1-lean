module

public import CriticalCollapse.Proofs.BnChainA.LandedJacobian
public import CriticalCollapse.Proofs.BnChainB.EqualRadius
public import CriticalCollapse.Proofs.BnChainC.Family
public import CriticalCollapse.Proofs.CovRootB.EpsilonAssembly
public import CriticalCollapse.Proofs.FrontierBP.Background

@[expose] public section

namespace CriticalCollapse.Skel

open Set Function B0 B0ChainB BnChainA BnChainB BnChainC Elem FrontierBP

set_option autoImplicit false

/-- The common threshold and both induced branches at the selected covering cone. -/
def COV_EPS : Prop :=
  ∀ (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0),
    let c := b0c n
    let κ := kappaLN n c Λ
    ∀ η ∈ Ioc (0 : ℝ) (min (1 / (4 * (n : ℝ))) ((2 - alphaC c) / 4)),
    ∀ CE ≥ (1 : ℝ), ∀ CI Cd Cc εMG : ℝ,
    0 < CI → 0 < Cd → 0 < Cc → 0 < εMG →
    ∀ uIn₀ ∈ Ioo (-1 : ℝ) 0, ∀ V₀ > 0, ∀ V₆ ∈ Ioc 0 V₀,
    ∀ Ωbg rbg φbg : ℝ × ℝ → ℝ,
    IsB0Background n Λ κ CE CI uIn₀ V₀ Ωbg rbg φbg →
    let κ₁ := min 1 (κ / (2 * CE)) * (4 : ℝ)^(-(c ^ 2 + 2))
    let VSharp := min (κ₁ * V₀ / 2) V₆
    let VFlat := VSharp / 2
    let r₀ := rbg (uIn₀, VFlat)
    ∀ rIn ∈ Ioo 0 r₀, ∀ u₁ ∈ Ioo uIn₀ 0, rIn = rbg (u₁, VFlat) →
    let ρStar := rbg (u₁, 0)
    let ε₂ := κ * VSharp * |u₁|^(2 * η) / (16 * Cd)
    let ε₃ := κ * VFlat * |u₁|^η / (8 * Cc)
    let hc := b0Par_c_sq_mem n hn
    let UF := R1fu287.r1fU_UF Λ hΛ c (hc.2 hc.1).1 (hc.2 hc.1).2
    let εF := 1 / Real.logb 2 (1 / UF)
    ∀ εStar > 0, ∀ extra : List ℝ, (∀ a ∈ extra, 0 < a) →
    ∀ (K : ℝ → ℝ → ℝ) (r φ : ℝ → ℝ × ℝ → ℝ),
    let e := familyThreshold (eps1 u₁) ε₂ ε₃ εStar εMG εF extra
    let T := bnTildeV n u₁ V₀ Ωbg rbg
    let X := fun ε => K ε (invFunOn (T ε) (Icc 0 V₀) VSharp)
    let ξ := fun ε => invFunOn (fun v => r ε (u₁, v)) (Icc u₁ (X ε))
    (∀ ε ∈ Ioo 0 e,
      MapsTo (ξ ε) (Icc 0 rIn) (Icc u₁ (X ε)) ∧
      ∀ ρ ∈ Icc 0 rIn, r ε (u₁, ξ ε ρ) = ρ) →
    let d := fun ε => coneDatum u₁ u₁ (X ε) (r ε) (φ ε)
    let φ₀ := initialScalar n u₁ V₀ rbg φbg
    let family := CovRootB.family d φ₀ ρStar
    0 < e ∧ e ≤ 1 / 2 ∧ e ≤ eps1 u₁ ∧ e ≤ ε₂ ∧ e ≤ ε₃ ∧
    e ≤ εStar ∧ e ≤ εMG ∧ e ≤ εF ∧
    (∀ a ∈ extra, e ≤ a) ∧
    (∀ lam ∈ Ioo (-e) 0, ∀ ρ ∈ Icc 0 rIn, family lam ρ = φ (-lam) (u₁, ξ (-lam) ρ)) ∧
    family 0 = φ₀ ∧
    (∀ lam : ℝ, 0 ≤ lam → family lam = BpTheta2.family φ₀ ρStar lam)

end CriticalCollapse.Skel

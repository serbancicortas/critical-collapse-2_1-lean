module

public import CriticalCollapse.Proofs.BnChainA.LandedJacobian
public import CriticalCollapse.Proofs.BnChainB.EqualRadius
public import CriticalCollapse.Proofs.BnChainC.Family
public import CriticalCollapse.Proofs.CovRootB.EpsilonAssembly
public import CriticalCollapse.Proofs.FrontierBP.Background
public import CriticalCollapse.Proofs.Bpx292.Family

@[expose] public section

namespace CriticalCollapse.Skel

open Set Function B0 B0x287 B0ChainB BnChainA BnChainB BnChainC Elem FrontierBP

set_option autoImplicit false

/-- Maximal classical developments for the common family on the selected covering cone. -/
def COV_ROOT_exist_maximal : Prop :=
  ∀ (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0),
    let c := b0c n
    ∀ η ∈ Ioc (0 : ℝ) (min (1 / (4 * (n : ℝ))) ((2 - alphaC c) / 4)),
    ∀ κ : ℝ,
    ∀ C CI Cd Cc εMG : ℝ,
    0 < CI → 0 < Cd → 0 < Cc → 0 < εMG →
    ∀ uIn₀ ∈ Ioo (-1 : ℝ) 0, ∀ V₀ > 0,
    ∀ Ωbg rbg φbg : ℝ × ℝ → ℝ,
    IsB0Background n Λ κ C CI uIn₀ V₀ Ωbg rbg φbg →
    let CE := max C (C * (κ / 2))
    let κ₁ := min 1 (κ / (2 * CE)) * (4 : ℝ)^(-(c ^ 2 + 2))
    let V₆ := V₀
    let VSharp := min (κ₁ * V₀ / 2) V₆
    let VFlat := VSharp / 2
    let r₀ := rbg (uIn₀, VFlat)
    ∀ rIn ∈ Ioo 0 r₀, ∀ u₁ ∈ Ioo uIn₀ 0, rIn = rbg (u₁, VFlat) →
    let ρStar := rbg (u₁, 0)
    rIn ∈ Ioc ρStar (rbg (u₁, V₀)) →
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
    let vStar := gaugeF u₁ rbg 0
    IsMaximalDevelopment 3 Λ rIn φ₀ (gaugeD rIn vStar) (gaugeLapse n u₁ V₀ Ωbg rbg)
      (gaugeRadius n u₁ V₀ rbg) (gaugeScalar n u₁ V₀ rbg φbg) →
    (∀ lam ∈ Ioo (-e) 0,
      (∃ (D : Set (ℝ × ℝ)) (Ω R ψ : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ rIn (family lam) D Ω R ψ) ∧
      ∀ (D : Set (ℝ × ℝ)) (Ω R ψ : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ rIn (family lam) D Ω R ψ →
        D = domainOfDependence rIn) →
    (∀ lam ∈ Ioo 0 e, ∃ (D : Set (ℝ × ℝ)) (Ω R ψ : ℝ × ℝ → ℝ),
      IsDevelopment 3 Λ rIn (Bpx292.phiLam φ₀ vStar lam) D Ω R ψ) →
    ∀ lam ∈ Ioo (-e) e, ∃ (D : Set (ℝ × ℝ)) (Ω R ψ : ℝ × ℝ → ℝ),
      IsMaximalDevelopment 3 Λ rIn (family lam) D Ω R ψ

end CriticalCollapse.Skel

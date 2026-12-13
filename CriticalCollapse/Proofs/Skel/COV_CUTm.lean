module

public import CriticalCollapse.Proofs.BnChainC.D6RadialParametrization
public import CriticalCollapse.Proofs.BnChainA.LandedJacobian
public import CriticalCollapse.Proofs.P66ExtA.ExteriorAssembly

@[expose] public section

namespace CriticalCollapse.Skel

open Set Function B0 BnChainA BnChainB Elem Geom P66ExtA

set_option autoImplicit false

/-- The retained negative cone reaches the fixed radius with room on both cones. -/
def COV_CUTm : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (Λ : ℝ), Λ < 0 →
    let c := b0c n
    let q := c^2
    let κ := kappaLN n c Λ
    ∀ η ∈ Ioc (0 : ℝ) (min (1 / (4 * (n : ℝ))) ((2 - alphaC c) / 4)),
    ∀ CE ≥ (1 : ℝ), ∀ Cd > 0, ∀ Cc > 0,
    let κ₁ := min 1 (κ / (2 * CE)) * (4 : ℝ)^(-(q + 2))
    ∀ uIn₀ ∈ Ioo (-1 : ℝ) 0, ∀ V₀ > 0, ∀ V₆ ∈ Ioc 0 V₀,
    ∀ Ωb rb φb : ℝ × ℝ → ℝ,
    IsDoubleNullSolution 3 Λ (b0P n uIn₀ V₀) Ωb rb φb →
    let VSharp := min (κ₁ * V₀ / 2) V₆
    let VFlat := VSharp / 2
    ∀ u₁ ∈ Ioo uIn₀ 0,
      let rIn := rb (u₁, VFlat)
      let μ := (κ / 16) * VSharp * |u₁|^(q + 2)
      let ε₂ := κ * VSharp * |u₁|^(2 * η) / (16 * Cd)
      let ε₃ := κ * VFlat * |u₁|^η / (8 * Cc)
      0 < rIn →
      (∀ p ∈ regionExt u₁ V₀, (κ / 4) * |p.1|^(q + 2) ≤
        partialV (regionExt u₁ V₀) rb p) →
      ∀ εFam > 0, ∀ (K : ℝ → ℝ → ℝ) (Ω r φ : ℝ → ℝ × ℝ → ℝ),
      let T := bnTildeV n u₁ V₀ Ωb rb
      let cut := fun ε w => invFunOn (T ε) (Icc 0 V₀) w
      let X := fun ε => K ε (cut ε VSharp)
      let D := fun ε => kM u₁ (uEps ε) (X ε)
      (∀ ε ∈ Ioo 0 εFam,
        2 * VSharp ≤ T ε V₀ ∧
        u₁ < uEps ε ∧ uEps ε < K ε 0 ∧ K ε 0 < X ε ∧
        IsDoubleNullSolution 3 Λ (D ε) (Ω ε) (r ε) (φ ε) ∧
        r ε (u₁, u₁) = 0 ∧
        (∀ v ∈ Icc u₁ (X ε), 0 < partialV (D ε) (r ε) (u₁, v))) →
      (∀ ε ∈ Ioo 0 εFam, ∀ w ∈ Icc 0 VSharp,
        |r ε (u₁, K ε (cut ε w)) - rb (u₁, w)| ≤ Cd * ε * |u₁|^(q + 2 - 2 * η)) →
      (∀ ε ∈ Ioo 0 εFam,
        |r ε (u₁, K ε 0) - rb (u₁, 0)| ≤ Cc * ε * |u₁|^(q + 2 - η)) →
      ∀ ε ∈ Ioo 0 εFam,
        let R := fun v => r ε (u₁, v)
        let I := Icc u₁ (X ε)
        let J := Icc 0 (R (X ε))
        let ξ := invFunOn R I
        let Wc := 2 * R (uEps ε)
        let W₀ := 2 * R (K ε 0)
        (u₁, X ε) ∈ D ε ∧ 2 * VSharp ≤ T ε V₀ ∧
        (∀ w ∈ Icc 0 VSharp,
          |R (K ε (cut ε w)) - rb (u₁, w)| ≤ Cd * ε * |u₁|^(q + 2 - 2 * η)) ∧
        0 < μ ∧ 2 * μ ≤ rb (u₁, VSharp) - rIn ∧
        (ε ≤ ε₂ → rIn + μ ≤ R (X ε)) ∧
        (κ / 4) * (V₀ - VFlat) * |u₁|^(q + 2) ≤ rb (u₁, V₀) - rIn ∧
        2 * μ ≤ rb (u₁, V₀) - rIn ∧
        (ε ≤ ε₃ → 0 < Wc ∧ Wc < W₀ ∧ W₀ < 2 * rIn) ∧
        ContDiffOn ℝ 4 R I ∧ StrictMonoOn R I ∧ BijOn R I J ∧
        ContDiffOn ℝ 4 ξ J ∧ InvOn ξ R I J ∧
        (ε ≤ ε₂ →
          Icc 0 (rIn + μ) ⊆ J ∧ MapsTo ξ (Icc 0 rIn) I ∧ rIn ∈ interior J ∧
          ContDiffOn ℝ 3 (coneDatum u₁ u₁ (X ε) (r ε) (φ ε)) (Icc 0 rIn))

end CriticalCollapse.Skel

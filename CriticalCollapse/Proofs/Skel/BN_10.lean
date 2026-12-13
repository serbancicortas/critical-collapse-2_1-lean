module

public import CriticalCollapse.Proofs.BnChainC.D6RadialParametrization
public import CriticalCollapse.Proofs.BnChainA.LandedJacobian

@[expose] public section

namespace CriticalCollapse.Skel

open Set Filter Topology Function B0 BnChainA BnChainB Elem Geom
open scoped ContDiff

set_option autoImplicit false

/-- Coordinate comparability, the two D6 radius margins, and the closed inverse chart. -/
def BN_10 : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (Λ : ℝ), Λ < 0 →
    ∀ CE ≥ (1 : ℝ),
    let c := b0c n
    let q := c^2
    let κ := kappaLN n c Λ
    let κ₁ := min 1 (κ / (2 * CE)) * (4 : ℝ)^(-(q + 2))
    ∃ U > 0, U < 1 ∧
    ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0, ∀ V₆ ∈ Ioc 0 V₀,
    ∀ Ωbg rbg φbg : ℝ × ℝ → ℝ,
      let D := b0P n uIn V₀
      let Dext := regionExt uIn V₀
      let c₀ := κ / 4
      IsDoubleNullSolution 3 Λ D Ωbg rbg φbg →
      (∀ p ∈ Dext, c₀ * |p.1|^(q + 2) ≤ partialV Dext rbg p ∧
        Ωbg p ≤ CE * |p.1|^q) →
      (∀ p ∈ Dext, CE⁻¹ * |p.1|^q ≤ Ωbg p ∧
        partialV Dext rbg p ≤ CE * |p.1|^(q + 2)) →
      0 < rbg (uIn, 0) →
      let VSharp := min (κ₁ * V₀ / 2) V₆
      let VFlat := VSharp / 2
      let rIn := rbg (uIn, VFlat)
      let μ := (1 / 2) * c₀ * (VSharp - VFlat) * |uIn|^(q + 2)
      ∀ C > 0,
      let ε₂ := μ / C
      let T := bnTildeV n uIn V₀ Ωbg rbg
      let cut := fun ε w => invFunOn (T ε) (Icc 0 V₀) w
      ∀ (K : ℝ → ℝ → ℝ),
      let X := fun ε => K ε (cut ε VSharp)
      let Dε := fun ε => kM uIn (uEps ε) (X ε)
      ∀ εStar ∈ Ioc (0 : ℝ) 1,
      ∀ Ω r φ : ℝ → ℝ × ℝ → ℝ,
      (∀ ε ∈ Ioo 0 εStar,
        uIn < uEps ε ∧ uIn < X ε ∧
        IsDoubleNullSolution 3 Λ (Dε ε) (Ω ε) (r ε) (φ ε) ∧
        r ε (uIn, uIn) = 0 ∧
        ∀ ξ ∈ Icc uIn (X ε), 0 < partialV (Dε ε) (r ε) (uIn, ξ)) →
      (∀ ε ∈ Ioo 0 εStar, ∀ w ∈ Icc 0 VSharp,
        |r ε (uIn, K ε (cut ε w)) - rbg (uIn, w)| ≤
          C * ε) →
      ∃ κ₂ > 0,
        0 < κ₁ ∧ 0 < rIn ∧ 0 < μ ∧ 0 < ε₂ ∧
        (∀ ε ∈ Ioo 0 εStar, ∀ V ∈ Icc 0 V₀,
          HasDerivWithinAt (T ε) (bnTildeJacobian n uIn V₀ Ωbg rbg ε V) (Icc 0 V₀) V ∧
          derivWithin (T ε) (Icc 0 V₀) V ∈ Icc κ₁ κ₂) ∧
        TendstoUniformlyOn
          (fun ε V => derivWithin (T ε) (Icc 0 V₀) V)
          (fun _ => (4 : ℝ)^(-(q + 2))) (𝓝[>] 0) (Icc 0 V₀) ∧
        (∀ ε ∈ Ioo 0 εStar, ε ≤ ε₂ → rIn + μ ≤ r ε (uIn, X ε)) ∧
        (c₀ * (V₀ - VFlat) * |uIn|^(q + 2) ≤ rbg (uIn, V₀) - rIn ∧
          0 < c₀ * (V₀ - VFlat) * |uIn|^(q + 2)) ∧
        ∀ ε ∈ Ioo 0 (min (min (eps1 uIn) ε₂) εStar),
          let R := fun ξ => r ε (uIn, ξ)
          let I := Icc uIn (X ε)
          let J := Icc 0 (r ε (uIn, X ε))
          let ξ := invFunOn R I
          ContDiffOn ℝ 4 R I ∧ StrictMonoOn R I ∧ BijOn R I J ∧
          Icc 0 (rIn + μ) ⊆ J ∧ ContDiffOn ℝ 4 ξ J ∧ InvOn ξ R I J ∧
          MapsTo ξ (Icc 0 rIn) I ∧
          EqOn (coneDatum uIn uIn (X ε) (r ε) (φ ε))
            (fun ρ => φ ε (uIn, ξ ρ)) (Icc 0 rIn)

end CriticalCollapse.Skel

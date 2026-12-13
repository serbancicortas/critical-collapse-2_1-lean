module

public import CriticalCollapse.Proofs.RiiEps.BackgroundClosed
public import CriticalCollapse.Proofs.RiiEps.FirstStripDomain
public import CriticalCollapse.Proofs.B0x287.Covering
public import CriticalCollapse.Proofs.EpsChainB.Bootstrap
public import CriticalCollapse.Proofs.RrChainC.FirstStripObjects

@[expose] public section

namespace CriticalCollapse.Skel

open Set B0 B0x287 Elem Geom NCData

set_option autoImplicit false

def P_region_ii_epsilon_part_1_proposition_c_in_convergence : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (Λ : ℝ), Λ < 0 →
    let c := b0c n
    let α := alphaC c
    ∃ η₀ > 0, η₀ ≤ (2 - α) / 40 ∧
    ∀ η ∈ Ioc 0 η₀,
    let θ := η / (40 * (n : ℝ))
    ∀ Cr > 0, ∀ Cφ > 0, ∀ C₀ > 0, ∀ CBD > 0,
    ∃ U > 0, U ≤ 1 ∧ ∃ E > 0, E ≤ 1 / (200 * (n : ℝ)^2) ∧
    ∀ uIn ∈ Ico (-U) 0, ∀ Cbg > 0, ∀ d > 0,
    ∃ εin > 0,
      εin ≤ min (min E (eps1 uIn)) (d / (2 * Cr * θ⁻¹ * |uIn|^(c^2 + 2 - θ))) ∧ ∃ C > 0,
    ∀ V₀ > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      let P₀ := b0P n uIn V₀
      let DB := b0D uIn
      let r := rb ∘ toUV n
      let φ := φb ∘ toUV n
      IsDoubleNullSolution 3 Λ P₀ Ωb rb φb →
      HasCenterData DB (phiCenterLog c) (paperLapse n Ωb) r φ →
      let J := Icc 0 (rb (uIn, V₀))
      let f := RiiEps.backgroundConeData n uIn V₀ rb φb
      let r₀ := rb (uIn, 0)
      ContDiffOn ℝ 3 f J →
      (∀ i : ℕ, i ≤ 3 → ∀ ρ ∈ J, |iteratedDerivWithin i f J ρ| ≤ Cbg) →
      (∀ i : ℕ, i ≤ 3 →
        iteratedDerivWithin i f (Icc 0 r₀) r₀ = iteratedDerivWithin i f J r₀ ∧
        iteratedDerivWithin i f (Icc r₀ (rb (uIn, V₀))) r₀ = iteratedDerivWithin i f J r₀) →
      (∀ v ∈ Icc (uIn / 2) 0, d ≤ r (uIn, v) ∧ r (uIn, v) ≤ rb (uIn, V₀) - d) →
      (∀ v ∈ Icc (uIn / 2) 0,
        let p := (uIn, b0Vchart n v)
        0 < partialV P₀ rb p ∧ |partialV P₀ φb p| ≤ Cbg) →
      (∀ v ∈ Ico (uIn / 2) 0,
        f (r (uIn, v)) = φ (uIn, v)) →
      ∀ ε ∈ Ioo 0 εin,
        let S := RrChainC.firstStrip c Λ uIn ε
        let T := EpsChainB.firstStripV n c Λ uIn ε
        let vc := vCurveEps c Λ ε uIn
        let inv := fun p : ℝ × ℝ => (p.1, b0vOfV n p.2)
        ∀ (D : Set (ℝ × ℝ)) (Ωε rε φε : ℝ × ℝ → ℝ),
          S ⊆ D → IsDoubleNullSolution 3 Λ D Ωε rε φε →
          (∀ p ∈ S, 0 < partialV D rε p) →
        let R := rε ∘ inv
        let Φ := φε ∘ inv
        let P := differenceV T n ε Φ (fun p => (1 - ε) * φb p)
        let Dr := BdBondi.radial DB r
        let Drε := BdBondi.radial D rε
        |φε (uIn, vc) - (1 - ε) * φ (uIn, vc)| ≤
          C₀ * ε * r (uIn, vc) * |uIn|^(1 + α / (2 * c^2) - α - 2 * θ) →
        (∀ V, (uIn, V) ∈ T →
          |R (uIn, V) - rb (uIn, V)| ≤ Cr * θ⁻¹ * ε * |uIn|^(c^2 + 2 - θ) ∧
          |P (uIn, V)| ≤ Cφ * θ⁻¹^2 * ε *
            (|uIn|^(c^2 + 1 - 2 * θ) +
              (1 + Real.log (1 / |V|)) * |V|^((n : ℝ) - 1) * |uIn|^(-(1 / 2 : ℝ)))) →
        (∀ v, (uIn, v) ∈ S → ∀ j : ℕ, 1 ≤ j → j ≤ 2 →
          |(Drε^[j]) φε (uIn, v) - (1 - ε) * (Dr^[j]) φ (uIn, v)| ≤
            CBD * (ε * |uIn|^(-(j : ℝ) - η) +
              ε * |b0Vchart n v| * |uIn|^(-10 : ℝ))) →
        let chart := Gt36.bondiMap rε
        let Jε := BondiConv2.fixedUSlice (chart '' S) uIn
        let fε := fun ρ => φε (Function.invFunOn chart S (uIn, ρ))
        Jε ⊆ J ∧ ∀ ρ ∈ Jε, ∀ i : ℕ, i ≤ 2 →
          |iteratedDerivWithin i fε Jε ρ - iteratedDerivWithin i f J ρ| ≤ C * ε

end CriticalCollapse.Skel

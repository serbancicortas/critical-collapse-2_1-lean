module

public import CriticalCollapse.Proofs.RiiEps.BackgroundClosed
public import CriticalCollapse.Proofs.BondiConv2.Formulas
public import CriticalCollapse.Proofs.RrChainB.FirstStripConstructedContract
public import CriticalCollapse.Proofs.Rrx294.CoordinateBounds
public import CriticalCollapse.Proofs.BdFam.Families

@[expose] public section

namespace CriticalCollapse.Skel

open Set B0 B0x287 BdFam Elem Geom Gt36 NCData Rrx294

set_option autoImplicit false

/-- Common-radius scalar convergence on the fixed incoming cone in strip two. -/
def P_region_ii_epsilon_part_2_proposition_c_in_convergence : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (Λ : ℝ), Λ < 0 →
    let c := b0c n
    let α := alphaC c
    ∃ η₀ > 0, η₀ ≤ (2 - α) / 40 ∧
    ∀ η ∈ Ioc 0 η₀,
    let θ := η / (40 * (n : ℝ))
    ∀ κ₁ > (0 : ℝ), ∀ κ₂ ≥ (0 : ℝ), ∀ CG ≥ (1 : ℝ), ∀ Cr > 0, ∀ CBD > 0,
    ∃ U > 0, U ≤ 1 ∧
    ∀ εP1 > (0 : ℝ), ∀ εP4 > (0 : ℝ), ∀ ε₅ > (0 : ℝ),
    ∀ uIn ∈ Ico (-U) 0, ∀ εin > (0 : ℝ), ∀ Cbg > 0, ∀ Ccin > 0, ∀ d > 0,
    let x := |uIn|
    let R := Cr * θ⁻¹ * x^(c^2 + 2 - θ)
    let W := (1 + κ₁⁻¹) * CG * (x^(c^2 + 2) + 1)
    let εRR := min (1 / (200 * (n : ℝ)^2)) (min εP1 (min εP4 ε₅))
    let εCone := min εRR (min εin (min 1 (d / (2 * (R + W + 1)))))
    ∃ C > 0,
    ∀ V₀ > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      let DB := b0P n uIn V₀
      let Dv := b0D uIn
      IsDoubleNullSolution 3 Λ DB Ωb rb φb →
      HasCenterData Dv (phiCenterLog c) (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) →
      let J := Icc 0 (rb (uIn, V₀))
      let r₀ := rb (uIn, 0)
      let f := RiiEps.backgroundConeData n uIn V₀ rb φb
      ContDiffOn ℝ 3 f J →
      (∀ i : ℕ, i ≤ 3 → ∀ ρ ∈ J, |iteratedDerivWithin i f J ρ| ≤ Cbg) →
      (∀ i : ℕ, i ≤ 3 →
        iteratedDerivWithin i f (Icc 0 r₀) r₀ = iteratedDerivWithin i f J r₀ ∧
        iteratedDerivWithin i f (Icc r₀ (rb (uIn, V₀))) r₀ = iteratedDerivWithin i f J r₀) →
      (∀ V ∈ Icc (b0VGamma n uIn) V₀, 0 < partialV DB rb (uIn, V)) →
      ∀ ε ∈ Ioo 0 εCone, ε < eps1 uIn →
        let b := uEps ε
        let vε := epsilonSeam c Λ ε
        let Vε := b0Vchart n vε
        let χ := tildeV ε (c^2) |b| (fun V => bondiGamma DB Ωb rb (b, V))
        let Wε := χ Vε
        let S₁ := RrChainC.firstStrip c Λ uIn ε
        let SB := Icc uIn b ×ˢ Icc Vε 0
        let S₂ := Icc uIn b ×ˢ Icc Wε 0
        uIn < b → b < 0 → Vε < 0 → Wε < 0 →
        |Wε| ≤ ε^2 →
        SB ⊆ DB ∩ closure (interior DB) →
        BijOn χ (Icc Vε 0) (Icc Wε 0) →
        (∀ V ∈ Icc Vε 0,
          let γ := bondiGamma DB Ωb rb (b, V)
          let j := (2 * |b|^(c^2) / γ)^(ε * (2 - ε))
          HasDerivWithinAt χ j (Icc Vε 0) V ∧ j ∈ Icc κ₁ κ₂) →
        (∀ V ∈ Icc Vε 0,
          d ≤ rb (uIn, V) ∧ rb (uIn, V) ≤ rb (uIn, V₀) - d ∧
          partialV DB rb (uIn, V) ≤ CG * (x^(c^2 + 2) + |V|^(2 * (n : ℝ) - 1)) ∧
          |partialV DB φb (uIn, V)| ≤
            CG * (x^(c^2 + 1) + |V|^((n : ℝ) - 1) * x^(-(1 / 2 : ℝ)))) →
        ∀ (D₁ D₂ : Set (ℝ × ℝ)) (Ω₁ r₁ φ₁ Ω₂ r₂ φ₂ : ℝ × ℝ → ℝ),
          S₁ ⊆ D₁ → IsDoubleNullSolution 3 Λ D₁ Ω₁ r₁ φ₁ →
          S₂ ⊆ D₂ ∩ closure (interior D₂) →
          IsDoubleNullSolution 3 Λ D₂ Ω₂ r₂ φ₂ →
          (∀ v, (uIn, v) ∈ S₁ → 0 < partialV D₁ r₁ (uIn, v)) →
          (∀ w ∈ Icc Wε 0,
            let y := x^(c^2 + 2) + |w|^(2 * (n : ℝ) - 1)
            y / CG ≤ partialV D₂ r₂ (uIn, w) ∧ partialV D₂ r₂ (uIn, w) ≤ CG * y ∧
            |partialV D₂ φ₂ (uIn, w)| ≤
              CG * (x^(c^2 + 1) + |w|^((n : ℝ) - 1) * x^(-(1 / 2 : ℝ)))) →
          (∀ u ∈ Icc uIn b,
            r₂ (u, Wε) = r₁ (u, vε) ∧ φ₂ (u, Wε) = φ₁ (u, vε)) →
          |r₁ (uIn, vε) - rb (uIn, Vε)| ≤ R * ε →
          let B₁ := bondiMap r₁
          let J₁ := BondiConv2.fixedUSlice (B₁ '' S₁) uIn
          let f₁ := fun ρ => φ₁ (Function.invFunOn B₁ S₁ (uIn, ρ))
          (J₁ ⊆ J ∧ ∀ ρ ∈ J₁, ∀ i : ℕ, i ≤ 2 →
            |iteratedDerivWithin i f₁ J₁ ρ - iteratedDerivWithin i f J ρ| ≤ Ccin * ε) →
          (∀ V ∈ Icc Vε 0, ∀ j : Fin 2,
            let g := KFamily.scalar j
            |g.value D₂ Ω₂ r₂ φ₂ (uIn, χ V) - g.scale ε * g.value DB Ωb rb φb (uIn, V)| ≤
              CBD * (ε * x^(-g.weight - η) + ε * |Wε|^(1 / 2 : ℝ) * x^(-20 : ℝ))) →
          let B₂ := bondiMap r₂
          let J₂ := BondiConv2.fixedUSlice (B₂ '' S₂) uIn
          let f₂ := fun ρ => φ₂ (Function.invFunOn B₂ S₂ (uIn, ρ))
          J₂ ⊆ J ∧ ∀ ρ ∈ J₂, ∀ i : ℕ, i ≤ 2 →
            |iteratedDerivWithin i f₂ J₂ ρ - iteratedDerivWithin i f J ρ| ≤ C * ε

end CriticalCollapse.Skel

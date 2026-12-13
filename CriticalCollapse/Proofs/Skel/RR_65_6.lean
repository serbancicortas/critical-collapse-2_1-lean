module

public import CriticalCollapse.Proofs.RrChainB.FirstStripConstructedContract
public import CriticalCollapse.Proofs.Rrx294.CoordinateBounds
public import CriticalCollapse.Proofs.BdFam.Families

@[expose] public section

namespace CriticalCollapse.Skel

open Set B0 B0x287 BdFam Elem NCData Gt36 Rrx294

set_option autoImplicit false

/-- The six second-strip families at the same spacetime label, with the
square root of the full renormalized strip width in the four weighted remainders. -/
def RR_65_6 : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (Λ : ℝ), Λ < 0 →
  ∀ (η : ℝ), 0 < η →
  ∀ KV ≥ (1 : ℝ), ∀ κ₁ > (0 : ℝ), ∀ κ₂ ≥ (0 : ℝ), ∀ C₄ > 0, ∀ C₆ > 0,
    let c := b0c n
    let α := alphaC c
    ∃ U > 0, U ≤ 1 ∧ ∃ ε₅ > 0, ∃ C > 0,
    ∀ εP1 > (0 : ℝ), ∀ εP4 > (0 : ℝ),
    let εRR := min (1 / (200 * (n : ℝ)^2)) (min εP1 (min εP4 ε₅))
    ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      let DB := b0P n uIn V₀
      let Dv := b0D uIn
      let Ω := paperLapse n Ωb
      let r := rb ∘ toUV n
      let φ := φb ∘ toUV n
      IsDoubleNullSolution 3 Λ DB Ωb rb φb →
    ∀ ε ∈ Ioc 0 εRR, ε < eps1 uIn →
      let I := Icc uIn (uEps ε)
      let vε := epsilonSeam c Λ ε
      let Vε := b0Vchart n vε
      let γ := fun V => bondiGamma DB Ωb rb (uEps ε, V)
      let χ := tildeV ε (c^2) |uEps ε| γ
      let Wε := χ Vε
      let S₁ := RrChainC.firstStrip c Λ uIn ε
      let SB := I ×ˢ Icc Vε 0
      let S₂ := I ×ˢ Icc Wε 0
      ∀ (D₁ D₂ : Set (ℝ × ℝ)) (Ω₁ r₁ φ₁ Ω₂ r₂ φ₂ : ℝ × ℝ → ℝ),
      S₁ ⊆ D₁ →
      IsDoubleNullSolution 3 Λ D₁ Ω₁ r₁ φ₁ →
      IsDoubleNullSolution 2 Λ D₂ Ω₂ r₂ φ₂ →
      SB ⊆ DB ∩ closure (interior DB) →
      S₂ ⊆ D₂ ∩ closure (interior D₂) →
      MapsTo χ (Icc Vε 0) (Icc Wε 0) →
      (∀ V ∈ Icc Vε 0,
        let J := (2 * |uEps ε|^(c^2) / γ V)^(ε * (2 - ε))
        HasDerivWithinAt χ J (Icc Vε 0) V ∧ J ∈ Icc κ₁ κ₂) →
      (|Vε| ≤ KV * |uEps ε|^(1 / (n : ℝ)) ∧
        |Vε|^n ≤ 2 * KV^n * |uEps ε|^((c^2 + 2) / 2) ∧
        |Vε|^(2 * n) ≤ 4 * KV^(2 * n) * |uEps ε|^(c^2 + 2) ∧
        |Wε| ≤ κ₂ * |Vε|) →
      let f := fun q : KFamily => q.value DB Ωb rb φb
      let f₂ := fun q : KFamily => q.value D₂ Ω₂ r₂ φ₂
      let diff := fun (q : KFamily) (u V : ℝ) =>
        f₂ q (u, χ V) - q.scale ε * f q (u, V)
      let dg := fun (u V : ℝ) =>
        bondiGammabar D₂ r₂ (u, χ V) - bondiGammabar DB rb (u, V)
      let dn := fun (u V : ℝ) =>
        partialU D₂ φ₂ (u, χ V) - (1 - ε) * partialU DB φb (u, V)
      (∀ u ∈ I, ∀ q : KFamily,
        f q (u, Vε) = q.value Dv Ω r φ (u, vε) ∧
        f₂ q (u, Wε) = q.value D₁ Ω₁ r₁ φ₁ (u, vε) ∧
        |q.value D₁ Ω₁ r₁ φ₁ (u, vε) - q.scale ε * q.value Dv Ω r φ (u, vε)| ≤
          C₄ * (ε * |u|^(-q.weight - η) + ε * |Vε| * |u|^(-10 : ℝ))) →
      (∀ u ∈ I, ∀ q : KFamily, ∀ V ∈ Icc Vε 0,
        |diff q u V| ≤ |diff q u Vε| +
          (∫ W in Wε..χ V, |partialV D₂ (f₂ q) (u, W)|) +
          (∫ Z in Vε..V, |partialV DB (f q) (u, Z)|)) →
      (∀ u ∈ I, ∀ q : KFamily,
        (∀ W ∈ Icc Wε 0, |partialV D₂ (f₂ q) (u, W)| ≤ C₆ * |u|^(-20 : ℝ)) ∧
        (∀ V ∈ Icc Vε 0, |partialV DB (f q) (u, V)| ≤ C₆ * |u|^(-20 : ℝ))) →
      (∀ u ∈ I, ∀ V ∈ Icc Vε 0, |dg u V| ≤ (C₄ + 1) * ε * |u|^(2 - η)) →
      (∀ u ∈ I, ∀ V ∈ Icc Vε 0, |dn u V| ≤ (C₄ + 1) * ε * |u|^(1 - α - η)) →
      ∀ u ∈ I, ∀ V ∈ Icc Vε 0,
        (∀ q : KFamily, |diff q u V| ≤ C *
          (ε * |u|^(-q.weight - η) + ε * |Wε|^(1/2 : ℝ) * |u|^(-20 : ℝ))) ∧
        |dg u V| ≤ C * ε * |u|^(2 - η) ∧
        |dn u V| ≤ C * ε * |u|^(1 - α - η)

end CriticalCollapse.Skel

module

public import CriticalCollapse.Proofs.RrChainB.FirstStripConstructedContract
public import CriticalCollapse.Proofs.Rrx294.CoordinateBounds
public import CriticalCollapse.Proofs.BdBondi.Identities
public import CriticalCollapse.Proofs.BdSmall2.BdSmall

@[expose] public section

namespace CriticalCollapse.Skel

open Set B0 B0x287 Elem NCData Gt36 Rrx294

set_option autoImplicit false

/-- The paired null-scalar derivative difference on the closed second strip, including the zero ray. -/
def BD_NPHI : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (Λ : ℝ), Λ < 0 →
  ∀ (η : ℝ), 0 ≤ η →
  ∀ KV ≥ (1 : ℝ), ∀ κ₂ ≥ (0 : ℝ), ∀ C₄ > 0, ∀ B ≥ (1 : ℝ), ∀ Cr ≥ (1 : ℝ),
    let c := b0c n
    let α := alphaC c
    let C₁₀ := 1 + B^2 * Cr
    let C₁₁ := 2 * C₁₀ * (1 + κ₂)^(2 * n)
    let C₁₂ := C₁₁ * (KV + 2 * KV^n + 4 * KV^(2 * n))
    let E := min (1 / 16) (BdSmall2.epsBarSup (1 / (n : ℝ)) C₁₂)
    ∀ ε ∈ Ioc 0 E, ∀ uIn ∈ Ico (-1 : ℝ) 0, ∀ V₀ > 0,
    ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      let DB := b0P n uIn V₀
      let Dv := b0D uIn
      let φ := φb ∘ toUV n
      let I := Icc uIn (uEps ε)
      let vε := epsilonSeam c Λ ε
      let Vε := b0Vchart n vε
      let χ := tildeV ε (c^2) |uEps ε| (fun V => bondiGamma DB Ωb rb (uEps ε, V))
      let Wε := χ Vε
      IsDoubleNullSolution 3 Λ DB Ωb rb φb →
      ∀ (D₁ D₂ : Set (ℝ × ℝ)) (Ω₂ φ₁ r₂ φ₂ : ℝ × ℝ → ℝ),
      IsDoubleNullSolution 2 Λ D₂ Ω₂ r₂ φ₂ →
      MapsTo χ (Icc Vε 0) (Icc Wε 0) →
      let SB := I ×ˢ Icc Vε 0
      let S₂ := I ×ˢ Icc Wε 0
      SB ⊆ DB ∩ closure (interior DB) →
      S₂ ⊆ D₂ ∩ closure (interior D₂) →
      (|Vε| ≤ KV * |uEps ε|^(1 / (n : ℝ)) ∧
        |Vε|^n ≤ 2 * KV^n * |uEps ε|^((c^2 + 2) / 2) ∧
        |Vε|^(2 * n) ≤ 4 * KV^(2 * n) * |uEps ε|^(c^2 + 2) ∧
        |Wε| ≤ κ₂ * |Vε|) →

      (∀ p ∈ SB,
        |partialV DB (partialU DB φb) p| ≤
          B * (|p.1|^(c^2) + |p.2|^(n - 1) * |p.1|^(-(3 / 2 : ℝ)))) →
      (∀ p ∈ S₂,
        let x := |p.1|
        let w := |p.2|
        x / Cr ≤ r₂ p ∧ r₂ p ≤ Cr * x ∧
        |partialU D₂ r₂ p| ≤ B ∧ |partialU D₂ φ₂ p| ≤ B * x^(-1 : ℝ) ∧
        0 < partialV D₂ r₂ p ∧
        partialV D₂ r₂ p ≤ B * (x^(c^2 + 2) + w^(2 * (n : ℝ) - 1)) ∧
        |partialV D₂ φ₂ p| ≤ B * (x^(c^2 + 1) + w^(n - 1) * x^(-(1 / 2 : ℝ)))) →
      (∀ u ∈ I,
        partialU DB φb (u, Vε) = partialU Dv φ (u, vε) ∧
        partialU D₂ φ₂ (u, Wε) = partialU D₁ φ₁ (u, vε) ∧
        |partialU D₁ φ₁ (u, vε) - (1 - ε) * partialU Dv φ (u, vε)| ≤
          C₄ * ε * |u|^(1 - α - η)) →
      ∀ u ∈ I, ∀ V ∈ Icc Vε 0,
        |partialU D₂ φ₂ (u, χ V) - (1 - ε) * partialU DB φb (u, V)| ≤
          (C₄ + 1) * ε * |u|^(1 - α - η)

end CriticalCollapse.Skel

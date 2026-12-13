module

public import CriticalCollapse.Proofs.RrChainB.FirstStripConstructedContract
public import CriticalCollapse.Proofs.Rrx294.CoordinateBounds
public import CriticalCollapse.Proofs.BdBondi.Identities
public import CriticalCollapse.Proofs.BdSmall2.BdSmall

@[expose] public section

namespace CriticalCollapse.Skel

open Set B0 B0x287 Elem NCData Gt36 Rrx294

set_option autoImplicit false

/-- The paired gamma-bar difference on the closed second strip, including the zero ray. -/
def BD_GBAR : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (Λ : ℝ), Λ < 0 →
  ∀ (η : ℝ), 0 ≤ η →
  ∀ KV ≥ (1 : ℝ), ∀ κ₂ ≥ (0 : ℝ), ∀ C₄ > 0, ∀ B ≥ (1 : ℝ), ∀ Cr ≥ (1 : ℝ),
    let c := b0c n
    let C₉ := 1 + |Λ| * B * Cr
    let E := min (1 / 16) (BdSmall2.epsBarSup (1 / (2 * (n : ℝ))) (C₉ * (κ₂ + 1) * KV))
    ∀ ε ∈ Ioc 0 E, ∀ uIn ∈ Ico (-1 : ℝ) 0, ∀ V₀ > 0,
    ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      let DB := b0P n uIn V₀
      let Dv := b0D uIn
      let r := rb ∘ toUV n
      let I := Icc uIn (uEps ε)
      let vε := epsilonSeam c Λ ε
      let Vε := b0Vchart n vε
      let χ := tildeV ε (c^2) |uEps ε| (fun V => bondiGamma DB Ωb rb (uEps ε, V))
      let Wε := χ Vε
      IsDoubleNullSolution 3 Λ DB Ωb rb φb →
      ∀ (D₁ D₂ : Set (ℝ × ℝ)) (Ω₂ r₁ r₂ φ₂ : ℝ × ℝ → ℝ),
      IsDoubleNullSolution 2 Λ D₂ Ω₂ r₂ φ₂ →
      MapsTo χ (Icc Vε 0) (Icc Wε 0) →
      let SB := I ×ˢ Icc Vε 0
      let S₂ := I ×ˢ Icc Wε 0
      SB ⊆ DB ∩ closure (interior DB) →
      S₂ ⊆ D₂ ∩ closure (interior D₂) →
      |Vε| ≤ KV * |uEps ε|^(1 / (n : ℝ)) →
      |Wε| ≤ κ₂ * |Vε| →

      (∀ p ∈ SB, 0 ≤ rb p ∧ rb p ≤ Cr * |p.1| ∧ Ωb p ≤ B * |p.1|^(c^2)) →
      (∀ p ∈ S₂, |p.1| / Cr ≤ r₂ p ∧ r₂ p ≤ Cr * |p.1| ∧ Ω₂ p ≤ B * |p.1|^(c^2)) →
      (∀ u ∈ I,
        bondiGammabar DB rb (u, Vε) = bondiGammabar Dv r (u, vε) ∧
        bondiGammabar D₂ r₂ (u, Wε) = bondiGammabar D₁ r₁ (u, vε) ∧
        |bondiGammabar D₁ r₁ (u, vε) - bondiGammabar Dv r (u, vε)| ≤
          C₄ * ε * |u|^(2 - η)) →
      ∀ u ∈ I, ∀ V ∈ Icc Vε 0,
        |bondiGammabar D₂ r₂ (u, χ V) - bondiGammabar DB rb (u, V)| ≤
          (C₄ + 1) * ε * |u|^(2 - η)

end CriticalCollapse.Skel

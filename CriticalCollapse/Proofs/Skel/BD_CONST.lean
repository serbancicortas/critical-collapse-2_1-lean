module

public import CriticalCollapse.Proofs.BdFam.Constants
public import CriticalCollapse.Proofs.RrChainB.FirstStripConstructedContract
public import CriticalCollapse.Proofs.Rrx294.CoordinateBounds

@[expose] public section

namespace CriticalCollapse.Skel

open Set B0 BdFam Elem Gt36 Rrx294

set_option autoImplicit false

/-- The common Bondi coefficient and corrected cutoff for the three families. -/
def BD_CONST : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (Λ : ℝ), Λ < 0 → ∀ η : ℝ, 0 < η →
    ∀ (KV κ₂ C₄ C₆ C₈ C₉ C₁₂ εR εS : ℝ),
      1 ≤ KV → 0 ≤ κ₂ → 0 ≤ C₄ → 0 ≤ C₆ →
      1 ≤ C₈ → 1 ≤ C₉ → 1 ≤ C₁₂ → 0 < εR → 0 < εS →
    let εBD := epsilonBD (n : ℝ) η KV κ₂ C₈ C₉ C₁₂
    let εBD' := epsilonBDPrime (n : ℝ) η KV κ₂ C₈ C₉ C₁₂ εR εS
    let CBD := cBD C₄ C₆ κ₂
    0 < CBD ∧ C₄ + c7 C₄ C₆ κ₂ + 1 ≤ CBD ∧ C₄ + 1 ≤ CBD ∧
    0 < εBD' ∧ εBD' ≤ εBD ∧ εBD' ≤ εR ∧ εBD' ≤ εS ∧
    εBD' ≤ 1 / 16 ∧
    εBD' ≤ BdSmall2.epsBarSup (1 / (2 * (n : ℝ))) (KV ^ (1 / 2 : ℝ)) ∧
    εBD' ≤ BdSmall2.epsBarSup (η / (200 * (n : ℝ))) (C₈ * KV) ∧
    εBD' ≤ BdSmall2.epsBarSup (1 / (2 * (n : ℝ))) (C₉ * (κ₂ + 1) * KV) ∧
    εBD' ≤ BdSmall2.epsBarSup (1 / (n : ℝ)) C₁₂ ∧
    ∀ ε ∈ Ioc 0 εBD', ∀ uIn ∈ Ico (-1 : ℝ) 0, ∀ V₀ > 0,
    ∀ (Ωb rb φb : ℝ × ℝ → ℝ) (D₂ : Set (ℝ × ℝ)) (Ω₂ r₂ φ₂ : ℝ × ℝ → ℝ),
      let c := b0c n
      let α := alphaC c
      let DB := b0P n uIn V₀
      let I := Icc uIn (uEps ε)
      let Vε := b0Vchart n (epsilonSeam c Λ ε)
      let χ := tildeV ε (c^2) |uEps ε| (fun V => bondiGamma DB Ωb rb (uEps ε, V))
      let dk := fun (q : KFamily) (u : ℝ) =>
        q.value D₂ Ω₂ r₂ φ₂ (u, 0) - q.scale ε * q.value DB Ωb rb φb (u, 0)
      let dg := fun (u V : ℝ) =>
        bondiGammabar D₂ r₂ (u, χ V) - bondiGammabar DB rb (u, V)
      let dn := fun (u V : ℝ) =>
        partialU D₂ φ₂ (u, χ V) - (1 - ε) * partialU DB φb (u, V)
      (∀ u ∈ I, ∀ q, |dk q u| ≤ (C₄ + c7 C₄ C₆ κ₂ + 1) * ε * |u|^(-q.weight - η)) →
      (∀ u ∈ I, ∀ V ∈ Icc Vε 0, |dg u V| ≤ (C₄ + 1) * ε * |u|^(2 - η)) →
      (∀ u ∈ I, ∀ V ∈ Icc Vε 0, |dn u V| ≤ (C₄ + 1) * ε * |u|^(1 - α - η)) →
      ∀ u ∈ I,
        (∀ q, |dk q u| ≤ CBD * ε * |u|^(-q.weight - η)) ∧
        ∀ V ∈ Icc Vε 0,
          |dg u V| ≤ CBD * ε * |u|^(2 - η) ∧
          |dn u V| ≤ CBD * ε * |u|^(1 - α - η)

end CriticalCollapse.Skel

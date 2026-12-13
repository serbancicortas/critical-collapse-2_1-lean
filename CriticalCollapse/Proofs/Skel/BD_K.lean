module

public import CriticalCollapse.Proofs.RrChainB.FirstStripConstructedContract
public import CriticalCollapse.Proofs.Rrx294.CoordinateBounds
public import CriticalCollapse.Proofs.BdFam.Constants

@[expose] public section

namespace CriticalCollapse.Skel

open Set B0 B0x287 Elem NCData Gt36 Rrx294

open MeasureTheory BdFam

set_option autoImplicit false

/-- The endpoint differences for the eight Bondi k-families, with the K = 100 slope bound. -/
def BD_K : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (Λ : ℝ), Λ < 0 →
  ∀ η ∈ Ioc (0 : ℝ) 1,
  ∀ KV ≥ (1 : ℝ), ∀ κ₂ ≥ (0 : ℝ), ∀ C₄ > 0, ∀ C₆ ≥ (0 : ℝ), ∀ C₈ ≥ (1 : ℝ),
    let c := b0c n
    let E := min (1 / 16) (min
      (BdSmall2.epsBarSup (1 / (2 * (n : ℝ))) (KV^(1 / 2 : ℝ)))
      (BdSmall2.epsBarSup (η / (200 * (n : ℝ))) (C₈ * KV)))
    ∀ ε ∈ Ioc 0 E, ∀ uIn ∈ Ico (-1 : ℝ) 0, ∀ V₀ > 0,
    ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      let DB := b0P n uIn V₀
      let Dv := b0D uIn
      let Ω := paperLapse n Ωb
      let r := rb ∘ toUV n
      let φ := φb ∘ toUV n
      let I := Icc uIn (uEps ε)
      let vε := epsilonSeam c Λ ε
      let Vε := b0Vchart n vε
      let χ := tildeV ε (c^2) |uEps ε| (fun V => bondiGamma DB Ωb rb (uEps ε, V))
      let Wε := χ Vε

      ∀ (D₁ D₂ : Set (ℝ × ℝ)) (Ω₁ r₁ φ₁ Ω₂ r₂ φ₂ : ℝ × ℝ → ℝ),
      Wε ≤ 0 →
      |Vε| ≤ KV * |uEps ε|^(1 / (n : ℝ)) →
      |Wε| ≤ κ₂ * |Vε| →

      let f := fun q : KFamily => q.value DB Ωb rb φb
      let f₂ := fun q : KFamily => q.value D₂ Ω₂ r₂ φ₂
      let diff := fun (q : KFamily) (u V W : ℝ) => f₂ q (u, W) - q.scale ε * f q (u, V)
      (∀ u ∈ I, ∀ q : KFamily,
        f q (u, Vε) = q.value Dv Ω r φ (u, vε) ∧
        f₂ q (u, Wε) = q.value D₁ Ω₁ r₁ φ₁ (u, vε) ∧
        |q.value D₁ Ω₁ r₁ φ₁ (u, vε) - q.scale ε * q.value Dv Ω r φ (u, vε)| ≤
          C₄ * (ε * |u|^(-q.weight - η) + ε * |Vε| * |u|^(-10 : ℝ))) →
      (∀ u ∈ I, ∀ q : KFamily,
        |diff q u 0 0| ≤ |diff q u Vε Wε| +
          (∫ W in Wε..(0 : ℝ), |partialV D₂ (f₂ q) (u, W)|) +
          (∫ V in Vε..(0 : ℝ), |partialV DB (f q) (u, V)|)) →
      (∀ u ∈ I, ∀ q : KFamily,
        (∀ W ∈ Icc Wε 0, |partialV D₂ (f₂ q) (u, W)| ≤ C₆ * |u|^(-100 : ℝ)) ∧
        (∀ V ∈ Icc Vε 0, |partialV DB (f q) (u, V)| ≤ C₆ * |u|^(-100 : ℝ))) →
      (∀ u ∈ I, ∀ q : KFamily,
        |f₂ q (u, 0)| + |f q (u, 0)| ≤ C₈ * |u|^(-q.weight)) →
      ∀ u ∈ I, ∀ q : KFamily,
        |diff q u 0 0| ≤ (C₄ + c7 C₄ C₆ κ₂ + 1) * ε * |u|^(-q.weight - η)

end CriticalCollapse.Skel

module

public import CriticalCollapse.Proofs.RrChainB.FirstStripConstructedContract
public import CriticalCollapse.Proofs.Rrx294.CoordinateBounds
public import CriticalCollapse.Proofs.BdFam.Constants

@[expose] public section

namespace CriticalCollapse.Skel

open Set B0 B0x287 Elem NCData Gt36 Rrx294 BdFam

set_option autoImplicit false

def RR_65_7 : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (Λ : ℝ), Λ < 0 →
    ∀ η ∈ Ioc (0 : ℝ) 1,
    ∀ KV ≥ (1 : ℝ), ∀ κ₂ ≥ (0 : ℝ), ∀ C₄ > 0, ∀ C₆ ≥ (0 : ℝ),
    ∀ C₈ ≥ (1 : ℝ), ∀ B ≥ (1 : ℝ), ∀ Cr ≥ (1 : ℝ),
    ∀ εP₁ > (0 : ℝ), ∀ εP₄ > (0 : ℝ), ∀ εR > (0 : ℝ), ∀ εS > (0 : ℝ),
    let c := b0c n
    let C₉ := 1 + |Λ| * B * Cr
    let C₁₀ := 1 + B^2 * Cr
    let C₁₁ := 2 * C₁₀ * (1 + κ₂)^(2 * n)
    let C₁₂ := C₁₁ * (KV + 2 * KV^n + 4 * KV^(2 * n))
    let εBD' := epsilonBDPrime (n : ℝ) η KV κ₂ C₈ C₉ C₁₂ εR εS
    let εRR := min (1 / (200 * (n : ℝ)^2)) (min εP₁ (min εP₄ εBD'))
    ∀ uRR ∈ Ioc (0 : ℝ) 1, ∀ ε ∈ Ioc 0 εRR, ∀ uIn ∈ Ico (-uRR) 0,
    ε < eps1 uIn →
    ∀ V₀ > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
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
      IsDoubleNullSolution 3 Λ DB Ωb rb φb →
      ∀ (D₁ D₂ : Set (ℝ × ℝ)) (Ω₁ r₁ φ₁ Ω₂ r₂ φ₂ : ℝ × ℝ → ℝ),
      IsDoubleNullSolution 2 Λ D₂ Ω₂ r₂ φ₂ →
      MapsTo χ (Icc Vε 0) (Icc Wε 0) →
      let SB := I ×ˢ Icc Vε 0
      let S₂ := I ×ˢ Icc Wε 0
      SB ⊆ DB ∩ closure (interior DB) →
      S₂ ⊆ D₂ ∩ closure (interior D₂) →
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
      (∀ p ∈ SB, 0 ≤ rb p ∧ rb p ≤ Cr * |p.1| ∧ Ωb p ≤ B * |p.1|^(c^2)) →
      (∀ p ∈ S₂, |p.1| / Cr ≤ r₂ p ∧ r₂ p ≤ Cr * |p.1| ∧ Ω₂ p ≤ B * |p.1|^(c^2)) →
      (∀ u ∈ I,
        bondiGammabar DB rb (u, Vε) = bondiGammabar Dv r (u, vε) ∧
        bondiGammabar D₂ r₂ (u, Wε) = bondiGammabar D₁ r₁ (u, vε) ∧
        |bondiGammabar D₁ r₁ (u, vε) - bondiGammabar Dv r (u, vε)| ≤
          C₄ * ε * |u|^(2 - η)) →
      (∀ u ∈ I, ∀ q : KFamily,
        |diff q u 0 0| ≤ |diff q u Vε Wε| +
          (∫ W in Wε..(0 : ℝ), |partialV D₂ (f₂ q) (u, W)|) +
          (∫ V in Vε..(0 : ℝ), |partialV DB (f q) (u, V)|)) →
      (∀ u ∈ I, ∀ q : KFamily,
        (∀ W ∈ Icc Wε 0, |partialV D₂ (f₂ q) (u, W)| ≤ C₆ * |u|^(-100 : ℝ)) ∧
        (∀ V ∈ Icc Vε 0, |partialV DB (f q) (u, V)| ≤ C₆ * |u|^(-100 : ℝ))) →
      (∀ u ∈ I, ∀ q : KFamily,
        |f₂ q (u, 0)| + |f q (u, 0)| ≤ C₈ * |u|^(-q.weight)) →
      let CBD := cBD C₄ C₆ κ₂
      ∀ u ∈ I,
        (∀ q : KFamily, |diff q u 0 0| ≤ CBD * ε * |u|^(-q.weight - η)) ∧
        |bondiGammabar D₂ r₂ (u, 0) - bondiGammabar DB rb (u, 0)| ≤
          CBD * ε * |u|^(2 - η)

end CriticalCollapse.Skel

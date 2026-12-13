module

public import CriticalCollapse.Proofs.NonColl.WholeConeComparison
public import CriticalCollapse.Proofs.RiiEps.BackgroundClosed
public import CriticalCollapse.Proofs.NCData.Regions
public import CriticalCollapse.Proofs.Rrx294.ParameterCurve

@[expose] public section

namespace CriticalCollapse.Skel

open Set B0 BnChainA Elem NCData Rrx294

set_option autoImplicit false

/-- The four matched regional estimates on the initial cone and the exterior radius error. -/
def BN_05e : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (Λ : ℝ), Λ < 0 →
    let c := b0c n
    ∀ η ∈ Ioc (0 : ℝ) (min (1 / (4 * (n : ℝ))) ((2 - alphaC c) / 4)),
    ∀ uIn ∈ Ioo (-1 : ℝ) 0, ∀ (V₀ VSharp : ℝ), VSharp ∈ Ioo 0 V₀ →
    ∀ Ωb rb φb : ℝ × ℝ → ℝ,
    ∀ (K : ℝ → ℝ → ℝ) (r φ : ℝ → ℝ × ℝ → ℝ),
    ∀ εI εS₁ εS₂ εE εR : ℝ,
      0 < εI → 0 < εS₁ → 0 < εS₂ → 0 < εE → 0 < εR →
    let T := bnTildeV n uIn V₀ Ωb rb
    let VCut := fun ε => Function.invFunOn (T ε) (Icc 0 V₀) VSharp
    let R := fun ε v => r ε (uIn, v)
    let X := fun ε => K ε (VCut ε)
    let J := Icc 0 (rb (uIn, V₀))
    let Jε := fun ε => Icc 0 (R ε (X ε))
    let f := RiiEps.backgroundConeData n uIn V₀ rb φb
    let fε := fun ε ρ => φ ε (uIn, Function.invFunOn (R ε) (Icc uIn (X ε)) ρ)
    let F := fun ε v => if v ≤ uEps ε then v else K ε (b0Vchart n v)
    let ρI := fun ε => R ε (F ε (vCurveEps c Λ ε uIn))
    let ρS := fun ε => R ε (K ε (epsilonVSeam n c Λ ε))
    let ρE := fun ε => R ε (K ε 0)
    let εStar := min (min 1 (eps1 uIn)) (min (min εI εS₁) (min (min εS₂ εE) εR))
    (∀ ε ∈ Ioo 0 εStar,
      0 < ρI ε ∧ ρI ε < ρS ε ∧ ρS ε < ρE ε ∧ ρE ε < R ε (X ε) ∧
      ContDiffOn ℝ 3 (fε ε) (Jε ε)) →
    let estimate := fun (C ε : ℝ) (I : Set ℝ) =>
      I ⊆ J ∧ ∀ ρ ∈ I, ∀ i : ℕ, i ≤ 2 →
        |iteratedDerivWithin i (fε ε) I ρ - iteratedDerivWithin i f J ρ| ≤ C * ε
    (∃ C > 0, ∀ ε ∈ Ioo 0 εI, estimate C ε (Icc 0 (ρI ε))) →
    (∃ C > 0, ∀ ε ∈ Ioo 0 εS₁, estimate C ε (Icc (ρI ε) (ρS ε))) →
    (∃ C > 0, ∀ ε ∈ Ioo 0 εS₂, estimate C ε (Icc (ρS ε) (ρE ε))) →
    (∃ C > 0, ∀ ε ∈ Ioo 0 εE, estimate C ε (Icc (ρE ε) (R ε (X ε)))) →
    let RE := fun ε w => R ε (K ε (Function.invFunOn (T ε) (Icc 0 V₀) w))
    (∃ C > 0, ∀ ε ∈ Ioo 0 εR, ∀ w ∈ Icc 0 VSharp,
      |RE ε w - rb (uIn, w)| ≤ C * ε * |uIn|^(c^2 + 2 - 2 * η)) →
    ∃ C > 0,
      ∀ ε ∈ Ioo 0 εStar,
        estimate C ε (Jε ε) ∧
        ∀ w ∈ Icc 0 VSharp,
          |RE ε w - rb (uIn, w)| ≤ C * ε * |uIn|^(c^2 + 2 - 2 * η)

end CriticalCollapse.Skel

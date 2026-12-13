module

public import CriticalCollapse.Proofs.BnChainC.SourceCentreGeometry
public import CriticalCollapse.Proofs.BnChainA.LandedJacobian

@[expose] public section

namespace CriticalCollapse.Skel

open Set Function B0 BnChainA Elem Geom

set_option autoImplicit false

def BN_21 : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (Λ : ℝ), Λ < 0 →
  ∀ CE ≥ (1 : ℝ), ∀ uIn ∈ Ioo (-1 : ℝ) 0,
  ∀ V₀ > 0, ∀ V₆ ∈ Ioc 0 V₀,
  ∀ Ωbg rbg : ℝ × ℝ → ℝ,
  let q := b0c n ^ 2
  let κ := kappaLN n (b0c n) Λ
  let κ₁ := min 1 (κ / (2 * CE)) * (4 : ℝ)^(-(q + 2))
  let VSharp := min (κ₁ * V₀ / 2) V₆
  let VFlat := VSharp / 2
  let rIn := rbg (uIn, VFlat)
  let μ := (1 / 2) * (κ / 4) * (VSharp - VFlat) * |uIn|^(q + 2)
  (κ / 4) * VFlat * |uIn|^(q + 2) ≤ rIn - rbg (uIn, 0) →
  ∀ η ∈ Ioc 0 ((2 - b0alpha n) / 4), ∀ Cc > 0, ∀ εFam > 0,
  let ε₃ := κ * VFlat * |uIn|^η / (8 * Cc)
  let T := bnTildeV n uIn V₀ Ωbg rbg
  let cut := fun ε => invFunOn (T ε) (Icc 0 V₀) VSharp
  ∀ (K : ℝ → ℝ → ℝ) (r : ℝ → ℝ × ℝ → ℝ),
  let X := fun ε => K ε (cut ε)
  (∀ ε ∈ Ioo 0 εFam,
    uIn < uEps ε ∧ uEps ε < K ε 0 ∧ cut ε ∈ Icc 0 V₀ ∧
    StrictMonoOn (K ε) (Icc 0 (cut ε)) ∧ ContinuousOn (K ε) (Icc 0 (cut ε))) →
  (∀ ε ∈ Ioo 0 εFam,
    let R := fun ξ => r ε (uIn, ξ)
    rIn + μ ≤ R (X ε) ∧ ContDiffOn ℝ 4 R (Icc uIn (X ε)) ∧
      StrictMonoOn R (Icc uIn (X ε)) ∧ R uIn = 0) →
  (∀ ε ∈ Ioo 0 εFam,
    |r ε (uIn, K ε 0) - rbg (uIn, 0)| ≤ Cc * ε * |uIn|^(q + 2 - η)) →
  ∀ ε ∈ Ioo 0 (min εFam ε₃),
    let G := fun ξ => 2 * r ε (uIn, ξ)
    let Wc := G (uEps ε)
    let W₀ := G (K ε 0)
    (0 < Wc ∧ Wc < W₀ ∧ W₀ < 2 * rIn) ∧
    (∀ t ∈ Icc 0 (2 * rIn), Wc < t → (t, t) ∈ CentreExt.centreTriangle Wc (G (X ε))) ∧
    {p : ℝ × ℝ | ∃ t ∈ Icc 0 (2 * rIn), p = (t, t) ∧
      ∃ V ∈ Icc 0 (cut ε), G (K ε V) = t} =
    {p : ℝ × ℝ | p.1 = p.2 ∧ W₀ ≤ p.1 ∧ p.1 ≤ 2 * rIn}

end CriticalCollapse.Skel

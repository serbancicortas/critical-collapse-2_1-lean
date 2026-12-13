module

public import CriticalCollapse.Proofs.BnChainC.GaugeDevelopment
public import CriticalCollapse.Proofs.BnChainA.LandedJacobian

@[expose] public section

namespace CriticalCollapse.Skel

open Set Function B0 BnChainA BnChainB CentreExt Elem Gt36Q.Gluing

set_option autoImplicit false

/-- The common-gauge union of the two identified pieces develops the negative datum on T. -/
def BN_12 : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (Λ : ℝ), Λ < 0 →
    ∀ CE ≥ (1 : ℝ),
    let κ₁ := min 1 (kappaLN n (b0c n) Λ / (2 * CE)) * (4 : ℝ)^(-(b0c n ^ 2 + 2))
    ∀ uIn ∈ Ioo (-1 : ℝ) 0, ∀ V₀ > 0, ∀ V₆ ∈ Ioc 0 V₀,
    ∀ Ωb rb : ℝ × ℝ → ℝ,
    let VSharp := min (κ₁ * V₀ / 2) V₆
    let rIn := rb (uIn, VSharp / 2)
    ∀ εFam > 0, ∀ (K : ℝ → ℝ → ℝ) (Ω r φ : ℝ → ℝ × ℝ → ℝ),
    let T := bnTildeV n uIn V₀ Ωb rb
    let X := fun ε => K ε (invFunOn (T ε) (Icc 0 V₀) VSharp)
    ∀ (family : ℝ → ℝ → ℝ),
    (∀ ε ∈ Ioo 0 εFam,
      EqOn (family (-ε)) (coneDatum uIn uIn (X ε) (r ε) (φ ε)) (Icc 0 rIn)) →
    ∀ ε ∈ Ioo 0 εFam,
      let t := uEps ε
      let cut := invFunOn (T ε) (Icc 0 V₀) VSharp
      let G := fun v => 2 * r ε (uIn, v)
      let I := Icc uIn (X ε)
      let Gi := invFunOn G I
      let g := fun v => 2 * r ε (t, v)
      let gi := invFunOn g (Icc t (X ε))
      let H := G ∘ gi
      let Hi := g ∘ Gi
      let ρ₀ := rb (t, cut)
      let Wc := G t
      let W₀ := G (K ε 0)
      let WEnd := G (X ε)
      let B := centreLeftPiece 0 Wc WEnd
      let F := centreTriangle Wc WEnd
      let ΩB := fun p : ℝ × ℝ =>
        Ω ε (Gi p.1, Gi p.2) / (derivWithin G I (Gi p.1) * derivWithin G I (Gi p.2))
      let rB := fun p : ℝ × ℝ => r ε (Gi p.1, Gi p.2)
      let φB := fun p : ℝ × ℝ => φ ε (Gi p.1, Gi p.2)
      0 < Wc → Wc < W₀ → W₀ < 2 * rIn → 2 * rIn < WEnd →
      IsDoubleNullSolution 3 Λ B ΩB rB φB →
      GluingRegularCentre Λ B ΩB rB →
      (∀ W ∈ Icc 0 (2 * rIn),
        rB (0, W) = W / 2 ∧
        φB (0, W) = coneDatum uIn uIn (X ε) (r ε) (φ ε) (W / 2)) →
      ∀ ΩF rF φF : ℝ × ℝ → ℝ,
        let PF := fun p : ℝ × ℝ => (Hi p.1, Hi p.2)
        let ΩFm := fun p : ℝ × ℝ => ΩF (PF p) /
          (derivWithin H (Icc 0 (2 * ρ₀)) (Hi p.1) *
            derivWithin H (Icc 0 (2 * ρ₀)) (Hi p.2))
        let rFm := rF ∘ PF
        let φFm := φF ∘ PF
        IsDoubleNullSolution 3 Λ F ΩFm rFm φFm →
        GluingRegularCentre Λ F ΩFm rFm →
        (∀ W ∈ Icc Wc WEnd,
          ΩB (Wc, W) = ΩFm (Wc, W) ∧ rB (Wc, W) = rFm (Wc, W) ∧
          φB (Wc, W) = φFm (Wc, W)) →
        let D := domainOfDependence rIn
        ∃ ΩS rS φS : ℝ × ℝ → ℝ,
          EqOn ΩS ΩB (D ∩ B) ∧ EqOn rS rB (D ∩ B) ∧ EqOn φS φB (D ∩ B) ∧
          EqOn ΩS ΩFm (D ∩ F) ∧ EqOn rS rFm (D ∩ F) ∧ EqOn φS φFm (D ∩ F) ∧
          IsDevelopment 3 Λ rIn (family (-ε)) D ΩS rS φS

end CriticalCollapse.Skel

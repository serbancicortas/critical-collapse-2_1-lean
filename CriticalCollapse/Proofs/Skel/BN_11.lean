module

public import CriticalCollapse.Proofs.NonColl.CommonGaugeTransport
public import CriticalCollapse.Proofs.BnChainB.SharedGaugeTrace
public import CriticalCollapse.Proofs.BnChainA.LandedJacobian

@[expose] public section

namespace CriticalCollapse.Skel

open Set Function B0 BnChainA BnChainB DoubleNull Elem Geom Gt36Q.Gluing

set_option autoImplicit false

def BN_11 : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (Λ : ℝ), Λ < 0 →
  ∀ CE ≥ (1 : ℝ), ∀ uIn < (0 : ℝ), ∀ V₀ > 0, ∀ V₆ ∈ Ioc 0 V₀,
  ∀ Ωbg rbg φbg : ℝ × ℝ → ℝ,
  let κ := kappaLN n (b0c n) Λ
  let κ₁ := min 1 (κ / (2 * CE)) * (4 : ℝ)^(-(b0c n ^ 2 + 2))
  let VSharp := min (κ₁ * V₀ / 2) V₆
  let rIn := rbg (uIn, VSharp / 2)
  ∀ εFam > 0, ∀ ε ∈ Ioo 0 εFam,
  let t := uEps ε
  let T := bnTildeV n uIn V₀ Ωbg rbg
  let cut := invFunOn (T ε) (Icc 0 V₀) VSharp
  ∀ (K : ℝ → ℝ) (ΩB rB φB : ℝ × ℝ → ℝ),
  let b := K cut
  let D := kM uIn t b
  let I := Icc uIn b
  let J := Icc t b
  let old := Icc (b0VGamma n t) cut
  uIn < t → t < b → cut ∈ Icc 0 V₀ → 0 < rIn → rIn < rB (uIn, b) →
  IsIncrDiffeoOn 4 K (invFunOn K old) old J →
  IsDoubleNullSolution 3 Λ D ΩB rB φB →
  GluingRegularCentre Λ D ΩB rB →
  (∀ p ∈ D, 0 < partialV D rB p) →
  StrictMonoOn (fun V => rbg (t, V)) (CextO.forwardConeInterval n V₀ ε) →
  (∀ V ∈ old,
    rB (t, K V) = rbg (t, V) ∧ φB (t, K V) = (1 - ε) * φbg (t, V)) →
  let ρ₀ := rbg (t, cut)
  ∀ ΩF rF φF : ℝ × ℝ → ℝ,
  IsDevelopment 3 Λ ρ₀ (CextO.forwardDatum n rbg φbg V₀ ε)
    (domainOfDependence ρ₀) ΩF rF φF →
  let G := fun ξ => 2 * rB (uIn, ξ)
  let Gi := invFunOn G I
  let g := fun ξ => 2 * rB (t, ξ)
  let gi := invFunOn g J
  let H := G ∘ gi
  let Hi := g ∘ Gi
  let Uε := G t
  let PB := fun p : ℝ × ℝ => (Gi p.1, Gi p.2)
  let PF := fun p : ℝ × ℝ => (Hi p.1, Hi p.2)
  let ΩBm := fun p : ℝ × ℝ => ΩB (PB p) /
    (derivWithin G I (Gi p.1) * derivWithin G I (Gi p.2))
  let ΩFm := fun p : ℝ × ℝ => ΩF (PF p) /
    (derivWithin H (Icc 0 (2 * ρ₀)) (Hi p.1) * derivWithin H (Icc 0 (2 * ρ₀)) (Hi p.2))
  let B := centreLeftPiece 0 Uε (G b)
  let F := CentreExt.centreTriangle Uε (G b)
  let d := coneDatum uIn uIn b rB φB
  IsIncrDiffeoOn 4 G Gi I (Icc 0 (G b)) ∧
  IsIncrDiffeoOn 4 g gi J (Icc 0 (2 * ρ₀)) ∧
  IsIncrDiffeoOn 4 H Hi (Icc 0 (2 * ρ₀)) (Icc Uε (G b)) ∧
  G uIn = 0 ∧ H 0 = Uε ∧ H (2 * ρ₀) = G b ∧
  (∀ ξ ∈ J, H (g ξ) = G ξ) ∧
  IsDoubleNullSolution 3 Λ B ΩBm (rB ∘ PB) (φB ∘ PB) ∧
  GluingRegularCentre Λ B ΩBm (rB ∘ PB) ∧
  IsDoubleNullSolution 3 Λ F ΩFm (rF ∘ PF) (φF ∘ PF) ∧
  GluingRegularCentre Λ F ΩFm (rF ∘ PF) ∧
  (∀ W ∈ Icc Uε (G b),
    rB (PB (Uε, W)) = rF (PF (Uε, W)) ∧ φB (PB (Uε, W)) = φF (PF (Uε, W))) ∧
  (∀ W ∈ Icc 0 (2 * rIn),
    rB (PB (0, W)) = W / 2 ∧ φB (PB (0, W)) = d (W / 2) ∧
    ΩBm (0, W) = dataOmega2 rIn d (W / 2)) ∧ ΩBm (0, 0) = 1

end CriticalCollapse.Skel

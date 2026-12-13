module

public import CriticalCollapse.Model.FormsSingularity
public import CriticalCollapse.Model.IsMaximalDevelopment
public import CriticalCollapse.Proofs.Skel.BN_05e
public import CriticalCollapse.Proofs.FrontierBP.Background
public import CriticalCollapse.Proofs.NonColl.WholeConeOnSource

@[expose] public section

namespace CriticalCollapse.Skel

open Set Function B0 BnChainA BnChainB DoubleNull Elem FrontierBP Gcc258 Geom LocRi191
  NCData Rrx294
open scoped BigOperators

set_option autoImplicit false

/-- Proposition 6.2 (TeX L.2368–2378, L.2398–2402). The family members
are the prescribed backward developments on the four regions, in the same
charts as their BN-05e regional comparisons and exterior radius error
(L.2553–2555, L.2625–2628, L.2761–2764, L.2828–2832, L.2844–2847).
The regional estimates use the standing convergence budget `C₀ / 3` before
the background and family are fixed. -/
def P_main_noncollapsing_proposition_in_particular_family : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (Λ : ℝ), Λ < 0 →
  ∀ (convergenceConstant : ℝ → ℝ), (∀ s ∈ Ioo (0 : ℝ) 1, 0 < convergenceConstant s) →
  let c := b0c n
  let κ := kappaLN n c Λ
  ∀ η ∈ Ioc (0 : ℝ) (min (1 / (4 * (n : ℝ))) ((2 - alphaC c) / 4)),
  ∀ CE ≥ (1 : ℝ),
  ∃ U ∈ Ioo (0 : ℝ) 1,
  ∀ uIn ∈ Ico (-U) 0,
  let C₀ := convergenceConstant |uIn|
  ∀ V₀ > 0, ∀ V₆ ∈ Ioc 0 V₀, ∀ CI : ℝ,
  ∀ Ωbg rbg φbg : ℝ × ℝ → ℝ,
    IsB0Background n Λ κ CE CI uIn V₀ Ωbg rbg φbg →
    let κ₁ := min 1 (κ / (2 * CE)) * (4 : ℝ)^(-(c ^ 2 + 2))
    let VSharp := min (κ₁ * V₀ / 2) V₆
    let rIn := rbg (uIn, VSharp / 2)
    let I := Icc 0 rIn
    let J := Icc 0 (rbg (uIn, V₀))
    let f := RiiEps.backgroundConeData n uIn V₀ rbg φbg
    let T := bnTildeV n uIn V₀ Ωbg rbg
    ∀ εSelected > 0,
    ∀ (K : ℝ → ℝ → ℝ) (Ω r φ : ℝ → ℝ × ℝ → ℝ),
    let cut := fun ε w => invFunOn (T ε) (Icc 0 V₀) w
    let VCut := fun ε => cut ε VSharp
    let X := fun ε => K ε (VCut ε)
    let R := fun ε v => r ε (uIn, v)
    let d := fun ε => coneDatum uIn uIn (X ε) (r ε) (φ ε)
    let F := fun ε v => if v ≤ uEps ε then v else K ε (b0Vchart n v)
    let ρI := fun ε => R ε (F ε (vCurveEps c Λ ε uIn))
    let ρS := fun ε => R ε (K ε (epsilonVSeam n c Λ ε))
    let ρE := fun ε => R ε (K ε 0)
    (∀ ε ∈ Ioo 0 εSelected,
      let t := uEps ε
      let a₀ := phiCenterLog ((1 - ε) * c)
      let L := Icc (b0VGamma n t) V₀
      uIn < t ∧ t < 0 ∧ VCut ε ∈ Ioo 0 V₀ ∧
      IsIncrDiffeoOn 4 (K ε) (invFunOn (K ε) L) L (Icc t (K ε V₀)) ∧
      EqOn (K ε) (GammaCe.inverseOutgoingChart n) (Icc (b0VGamma n t) (b0VC n Λ t)) ∧
      ∃ (J : ℝ → ℝ) (XL : ℝ → ℝ × ℝ × ℝ),
        (∀ V, HasDerivAt (K ε) (J V) V ∧ 0 < J V) ∧
        ∃ dev : BackwardDevelopment 3 Λ (kM uIn t (K ε V₀)) (dataM uIn t (K ε V₀))
          centerLine a₀ (fun p => Real.exp (mixedDatum t a₀ XL p).2.1)
          (fun p => (mixedDatum t a₀ XL p).1) (fun p => (mixedDatum t a₀ XL p).2.2),
          IsMaximalBackwardDevelopment dev ∧ dev.domain = kM uIn t (K ε V₀) ∧
          dev.lapse = Ω ε ∧ dev.radius = r ε ∧ dev.scalar = φ ε ∧
          (∀ V ∈ L, r ε (t, K ε V) = rbg (t, V) ∧ φ ε (t, K ε V) = (1 - ε) * φbg (t, V)) ∧
          ∀ V ∈ Icc 0 V₀,
            Ω ε (t, K ε V) * J V / bnTildeJacobian n uIn V₀ Ωbg rbg ε V =
              |t|^(-ε * c^2 * (2 - ε)) * Ωbg (t, V)) →
    (∀ ε ∈ Ioo 0 εSelected,
      0 < ρI ε ∧ ρI ε < ρS ε ∧ ρS ε < ρE ε ∧ ρE ε < R ε (X ε)) →
    (let estimate := fun (ε : ℝ) (S : Set ℝ) =>
      S ⊆ J ∧ ∀ ρ ∈ S, ∀ i : ℕ, i ≤ 2 →
        |iteratedDerivWithin i (d ε) S ρ - iteratedDerivWithin i f J ρ| ≤ (C₀ / 3) * ε
    ∀ ε ∈ Ioo 0 εSelected,
      estimate ε (Icc 0 (ρI ε)) ∧ estimate ε (Icc (ρI ε) (ρS ε)) ∧
      estimate ε (Icc (ρS ε) (ρE ε)) ∧ estimate ε (Icc (ρE ε) (R ε (X ε)))) →
    (∃ C > 0, ∀ ε ∈ Ioo 0 εSelected, ∀ w ∈ Icc 0 VSharp,
      |r ε (uIn, K ε (cut ε w)) - rbg (uIn, w)| ≤ C * ε * |uIn|^(c^2 + 2 - 2 * η)) →
    ∃ ε₀ > 0, ε₀ ≤ εSelected ∧
      ∀ ε ∈ Ioo 0 ε₀,
        rIn < r ε (uIn, X ε) ∧ ContDiffOn ℝ 2 (d ε) I ∧
        (∀ ρ ∈ I, ∀ v ∈ Icc uIn (X ε), r ε (uIn, v) = ρ → d ε ρ = φ ε (uIn, v)) ∧
        (∀ ρ ∈ I, (∑ i ∈ Finset.range 3,
          |iteratedDerivWithin i (d ε) I ρ - iteratedDerivWithin i f I ρ|) ≤ C₀ * ε) ∧
        (∃ (D : Set (ℝ × ℝ)) (ΩS rS φS : ℝ × ℝ → ℝ),
          IsMaximalDevelopment 3 Λ rIn (d ε) D ΩS rS φS) ∧
        ∀ (D : Set (ℝ × ℝ)) (ΩS rS φS : ℝ × ℝ → ℝ),
          IsMaximalDevelopment 3 Λ rIn (d ε) D ΩS rS φS →
          D = domainOfDependence rIn ∧ ¬ FormsSingularity rIn D ∧
          (∀ p ∈ domainOfDependence rIn, 0 ≤ rS p ∧ (rS p = 0 ↔ p ∈ centerLine)) ∧
          (∀ p ∈ domainOfDependence rIn, p ∈ centerLine → hawkingMass Λ D ΩS rS p = 0)

end CriticalCollapse.Skel

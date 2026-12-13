module

public import CriticalCollapse.Proofs.BnChainC.Family
public import CriticalCollapse.Proofs.BnChainA.LandedJacobian
public import CriticalCollapse.Proofs.FrontierBP.Background
public import CriticalCollapse.Proofs.NonColl.WholeConeOnSource
public import CriticalCollapse.Proofs.R1fu287.Main

@[expose] public section

namespace CriticalCollapse.Skel

open Set Function B0 B0ChainB BnChainA BnChainC DoubleNull Elem FrontierBP Geom LocRi191

set_option autoImplicit false

/-- The negative branch on each admissible background cone, with the BN-DEF family. -/
def BN_THM : Prop :=
  ∀ (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0),
    let c := b0c n
    let κ := kappaLN n c Λ
    ∀ η ∈ Ioc (0 : ℝ) (min (1 / (4 * (n : ℝ))) ((2 - alphaC c) / 4)),
    ∀ CE ≥ (1 : ℝ), ∀ CI Cd Cc εMG : ℝ,
    0 < CI → 0 < Cd → 0 < Cc → 0 < εMG →
    ∀ U ∈ Ioo (0 : ℝ) 1, ∀ V₀ > 0, ∀ V₆ ∈ Ioc 0 V₀,
    ∀ uIn ∈ Ico (-U) 0,
    ∀ Ωbg rbg φbg : ℝ × ℝ → ℝ,
    IsB0Background n Λ κ CE CI uIn V₀ Ωbg rbg φbg →
    let κ₁ := min 1 (κ / (2 * CE)) * (4 : ℝ)^(-(c ^ 2 + 2))
    let VSharp := min (κ₁ * V₀ / 2) V₆
    let VFlat := VSharp / 2
    let ε₂ := κ * VSharp * |uIn|^(2 * η) / (16 * Cd)
    let ε₃ := κ * VFlat * |uIn|^η / (8 * Cc)
    let hc := b0Par_c_sq_mem n hn
    let UF := R1fu287.r1fU_UF Λ hΛ c (hc.2 hc.1).1 (hc.2 hc.1).2
    let εF := 1 / Real.logb 2 (1 / UF)
    ∀ εStar > 0, ∀ extra : List ℝ, (∀ a ∈ extra, 0 < a) →
    let e := familyThreshold (eps1 uIn) ε₂ ε₃ εStar εMG εF extra
    ∀ (K : ℝ → ℝ → ℝ) (Ω r φ : ℝ → ℝ × ℝ → ℝ),
    let T := bnTildeV n uIn V₀ Ωbg rbg
    let cut := fun ε => invFunOn (T ε) (Icc 0 V₀) VSharp
    let X := fun ε => K ε (cut ε)
    (∀ ε ∈ Ioo 0 e,
      let t := uEps ε
      let a₀ := phiCenterLog ((1 - ε) * c)
      let L := Icc (b0VGamma n t) V₀
      uIn < t ∧ t < 0 ∧ cut ε ∈ Ioo 0 V₀ ∧
      IsIncrDiffeoOn 4 (K ε) (invFunOn (K ε) L) L (Icc t (K ε V₀)) ∧
      EqOn (K ε) (GammaCe.inverseOutgoingChart n) (Icc (b0VGamma n t) (b0VC n Λ t)) ∧
      ∃ (J : ℝ → ℝ) (XL : ℝ → ℝ × ℝ × ℝ),
        (∀ V, HasDerivAt (K ε) (J V) V ∧ 0 < J V) ∧
        ∃ dev : BackwardDevelopment 3 Λ (kM uIn t (K ε V₀)) (dataM uIn t (K ε V₀))
          centerLine a₀ (fun p => Real.exp (Gcc258.mixedDatum t a₀ XL p).2.1)
          (fun p => (Gcc258.mixedDatum t a₀ XL p).1)
          (fun p => (Gcc258.mixedDatum t a₀ XL p).2.2),
          IsMaximalBackwardDevelopment dev ∧ dev.domain = kM uIn t (K ε V₀) ∧
          dev.lapse = Ω ε ∧ dev.radius = r ε ∧ dev.scalar = φ ε ∧
          (∀ V ∈ L,
            r ε (t, K ε V) = rbg (t, V) ∧ φ ε (t, K ε V) = (1 - ε) * φbg (t, V)) ∧
          ∀ V ∈ Icc 0 V₀,
            Ω ε (t, K ε V) * J V / bnTildeJacobian n uIn V₀ Ωbg rbg ε V =
              |t|^(-ε * c ^ 2 * (2 - ε)) * Ωbg (t, V)) →
    (∀ ε ∈ Ioo 0 e, rbg (uIn, VFlat) < r ε (uIn, X ε)) →
    let inverse := fun ε => invFunOn (fun ξ => r ε (uIn, ξ)) (Icc uIn (X ε))
    let family := negativeFamily (fun ε ξ => φ ε (uIn, ξ)) inverse
      (initialScalar n uIn V₀ rbg φbg)
    ∃ εFam > 0, εFam ≤ e ∧
      ∃ rIn > 0, rIn = rbg (uIn, VFlat) ∧
        ∀ lam ∈ Ioo (-εFam) 0,
          (∃ (D : Set (ℝ × ℝ)) (ΩS rS φS : ℝ × ℝ → ℝ),
            IsMaximalDevelopment 3 Λ rIn (family lam) D ΩS rS φS) ∧
          ∀ (D : Set (ℝ × ℝ)) (ΩS rS φS : ℝ × ℝ → ℝ),
            IsMaximalDevelopment 3 Λ rIn (family lam) D ΩS rS φS →
            D = domainOfDependence rIn

end CriticalCollapse.Skel

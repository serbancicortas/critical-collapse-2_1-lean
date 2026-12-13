module

public import CriticalCollapse.Proofs.Skel.BN_10
public import CriticalCollapse.Proofs.BnChainC.Family
public import CriticalCollapse.Proofs.BnChainE.TopData
public import CriticalCollapse.Proofs.Cext206.Backward
public import CriticalCollapse.Proofs.FrontierBP.Background
public import CriticalCollapse.Proofs.R1fu287.Main

@[expose] public section

namespace CriticalCollapse.Skel

open Set Function B0 B0ChainB BnChainA BnChainB BnChainC BnChainE Bnc181
  Cext206 DoubleNull Elem FrontierBP

set_option autoImplicit false

/-- The nonpositive data family on the fixed D6 radius interval. `extra`
contains the positive regional, BD, P66, `ε_in(U)`, background-radius and
strip-width cutoffs in the amended family minimum. -/
def BN_DEF : Prop :=
  ∀ (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0),
    let c := b0c n
    let q := c ^ 2
    let κ := kappaLN n c Λ
    let hc := b0Par_c_sq_mem n hn
    let U_F := R1fu287.r1fU_UF Λ hΛ c (hc.2 hc.1).1 (hc.2 hc.1).2
    let εF := 1 / Real.logb 2 (1 / U_F)
    ∀ η ∈ Ioc (0 : ℝ) (min (1 / (4 * (n : ℝ))) ((2 - alphaC c) / 4)),
    ∀ CE ≥ (1 : ℝ), ∀ CI Cd Cc εMG : ℝ,
    0 < CI → 0 < Cd → 0 < Cc → 0 < εMG →
    ∀ U ∈ Ioo (0 : ℝ) 1, ∀ V₀ > 0, ∀ V₆ ∈ Ioc 0 V₀,
    let κ₁ := min 1 (κ / (2 * CE)) * (4 : ℝ)^(-(q + 2))
    let VSharp := min (κ₁ * V₀ / 2) V₆
    let VFlat := VSharp / 2
    ∀ uIn ∈ Ico (-U) 0, ∀ Ωbg rbg φbg : ℝ × ℝ → ℝ,
    IsB0Background n Λ κ CE CI uIn V₀ Ωbg rbg φbg →
    let rIn := rbg (uIn, VFlat)
    let I := Icc 0 rIn
    let μ := (1 / 2) * (κ / 4) * (VSharp - VFlat) * |uIn|^(q + 2)
    let ε₂ := κ * VSharp * |uIn|^(2 * η) / (16 * Cd)
    let ε₃ := κ * VFlat * |uIn|^η / (8 * Cc)
    ∀ εStar > 0, ∀ extra : List ℝ, (∀ τ ∈ extra, 0 < τ) →
    ∀ (K : ℝ → ℝ → ℝ) (Ω r φ : ℝ → ℝ × ℝ → ℝ),
    let T := bnTildeV n uIn V₀ Ωbg rbg
    let cut := fun ε => invFunOn (T ε) (Icc 0 V₀) VSharp
    let X := fun ε => K ε (cut ε)
    let D := fun ε => bnc04Domain uIn (uEps ε) (X ε)
    let R := fun ε ξ => r ε (uIn, ξ)
    let J := fun ε => Icc uIn (X ε)
    let ρRange := fun ε => Icc 0 (R ε (X ε))
    let ξ := fun ε => invFunOn (R ε) (J ε)
    let d := fun ε => coneDatum uIn uIn (X ε) (r ε) (φ ε)
    let φ₀ := initialScalar n uIn V₀ rbg φbg
    let a := fun ε => phiCenterLog ((1 - ε) * c)
    (∀ ε ∈ Ioo 0 (min (eps1 uIn) εStar),
      let t := uEps ε
      let L := Icc (b0VGamma n t) (cut ε)
      cut ε ∈ Ioo 0 V₀ ∧ t < X ε ∧
      IsIncrDiffeoOn 4 (K ε) (invFunOn (K ε) L) L (Icc t (X ε)) ∧
      IsDoubleNullSolution 3 Λ (D ε) (Ω ε) (r ε) (φ ε) ∧
      (∀ p ∈ D ε, 0 < partialV (D ε) (r ε) p) ∧
      (∀ p ∈ D ε ∩ centerLine,
        r ε p = 0 ∧ partialV (D ε) (r ε) p = 1 / 2 ∧ Ω ε p = 1 ∧ φ ε p = a ε p.1) ∧
      (∀ V ∈ L,
        let datum := bndTopData (b0P n uIn V₀) Ωbg rbg φbg ε V
        r ε (t, K ε V) = datum.1 ∧
        Ω ε (t, K ε V) * derivWithin (K ε) L V = Real.exp datum.2.1 ∧
        φ ε (t, K ε V) = datum.2.2) ∧
      r ε (uIn, K ε 0) ≤ rbg (uIn, 0) + Cc * ε * |uIn|^(q + 2 - η)) →
    (∀ ε ∈ Ioo 0 (min (min (eps1 uIn) ε₂) εStar),
      rIn + μ ≤ R ε (X ε) ∧ ContDiffOn ℝ 4 (ξ ε) (ρRange ε) ∧
      InvOn (ξ ε) (R ε) (J ε) (ρRange ε) ∧ MapsTo (ξ ε) I (J ε) ∧
      EqOn (d ε) (fun ρ => φ ε (uIn, ξ ε ρ)) I) →
    ∃ εFam > 0, ∃ family : ℝ → ℝ → ℝ,
      εFam = familyThreshold (eps1 uIn) ε₂ ε₃ εStar εMG εF extra ∧
      εFam ≤ 1 / 2 ∧ εFam ≤ eps1 uIn ∧ εFam ≤ ε₂ ∧ εFam ≤ ε₃ ∧
      εFam ≤ εStar ∧ εFam ≤ εMG ∧ εFam ≤ εF ∧ (∀ τ ∈ extra, εFam ≤ τ) ∧
      0 < rIn ∧ 0 < μ ∧ rIn + 2 * μ ≤ rbg (uIn, V₀) ∧
      family 0 = φ₀ ∧
      (∀ lam ∈ Ioo (-εFam) 0, family lam = d (-lam)) ∧
      (∀ lam ∈ Ioc (-εFam) 0, ContDiffOn ℝ 3 (family lam) I) ∧
      ∀ ε ∈ Ioo 0 εFam,
        let t := uEps ε
        uIn < t ∧ t < 0 ∧ |t| ≤ U_F ∧
        2 * r ε (uIn, K ε 0) < 2 * rIn ∧ rIn + μ ≤ R ε (X ε) ∧
        MapsTo (ξ ε) I (J ε) ∧ (∀ ρ ∈ I, R ε (ξ ε ρ) = ρ) ∧
        EqOn (family (-ε)) (fun ρ => φ ε (uIn, ξ ε ρ)) I ∧
        ∀ Ω' r' φ' : ℝ × ℝ → ℝ,
          MemClassK Λ (D ε) Ω' r' φ' →
          (∀ p ∈ D ε, 0 < partialV (D ε) r' p) →
          (∀ p ∈ D ε ∩ centerLine,
            r' p = 0 ∧ partialV (D ε) r' p = 1 / 2 ∧ Ω' p = 1 ∧ φ' p = a ε p.1) →
          (∀ v ∈ Icc t (X ε),
            Ω ε (t, v) = Ω' (t, v) ∧ r ε (t, v) = r' (t, v) ∧ φ ε (t, v) = φ' (t, v)) →
          EqOn (family (-ε)) (coneDatum uIn uIn (X ε) r' φ') I

end CriticalCollapse.Skel

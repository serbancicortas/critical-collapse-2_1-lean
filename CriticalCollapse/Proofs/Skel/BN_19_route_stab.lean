module

public import CriticalCollapse.Proofs.BnChainE.LandedStabilityChart
public import CriticalCollapse.Proofs.BnChainA.LandedJacobian
public import CriticalCollapse.Proofs.BnChainB.EqualRadius

@[expose] public section

namespace CriticalCollapse.Skel

open Set Filter Topology Function B0 BnChainA BnChainB BnChainE Bnc181 DoubleNull Elem

set_option autoImplicit false

/-- Direct C² stability on the smaller family interval, on the same backward solutions. -/
def BN_19_route_stab : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (Λ : ℝ), Λ < 0 →
  ∀ CE ≥ (1 : ℝ), ∀ uIn ∈ Ioo (-1 : ℝ) 0, ∀ V₀ > 0, ∀ V₆ ∈ Ioc 0 V₀,
  ∀ Ωbg rbg φbg : ℝ × ℝ → ℝ,
  let c := b0c n
  let κ := kappaLN n c Λ
  let κ₁ := min 1 (κ / (2 * CE)) * (4 : ℝ)^(-(c ^ 2 + 2))
  let VSharp := min (κ₁ * V₀ / 2) V₆
  let rIn := rbg (uIn, VSharp / 2)
  let Dbg := b0P n uIn V₀
  0 < rIn →
  IsDoubleNullSolution 3 Λ Dbg Ωbg rbg φbg →
  (∀ p ∈ Dbg, 0 < partialV Dbg rbg p) →
  ∀ (K : ℝ → ℝ → ℝ) (Ω r φ : ℝ → ℝ × ℝ → ℝ),
  let T := bnTildeV n uIn V₀ Ωbg rbg
  let cut := fun ε => invFunOn (T ε) (Icc 0 V₀) VSharp
  let X := fun ε => K ε (cut ε)
  let D := fun ε => bnc04Domain uIn (uEps ε) (X ε)
  ∀ ε₁ > 0,
  (∀ ε ∈ Ioo 0 ε₁,
    let t := uEps ε
    let I := Icc (b0VGamma n t) (cut ε)
    uIn < t ∧ cut ε ∈ Icc 0 V₀ ∧ t < X ε ∧
    IsIncrDiffeoOn 4 (K ε) (invFunOn (K ε) I) I (Icc t (X ε)) ∧
    IsDoubleNullSolution 3 Λ (D ε) (Ω ε) (r ε) (φ ε) ∧
    (∀ V ∈ I,
      let data := bndTopData Dbg Ωbg rbg φbg ε V
      r ε (t, K ε V) = data.1 ∧
      Ω ε (t, K ε V) * derivWithin (K ε) I V = Real.exp data.2.1 ∧
      φ ε (t, K ε V) = data.2.2) ∧
    (∀ p ∈ D ε ∩ centerLine,
      r ε p = 0 ∧ Ω ε p = 1 ∧ partialV (D ε) (r ε) p = 1 / 2 ∧
      hawkingMass Λ (D ε) (Ω ε) (r ε) p = 0 ∧
      φ ε p = (1 - ε) * phiCenterLog c p.1) ∧
    rIn < r ε (uIn, X ε)) →
  ∀ εFam ∈ Ioc 0 ε₁, ∀ ε₀ ∈ Ioo 0 εFam,
    let d := fun ε => coneDatum uIn uIn (X ε) (r ε) (φ ε)
    Tendsto (fun ε => YClass.ckNorm 2 rIn (d ε - d ε₀)) (𝓝[Ioo 0 εFam] ε₀) (𝓝 0)

end CriticalCollapse.Skel

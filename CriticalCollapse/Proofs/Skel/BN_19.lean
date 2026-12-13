module

public import CriticalCollapse.Proofs.BnChainA.LandedJacobian
public import CriticalCollapse.Proofs.BnChainB.EqualRadius
public import CriticalCollapse.Proofs.BnChainD.FiniteJets
public import CriticalCollapse.Proofs.BnChainD.PolygonExhaustion
public import CriticalCollapse.Proofs.YClass.Defs

@[expose] public section

namespace CriticalCollapse.Skel

open Set Filter Topology Function B0 BnChainA BnChainB BnChainD Bnc181 Elem

set_option autoImplicit false

def BN_19 : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (Λ : ℝ), Λ < 0 →
  ∀ CE ≥ (1 : ℝ), ∀ uIn ∈ Ioo (-1 : ℝ) 0, ∀ V₀ > 0, ∀ V₆ ∈ Ioc 0 V₀,
  ∀ Ωbg rbg : ℝ × ℝ → ℝ,
    let κ := kappaLN n (b0c n) Λ
    let κ₁ := min 1 (κ / (2 * CE)) * (4 : ℝ)^(-(b0c n ^ 2 + 2))
    let VSharp := min (κ₁ * V₀ / 2) V₆
    let rIn := rbg (uIn, VSharp / 2)
    0 < rIn → ∀ εFam > 0,
    ∀ (K : ℝ → ℝ → ℝ) (Ω r φ : ℝ → ℝ × ℝ → ℝ),
    let T := bnTildeV n uIn V₀ Ωbg rbg
    let X := fun ε => K ε (invFunOn (T ε) (Icc 0 V₀) VSharp)
    let D := fun ε => bnc04Domain uIn (uEps ε) (X ε)
    let d := fun ε => coneDatum uIn uIn (X ε) (r ε) (φ ε)
    (∀ ε₀ ∈ Ioo 0 εFam,
      let J₀ := Icc (ε₀ / 2) ((ε₀ + εFam) / 2)
      ∃ μ > 0, ∃ C > 0, ∀ ε ∈ J₀,
        uIn < uEps ε ∧ uEps ε < X ε ∧
        IsDoubleNullSolution 3 Λ (D ε) (Ω ε) (r ε) (φ ε) ∧
        r ε (uIn, uIn) = 0 ∧ rIn + μ ≤ r ε (uIn, X ε) ∧
        ∀ ξ ∈ Icc uIn (X ε),
          C⁻¹ ≤ partialV (D ε) (r ε) (uIn, ξ) ∧
          |partialV (D ε) (r ε) (uIn, ξ)| ≤ C) →
    (∀ ε₀ ∈ Ioo 0 εFam,
      let J₀ := Icc (ε₀ / 2) ((ε₀ + εFam) / 2)
      let K₀minus := bnc05OpenPolygon uIn (uEps ε₀) (X ε₀)
      ∀ (εk : ℕ → ℝ), (∀ k, εk k ∈ J₀) → Tendsto εk atTop (𝓝 ε₀) →
      ∀ Q : Set (ℝ × ℝ), IsCompact Q → Q ⊆ K₀minus →
        (∀ᶠ k in atTop, Q ⊆ D (εk k)) ∧
        TendstoUniformlyOn (fun k => bnc05Jet (D (εk k)) (Ω (εk k)))
          (bnc05Jet (D ε₀) (Ω ε₀)) atTop Q ∧
        TendstoUniformlyOn (fun k => bnc05Jet (D (εk k)) (r (εk k)))
          (bnc05Jet (D ε₀) (r ε₀)) atTop Q ∧
        TendstoUniformlyOn (fun k => bnc05Jet (D (εk k)) (φ (εk k)))
          (bnc05Jet (D ε₀) (φ ε₀)) atTop Q) →
    ∀ ε₀ ∈ Ioo 0 εFam,
      Tendsto (fun ε => YClass.ckNorm 2 rIn (d ε - d ε₀)) (𝓝[Ioo 0 εFam] ε₀) (𝓝 0)

end CriticalCollapse.Skel

module

public import CriticalCollapse.Proofs.BnChainD.FiniteJets
public import CriticalCollapse.Proofs.BnChainD.PolygonExhaustion
public import CriticalCollapse.Proofs.BnChainB.EqualRadius
public import CriticalCollapse.Proofs.YClass.Defs

@[expose] public section

namespace CriticalCollapse.Skel

open Set Filter Topology Function BnChainB BnChainD Bnc181 Elem

set_option autoImplicit false

def BNC_07 : Prop :=
  ∀ (Λ uIn : ℝ), ∀ rIn > (0 : ℝ), ∀ εFam > 0, ∀ ε₀ ∈ Ioo 0 εFam,
  let J₀ := Icc (ε₀ / 2) ((ε₀ + εFam) / 2)
  ∀ (X : ℝ → ℝ) (Ω r φ : ℝ → ℝ × ℝ → ℝ),
  let D := fun ε => bnc04Domain uIn (uEps ε) (X ε)
  let K₀minus := bnc05OpenPolygon uIn (uEps ε₀) (X ε₀)
  let I := fun ε => Icc uIn (X ε)
  let R := fun ε ξ => r ε (uIn, ξ)
  let Φ := fun ε ξ => φ ε (uIn, ξ)
  ∀ μ > 0, ∀ C > 0,
  (∀ ε ∈ J₀,
    uIn < uEps ε ∧ uEps ε < X ε ∧
    IsDoubleNullSolution 3 Λ (D ε) (Ω ε) (r ε) (φ ε) ∧
    R ε uIn = 0 ∧ rIn + μ ≤ R ε (X ε) ∧
    ∀ ξ ∈ I ε, C⁻¹ ≤ partialV (D ε) (r ε) (uIn, ξ) ∧
      |partialV (D ε) (r ε) (uIn, ξ)| ≤ C) →
  ∀ (εk : ℕ → ℝ), (∀ k, εk k ∈ J₀) → Tendsto εk atTop (𝓝 ε₀) →
  (∀ Q : Set (ℝ × ℝ), IsCompact Q → Q ⊆ K₀minus →
    (∀ᶠ k in atTop, Q ⊆ D (εk k)) ∧
    TendstoUniformlyOn (fun k => bnc05Jet (D (εk k)) (Ω (εk k)))
      (bnc05Jet (D ε₀) (Ω ε₀)) atTop Q ∧
    TendstoUniformlyOn (fun k => bnc05Jet (D (εk k)) (r (εk k)))
      (bnc05Jet (D ε₀) (r ε₀)) atTop Q ∧
    TendstoUniformlyOn (fun k => bnc05Jet (D (εk k)) (φ (εk k)))
      (bnc05Jet (D ε₀) (φ ε₀)) atTop Q) →
  let L := Icc uIn (X ε₀ - μ / (4 * C))
  let S : Set (ℝ × ℝ) := {uIn} ×ˢ L
  let J := Icc 0 (rIn + μ / 2)
  let ξ := fun ε => invFunOn (R ε) (I ε)
  let d := fun ε => coneDatum uIn uIn (X ε) (r ε) (φ ε)
  IsCompact S ∧ S ⊆ K₀minus ∧
  MapsTo (ξ ε₀) J L ∧ (∀ᶠ k in atTop, MapsTo (ξ (εk k)) J L) ∧
  (∀ j : ℕ, j ≤ 2 →
    TendstoUniformlyOn (fun k => iteratedDerivWithin j (R (εk k)) L)
      (iteratedDerivWithin j (R ε₀) L) atTop L ∧
    TendstoUniformlyOn (fun k => iteratedDerivWithin j (Φ (εk k)) L)
      (iteratedDerivWithin j (Φ ε₀) L) atTop L) ∧
  (∀ ε ∈ J₀, ∀ ρ ∈ J,
    let s := derivWithin (R ε) (I ε) (ξ ε ρ)
    derivWithin (ξ ε) J ρ = 1 / s ∧
    iteratedDerivWithin 2 (ξ ε) J ρ =
      -(iteratedDerivWithin 2 (R ε) (I ε) (ξ ε ρ)) / s^3) ∧
  Tendsto (fun k => YClass.ckNorm 2 (rIn + μ / 2) (ξ (εk k) - ξ ε₀)) atTop (𝓝 0) ∧
  Tendsto (fun k => YClass.ckNorm 2 rIn (d (εk k) - d ε₀)) atTop (𝓝 0)

end CriticalCollapse.Skel

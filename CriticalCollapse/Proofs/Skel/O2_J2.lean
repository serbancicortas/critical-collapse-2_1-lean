module

public import CriticalCollapse.Proofs.O2Chain.J2Uniform
public import CriticalCollapse.Proofs.RrChainB.FirstStripConstructedContract

@[expose] public section

namespace CriticalCollapse.Skel

open Set MeasureTheory B0 B0x287 Elem Geom O2Chain
set_option autoImplicit false

/-- The printed matching-curve bracket identity and its pointwise and integrated estimates. -/
def O2_J2 : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (Λ : ℝ), Λ < 0 →
    ∀ Cbg K : ℝ, 0 < Cbg → 0 ≤ K →
    let c := b0c n
    let α := alphaC c
    ∃ η₀ > 0, η₀ ≤ (2 - α) / 40 ∧
    ∀ η ∈ Ioc 0 η₀,
    let θ := η / (40 * (n : ℝ))
    ∀ Cri : ℝ, 0 < Cri →
    ∃ U > 0, ∃ E > 0, ∃ C > 0, 2 - α - K * θ ≥ 3 * (2 - α) / 4 ∧
    ∀ uIn ∈ Ico (-U) 0, ∀ V0 > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog c)
        (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) →
      ∀ ε ∈ Ioo 0 (min E (eps1 uIn)),
      let d := NCData.cEps c ε
      let S := RrChainC.firstStrip c Λ uIn ε
      let D := b0D uIn
      let Ω := paperLapse n Ωb
      let r := rb ∘ toUV n
      let γ := Model2.renormLapse D Ω r
      let vc := vCurve d Λ
      ∀ (De : Set (ℝ × ℝ)) (Ωe re φe : ℝ × ℝ → ℝ),
      S ⊆ De → IsDoubleNullSolution 2 Λ De Ωe re φe →
      ∀ T : Set (ℝ × ℝ), IsBPast S T →
      (∀ u ∈ Icc uIn (uEps ε), (u, vc u) ∈ T) →
      let γe := Model2.renormLapse De Ωe re
      let B := fun u : ℝ => partialV D (fun p => Real.log (γ p)) (u, vc u) - c ^ 2 / |vc u|
      let Be := fun u : ℝ => partialV De (fun p => Real.log (γe p)) (u, vc u) - d ^ 2 / |vc u|
      let δℓ := fun p : ℝ × ℝ =>
        Real.log (γe p) - (ε * (2 - ε) * Real.log 2 + (1 - ε) ^ 2 * Real.log (γ p))
      let ΔJ2 := fun u => boundaryJ2 De Ωe re d d Λ u - boundaryJ2 D Ω r c d Λ u
      (∀ u ∈ Icc uIn (uEps ε), 0 < partialV De re (u, vc u)) →
      (∀ u ∈ Icc uIn (uEps ε),
        |B u| ≤ Cbg * |u| ^ (2 - α) / |vc u| ∧
        Cbg⁻¹ * |u| ^ (-(c ^ 2 * (d ^ 2 + 1))) ≤ γ (u, vc u) ∧
        γ (u, vc u) ≤ Cbg * |u| ^ (-(c ^ 2 * (d ^ 2 + 1))) ∧
        partialV D r (u, vc u) ∈ Icc (1 / 4 : ℝ) 1 ∧
        |r (u, vc u) - |u| / 2| ≤ Cbg * (|u| ^ (3 : ℕ) + |u| ^ (c ^ 2 + 2))) →
      (∀ u ∈ Icc uIn (uEps ε),
        |partialV De δℓ (u, vc u)| ≤ Cri * ε * |u| ^ (2 - α - K * θ) / |vc u|) →
      (∀ u ∈ Icc uIn (uEps ε),
        (uIn < u →
          Be u - B u = partialV De δℓ (u, vc u) - ε * (2 - ε) * B u ∧
          ΔJ2 u = -(d ^ 2 + 2) * (|vc u| / |u|) *
            (partialV De δℓ (u, vc u) - ε * (2 - ε) * B u)) ∧
        |ΔJ2 u| ≤ C * ε * |u| ^ (1 - α - K * θ)) ∧
      (∀ a b : ℝ, uIn ≤ a → a ≤ b → b ≤ uEps ε →
        (∫ u in a..b, |ΔJ2 u|) ≤ C * ε * |a| ^ (2 - α - K * θ))

end CriticalCollapse.Skel

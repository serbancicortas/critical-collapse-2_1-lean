module

public import CriticalCollapse.Proofs.Remainder.BootSource
public import CriticalCollapse.Proofs.Rrx294.CoordinateBounds
public import CriticalCollapse.Proofs.Rrx294.ParameterCurve
public import CriticalCollapse.Proofs.B0x287.Covering
public import CriticalCollapse.Section3.PhiCenterLog
public import CriticalCollapse.Section4.KappaLN

@[expose] public section

namespace CriticalCollapse.Skel

open Set B0 B0x287 C3xCont212 Elem Geom LocRi191 NCData P66ExtA Rrx294

set_option autoImplicit false

/-- The four double-null differences on the zero edge of the second strip. -/
def P_r_double_null_difference_on_c0_transport_chain : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (Λ : ℝ), Λ < 0 →
    let c := b0c n
    let q := c^2
    let α := b0alpha n
    let β := q + 1
    let κ := kappaLN n c Λ
    ∀ η ∈ Ioc 0 ((2 - α) / 4),
    ∀ CE ≥ (1 : ℝ), ∀ CS ≥ (1 : ℝ), ∀ CD > 0, ∀ CBoot > 0,
    ∀ Cω > 0, ∀ Cη > 0,
    let A := max CE (max (4 / κ) 1)
    let κJ := 128 * A^2
    let κ₁ := min 1 (κ / (2 * CE)) * (4 : ℝ)^(-(q + 2))
    ∃ U_X > 0, U_X ≤ 1 ∧ ∃ C > 0,
    ∀ uIn₀ ∈ Ico (-U_X) 0, ∀ V₀ ∈ Ioc 0 (min 1 κJ⁻¹),
    ∀ Ω r φ : ℝ × ℝ → ℝ,
      let DB := b0P n uIn₀ V₀
      let D := Ico uIn₀ (0 : ℝ) ×ˢ Icc 0 V₀
      IsDoubleNullSolution 3 Λ DB Ω r φ →
      HasCenterData (b0D uIn₀) (phiCenterLog c)
        (paperLapse n Ω) (r ∘ toUV n) (φ ∘ toUV n) →
      IsDoubleNullSolution 3 Λ D Ω r φ →
      let VSharp := min (κ₁ * V₀ / 2) V₀
      let VFlat := VSharp / 2
      let r₀ := r (uIn₀, VFlat)
      ∀ rIn ∈ Ioo 0 r₀, ∀ uIn ∈ Ico uIn₀ 0,
      r (uIn, VFlat) = rIn →
      ∀ ε ∈ Ioo 0 (min 1 (eps1 uIn)),
        let b := uEps ε
        let Vε := b0Vchart n (epsilonSeam c Λ ε)
        let old := Icc Vε V₀
        let γ := fun v => Ω (b, v) / derivWithin (fun z => r (b, z)) old v
        let χ := tildeV ε q |b| γ
        let VEnd := χ V₀
        let I := Icc uIn b
        let K := exteriorRectangle uIn b VEnd
        uIn < b → b < 0 → χ Vε < 0 → 0 < VEnd →
        ∀ (D₂ : Set (ℝ × ℝ)) (Ω₂ r₂ φ₂ : ℝ × ℝ → ℝ),
          IsDoubleNullSolution 3 Λ D₂ Ω₂ r₂ φ₂ →
          I ×ˢ Icc (χ Vε) 0 ⊆ D₂ →
          ∀ (ΩE rE φE : ℝ × ℝ → ℝ),
          IsDoubleNullSolution 3 Λ K ΩE rE φE →
          r₂ (b, 0) = r (b, 0) →
          (∀ u ∈ I,
            rE (u, 0) = r₂ (u, 0) ∧
            partialV K rE (u, 0) = partialV D₂ r₂ (u, 0) ∧
            partialV K φE (u, 0) = partialV D₂ φ₂ (u, 0) ∧
            ΩE (u, 0) = Ω₂ (u, 0)) →
          (∀ u ∈ I,
            |Gt36.bondiGammabar D₂ r₂ (u, 0) - Gt36.bondiGammabar DB r (u, 0)| ≤
              CD * ε * |u|^(2 - η) ∧
            Gt36.bondiGammabar DB r (u, 0) = Gt36.bondiGammabar D r (u, 0)) →
          (∀ u ∈ I,
            let bound := Cω * ε * (1 + Real.log (1 / |u|))
            |Real.log (Ω₂ (u, 0)) - Real.log (Ω (u, 0))| ≤ bound ∧
            bound ≤ Cη * ε * |u|^(-η)) →
          (∀ u ∈ I,
            let x := |u|
            |partialV K φE (u, 0) - (1 - ε) * partialV D φ (u, 0)| ≤ CBoot * ε * x^(β - η) ∧
            |partialV K rE (u, 0) - partialV D r (u, 0)| ≤ CBoot * ε * x^(q + 2 - η)) →
          let size := fun (T : Set (ℝ × ℝ)) (L R F : ℝ × ℝ → ℝ) (u : ℝ) =>
            let x := |u|
            x / CS ≤ R (u, 0) ∧ R (u, 0) ≤ CS * x ∧
            x^(q + 2) / CS ≤ partialV T R (u, 0) ∧
            partialV T R (u, 0) ≤ CS * x^(q + 2) ∧
            L (u, 0) ≤ CS * x^q ∧ |partialV T F (u, 0)| ≤ CS * x^β
          (∀ u ∈ I, size D Ω r φ u ∧ size D₂ Ω₂ r₂ φ₂ u) →
          let γB := Model2.renormLapse D Ω r
          let γ₂ := Model2.renormLapse D₂ Ω₂ r₂
          ∀ u ∈ I,
            let x := |u|
            |r₂ (u, 0) - r (u, 0)| ≤ C * ε * x^(q + 2 - η) ∧
            |partialV D₂ r₂ (u, 0) - partialV D r (u, 0)| ≤ C * ε * x^(q + 2 - η) ∧
            |partialV D₂ φ₂ (u, 0) - (1 - ε) * partialV D φ (u, 0)| ≤ C * ε * x^(β - η) ∧
            |partialV D₂ γ₂ (u, 0) - partialV D γB (u, 0)| ≤ C * ε * x^(q - 1 - η)

end CriticalCollapse.Skel

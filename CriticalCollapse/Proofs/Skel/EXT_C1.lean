module

public import CriticalCollapse.Proofs.Remainder.BootSource
public import CriticalCollapse.Proofs.Rrx294.CoordinateBounds
public import CriticalCollapse.Proofs.B0x287.Covering
public import CriticalCollapse.Proofs.NCData.Regions
public import CriticalCollapse.Section4.KappaLN

@[expose] public section

namespace CriticalCollapse.Skel

open Set B0 B0x287 C3xCont212 Elem Geom LocRi191 NCData Remainder Rrx294 P66ExtA

set_option autoImplicit false

/-- Exterior C¹ estimates on the common rectangle for a fixed cone cutoff
and estimate coefficient. -/
abbrev extC1RectangleEstimatesAt (requireMaximal : Bool) (n : ℕ)
    (Λ c q α β η CS CD CBoot κJ κ₁ U_X C : ℝ) : Prop :=
    ∀ uIn₀ ∈ Ico (-U_X) 0, ∀ V₀ ∈ Ioc 0 (min 1 κJ⁻¹),
    ∀ Ω r φ : ℝ × ℝ → ℝ,
      let DB := b0P n uIn₀ V₀
      let D := Ico uIn₀ (0 : ℝ) ×ˢ Icc 0 V₀
      IsDoubleNullSolution 3 Λ DB Ω r φ →
      IsDoubleNullSolution 3 Λ D Ω r φ →
      let VSharp := min (κ₁ * V₀ / 2) V₀
      let VFlat := VSharp / 2
      let r₀ := r (uIn₀, VFlat)
      ∀ rIn ∈ Ioo 0 r₀, ∀ uIn ∈ Ico uIn₀ 0,
      r (uIn, VFlat) = rIn →
      ∀ ε ∈ Ioo 0 (min 1 (eps1 uIn)),
        let b := uEps ε
        let old := Icc (b0Vchart n (vCurveEps c Λ ε b)) V₀
        let γ := fun v => Ω (b, v) / derivWithin (fun z => r (b, z)) old v
        let χ := tildeV ε q |b| γ
        let VEnd := χ V₀
        let V := Function.invFunOn χ old
        let I := Icc uIn b
        let K := exteriorRectangle uIn b VEnd
        let Q := exteriorRectangle uIn b VSharp
        let XL := fun w => (r (b, V w),
          -ε * q * (2 - ε) * Real.log |b| + Real.log (Ω (b, V w)),
          (1 - ε) * φ (b, V w))
        uIn < b → b < 0 → VSharp ∈ Ioc 0 1 → Q ⊆ D ∩ K → V 0 = 0 →
        ∀ (D₂ : Set (ℝ × ℝ)) (Ω₂ r₂ φ₂ : ℝ × ℝ → ℝ),
          IsDoubleNullSolution 2 Λ D₂ Ω₂ r₂ φ₂ →
          (∀ u ∈ I, (u, 0) ∈ D₂) →
          let XB := fun u => (r₂ (u, 0), Real.log (Ω₂ (u, 0)), φ₂ (u, 0))
          ∀ dev : BackwardDevelopment 2 Λ K (dataR uIn b 0 VEnd) ∅ (fun _ => 0)
            (fun p => Real.exp (rectangleDatum b XB XL p).2.1)
            (fun p => (rectangleDatum b XB XL p).1)
            (fun p => (rectangleDatum b XB XL p).2.2),
          (fun estimates : Prop =>
            if requireMaximal then IsMaximalBackwardDevelopment dev → dev.domain = K → estimates
            else estimates)
          (IsDoubleNullSolution 3 Λ K dev.lapse dev.radius dev.scalar →
          (∀ p ∈ Q,
            let x := |p.1|
            x / CS ≤ r p ∧ r p ≤ CS * x ∧
            x^q / CS ≤ Ω p ∧ Ω p ≤ CS * x^q ∧
            x^q / CS ≤ dev.lapse p ∧ dev.lapse p ≤ CS * x^q) →
          (∀ u ∈ I,
            |Gt36.bondiGammabar D₂ r₂ (u, 0) - Gt36.bondiGammabar DB r (u, 0)| ≤
              CD * ε * |u|^(2 - η) ∧
            partialU K dev.radius (u, 0) = partialU D₂ r₂ (u, 0)) →
          let dV := fun p => partialV K dev.scalar p - (1 - ε) * partialV D φ p
          let dU := fun p => partialU K dev.scalar p - (1 - ε) * partialU D φ p
          let dω := fun p => Real.log (dev.lapse p) - Real.log (Ω p)
          let dR := fun p => partialV K dev.radius p - partialV D r p
          (∀ p ∈ Q,
            let x := |p.1|
            |dV p| ≤ CBoot * ε * x^(β - η) ∧
            |dU p| ≤ CBoot * ε * x^(1 - α - η) ∧
            |dω p| ≤ CBoot * ε * x^(-η) ∧
            |dR p| ≤ CBoot * ε * x^(q + 2 - η)) →
          ∀ loss : ℝ, loss = η ∨ loss = 2 * η →
          ∀ p ∈ Q,
            let x := |p.1|
            |dev.radius p - r p| ≤ C * ε * x^(q + 2 - loss) ∧
            |partialU K dev.radius p - partialU D r p| ≤
              C * ε * (x^(2 - loss) + p.2 * x^(β - loss)) ∧
            |dU p| ≤ C * ε * x^(1 - α - loss) ∧
            |dV p| ≤ C * ε * x^(β - loss))

/-- Exterior C¹ estimates for every admissible cone cutoff. -/
abbrev extC1RectangleEstimates (requireMaximal : Bool) (n : ℕ)
    (Λ c q α β η CS CD CBoot κJ κ₁ C : ℝ) : Prop :=
  ∀ U_X ∈ Ioc (0 : ℝ) 1,
    extC1RectangleEstimatesAt requireMaximal n Λ c q α β η CS CD CBoot κJ κ₁ U_X C

/-- Shared exterior C¹ statement for the source and compatibility interfaces. -/
abbrev extC1Statement (requireMaximal : Bool) : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (Λ : ℝ), Λ < 0 →
    let c := b0c n
    let q := c^2
    let α := b0alpha n
    let β := q + 1
    let κ := kappaLN n c Λ
    ∀ η ∈ Ioc 0 ((2 - α) / 4),
    ∀ CE ≥ (1 : ℝ), ∀ CS ≥ (1 : ℝ), ∀ CD > 0, ∀ CBoot > 0,
    let A := max CE (max (4 / κ) 1)
    let κJ := 128 * A^2
    let κ₁ := min 1 (κ / (2 * CE)) * (4 : ℝ)^(-(q + 2))
    ∃ C > 0, extC1RectangleEstimates requireMaximal n Λ c q α β η CS CD CBoot κJ κ₁ C

/-- The pre-audit exterior C¹ interface for existing consumers. -/
abbrev EXT_C1_legacy : Prop := extC1Statement true

/-- Exterior C¹ bounds on the common rectangle with the supplied size, boundary
and bootstrap bounds. -/
def EXT_C1 : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (Λ : ℝ), Λ < 0 →
    let c := b0c n
    let q := c^2
    let α := b0alpha n
    let β := q + 1
    let κ := kappaLN n c Λ
    ∀ η ∈ Ioc 0 ((2 - α) / 4),
    ∀ CS ≥ (1 : ℝ), ∀ CD > 0, ∀ CBoot > 0,
    ∃ C > 0, ∀ CE ≥ (1 : ℝ),
    let A := max CE (max (4 / κ) 1)
    let κJ := 128 * A^2
    let κ₁ := min 1 (κ / (2 * CE)) * (4 : ℝ)^(-(q + 2))
    extC1RectangleEstimates false n Λ c q α β η CS CD CBoot κJ κ₁ C

/-- The common-rectangle exterior C¹ interface. -/
abbrev EXT_C1_on_rectangle : Prop := EXT_C1

end CriticalCollapse.Skel

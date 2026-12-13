module

public import CriticalCollapse.Proofs.Remainder.BootSource
public import CriticalCollapse.Proofs.Rrx294.CoordinateBounds
public import CriticalCollapse.Proofs.B0x287.Covering
public import CriticalCollapse.Proofs.NCData.Regions
public import CriticalCollapse.Section3.PhiCenterLog
public import CriticalCollapse.Section4.KappaLN

@[expose] public section

namespace CriticalCollapse.Skel

open Set B0 B0x287 C3xCont212 Elem Geom LocRi191 NCData Remainder Rrx294 P66ExtA

set_option autoImplicit false

/-- The radius, lapse and scalar size rows in EXTE-CLOSE §3.1. -/
abbrev extBootSizeRows (q β CS : ℝ) (S : Set (ℝ × ℝ))
    (L R F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  let x := |p.1|
  x / CS ≤ R p ∧ R p ≤ CS * x ∧
  CS⁻¹ ≤ -partialU S R p ∧ -partialU S R p ≤ CS ∧
  x^(q + 2) / CS ≤ partialV S R p ∧ partialV S R p ≤ CS * x^(q + 2) ∧
  x^q / CS ≤ L p ∧ L p ≤ CS * x^q ∧
  |partialU S F p| ≤ CS * x^(-1 : ℝ) ∧
  (∀ j ∈ Icc (1 : ℕ) 2,
    |((partialV S)^[j]) F p| ≤ CS * x^((j : ℝ) * β) ∧
    |((partialV S)^[j]) (fun z => Real.log (L z)) p| ≤ CS * x^((j : ℝ) * β)) ∧
  (∀ i ∈ Icc (1 : ℕ) 3, |((partialV S)^[i]) R p| ≤ CS * x^((i : ℝ) * β + 1)) ∧
  |partialU S (partialV S R) p| ≤ CS * x^β

/-- Exterior bootstrap estimates on the common rectangle after fixing the cutoffs and bounds. -/
abbrev extBootRectangleEstimates (requireMaximal : Bool) (n : ℕ)
    (Λ c q α β η CS CD Cω Cη C_cut κJ κ₁ U_X C : ℝ) : Prop :=
    ∀ uIn₀ ∈ Ico (-U_X) 0, ∀ V₀ ∈ Ioc 0 (min 1 κJ⁻¹),
    ∀ Ω r φ : ℝ × ℝ → ℝ,
      let DB := b0P n uIn₀ V₀
      let D := Ico uIn₀ (0 : ℝ) ×ˢ Icc 0 V₀
      let sizeRows := extBootSizeRows q β CS
      IsDoubleNullSolution 3 Λ DB Ω r φ →
      HasCenterData (b0D uIn₀) (phiCenterLog c)
        (paperLapse n Ω) (r ∘ toUV n) (φ ∘ toUV n) →
      IsDoubleNullSolution 3 Λ D Ω r φ →
      (∀ p ∈ D, sizeRows D Ω r φ p) →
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
        uIn < b → b < 0 → |b|^η ≤ C_cut * ε →
        VSharp ∈ Ioc 0 1 → VSharp < V₀ → 2 * VSharp ≤ VEnd → VEnd ≤ 1 →
        Q ⊆ D ∩ K →
        V 0 = 0 →
        MapsTo V (Icc 0 VEnd) (Icc 0 V₀) →
        (∀ w ∈ Icc 0 VEnd, derivWithin V (Icc 0 VEnd) w ∈ Icc κJ⁻¹ κJ) →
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
          (∀ p ∈ K, sizeRows K dev.lapse dev.radius dev.scalar p) →
          (∀ u ∈ I,
            |Gt36.bondiGammabar D₂ r₂ (u, 0) - Gt36.bondiGammabar DB r (u, 0)| ≤
              CD * ε * |u|^(2 - η) ∧
            |partialU D₂ φ₂ (u, 0) - (1 - ε) * partialU DB φ (u, 0)| ≤
              CD * ε * |u|^(1 - α - η) ∧
            partialU K dev.radius (u, 0) = partialU D₂ r₂ (u, 0) ∧
            partialU K dev.scalar (u, 0) = partialU D₂ φ₂ (u, 0) ∧
            dev.lapse (u, 0) = Ω₂ (u, 0)) →
          (∀ u ∈ I,
            let bound := Cω * ε * (1 + Real.log (1 / |u|))
            |Real.log (Ω₂ (u, 0)) - Real.log (Ω (u, 0))| ≤ bound ∧
            bound ≤ Cη * ε * |u|^(-η)) →
          let dV := fun p => partialV K dev.scalar p - (1 - ε) * partialV D φ p
          let dU := fun p => partialU K dev.scalar p - (1 - ε) * partialU D φ p
          let dω := fun p => Real.log (dev.lapse p) - Real.log (Ω p)
          let dR := fun p => partialV K dev.radius p - partialV D r p
          ∀ p ∈ Q,
            let x := |p.1|
            |dV p| ≤ C * ε * x^(β - η) ∧
            |dU p| ≤ C * ε * x^(1 - α - η) ∧
            |dω p| ≤ C * ε * x^(-η) ∧
            |dR p| ≤ C * ε * x^(q + 2 - η) ∧
            ∀ loss : ℝ, loss = η ∨ loss = 2 * η →
              outgoingDifferenceEnergy dV p.1 b p.2 ≤ C * ε^2 * x^(2 * (β - loss)) ∧
              incomingDifferenceEnergy dU p.1 b p.2 ≤ C * ε^2 * x^(2 * (2 - α - loss)) ∧
              |dev.lapse p - Ω p| ≤ C * ε * x^(q - loss) ∧
              |dR p| ≤ C * ε * x^(q + 2 - loss))

/-- Shared exterior bootstrap statement for the source and compatibility interfaces. -/
abbrev extBootStatement (requireMaximal : Bool) : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (Λ : ℝ), Λ < 0 →
    let c := b0c n
    let q := c^2
    let α := b0alpha n
    let β := q + 1
    let κ := kappaLN n c Λ
    ∀ η ∈ Ioc 0 ((2 - α) / 4),
    ∀ CE ≥ (1 : ℝ), ∀ CS ≥ (1 : ℝ), ∀ CD > 0, ∀ Cω > 0, ∀ Cη > 0, ∀ C_cut > 0,
    let A := max CE (max (4 / κ) 1)
    let κJ := 128 * A^2
    let κ₁ := min 1 (κ / (2 * CE)) * (4 : ℝ)^(-(q + 2))
    ∃ U_X > 0, U_X ≤ 1 ∧ ∃ C > 0,
    extBootRectangleEstimates requireMaximal n Λ c q α β η CS CD Cω Cη C_cut κJ κ₁ U_X C

/-- The pre-audit exterior bootstrap interface for existing consumers. -/
abbrev EXT_BOOT_legacy : Prop := extBootStatement true

/-- Exterior bootstrap on the common rectangle with the supplied size and
weighted zero-edge bounds. -/
def EXT_BOOT : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (Λ : ℝ), Λ < 0 →
    let c := b0c n
    let q := c^2
    let α := b0alpha n
    let β := q + 1
    let κ := kappaLN n c Λ
    ∀ η ∈ Ioc 0 ((2 - α) / 4),
    ∀ CS ≥ (1 : ℝ), ∀ CD > 0, ∀ Cη > 0,
    ∃ U_X > 0, U_X ≤ 1 ∧ ∃ C > 0,
    ∀ CE ≥ (1 : ℝ), ∀ Cω > 0, ∀ C_cut > 0,
    let A := max CE (max (4 / κ) 1)
    let κJ := 128 * A^2
    let κ₁ := min 1 (κ / (2 * CE)) * (4 : ℝ)^(-(q + 2))
    extBootRectangleEstimates false n Λ c q α β η CS CD Cω Cη C_cut κJ κ₁ U_X C

/-- The common-rectangle exterior bootstrap interface. -/
abbrev EXT_BOOT_on_rectangle : Prop := EXT_BOOT

end CriticalCollapse.Skel

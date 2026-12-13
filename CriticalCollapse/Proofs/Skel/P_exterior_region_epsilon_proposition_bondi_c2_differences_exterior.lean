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

/-- The six exterior Bondi comparisons at paired labels and at each field’s own radius. -/
def P_exterior_region_epsilon_proposition_bondi_c2_differences_exterior : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (Λ : ℝ), Λ < 0 →
    let c := b0c n
    let q := c^2
    let α := b0alpha n
    let β := q + 1
    let κ := kappaLN n c Λ
    ∀ η ∈ Ioc 0 ((2 - α) / 4),
    ∀ CE ≥ (1 : ℝ), ∀ CS ≥ (1 : ℝ), ∀ CBoot > 0, ∀ CC1 > 0, ∀ CD2 > 0, ∀ CB > 0,
    let A := max CE (max (4 / κ) 1)
    let κJ := 128 * A^2
    let κ₁ := min 1 (κ / (2 * CE)) * (4 : ℝ)^(-(q + 2))
    ∃ U_X > 0, U_X ≤ 1 ∧ ∃ C > 0,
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
          IsDoubleNullSolution 3 Λ K dev.lapse dev.radius dev.scalar →
          let dV := fun p => partialV K dev.scalar p - (1 - ε) * partialV D φ p
          let dU := fun p => partialU K dev.scalar p - (1 - ε) * partialU D φ p
          let ω := fun p => Real.log (Ω p)
          let ωε := fun p => Real.log (dev.lapse p)
          (∀ p ∈ Q,
            let x := |p.1|
            let size := fun (S : Set (ℝ × ℝ)) (L R : ℝ × ℝ → ℝ) =>
              x / CS ≤ R p ∧ R p ≤ CS * x ∧
              x^q / CS ≤ L p ∧ L p ≤ CS * x^q ∧
              x^(q + 2) / CS ≤ partialV S R p ∧ partialV S R p ≤ CS * x^(q + 2)
            size D Ω r ∧ size K dev.lapse dev.radius ∧
            |ωε p - ω p| ≤ CBoot * ε * x^(-η) ∧
            |partialV K dev.radius p - partialV D r p| ≤ CBoot * ε * x^(q + 2 - η)) →
          (∀ p ∈ Q,
            let x := |p.1|
            |dev.radius p - r p| ≤ CC1 * ε * x^(q + 2 - η) ∧
            |partialU K dev.radius p - partialU D r p| ≤
              CC1 * ε * (x^(2 - η) + p.2 * x^(β - η)) ∧
            |dU p| ≤ CC1 * ε * x^(1 - α - η) ∧
            |dV p| ≤ CC1 * ε * x^(β - η)) →
          (∀ p ∈ Q,
            let x := |p.1|
            let w := ε * x^(-η)
            |partialV K ωε p - partialV D ω p| ≤ CD2 * w * x^β ∧
            |partialV K (partialV K dev.radius) p - partialV D (partialV D r) p| ≤
              CD2 * w * x^(2 * β + 1) ∧
            |partialV K (partialV K dev.scalar) p - (1 - ε) * partialV D (partialV D φ) p| ≤
              CD2 * w * x^(2 * β)) →
          let L := Icc (0 : ℝ) VSharp
          let R := fun u v => r (u, v)
          let RE := fun u v => dev.radius (u, v)
          let J := fun u => Icc (R u 0) (R u VSharp)
          let JE := fun u => Icc (RE u 0) (RE u VSharp)
          let Z := fun u => Function.invFunOn (R u) L
          let ZE := fun u => Function.invFunOn (RE u) L
          let γB := fun u ρ => Gt36.bondiGamma D Ω r (u, Z u ρ)
          let γE := fun u ρ => Gt36.bondiGamma K dev.lapse dev.radius (u, ZE u ρ)
          let g := fun u ρ => Gt36.bondiGammabar D r (u, Z u ρ)
          let gE := fun u ρ => Gt36.bondiGammabar K dev.radius (u, ZE u ρ)
          let Φ := fun u ρ => φ (u, Z u ρ)
          let ΦE := fun u ρ => dev.scalar (u, ZE u ρ)
          let N := fun u ρ => partialU D φ (u, Z u ρ)
          let NE := fun u ρ => partialU K dev.scalar (u, ZE u ρ)
          (∀ u ∈ I,
            let size := fun (S : Set ℝ) (R₁ γ₁ g₁ Φ₁ N₁ : ℝ → ℝ) =>
              ContDiffOn ℝ 3 γ₁ S ∧ ContDiffOn ℝ 3 g₁ S ∧
              ContDiffOn ℝ 3 Φ₁ S ∧ ContDiffOn ℝ 3 N₁ S ∧
              ∀ v ∈ L,
                let ρ := R₁ v
                CB⁻¹ / |u|^2 ≤ γ₁ ρ ∧ γ₁ ρ ≤ CB / |u|^2 ∧
                (∀ j ∈ Icc (1 : ℕ) 3,
                  |iteratedDerivWithin j γ₁ S ρ| ≤ CB / |u|^(j + 2)) ∧
                |g₁ ρ| ≤ CB ∧
                (∀ j ∈ Icc (1 : ℕ) 3,
                  |iteratedDerivWithin j g₁ S ρ| ≤ CB / |u|^j) ∧
                (∀ j ∈ Icc (1 : ℕ) 3,
                  |iteratedDerivWithin j Φ₁ S ρ| ≤ CB / |u|^j) ∧
                |N₁ ρ| ≤ CB / |u| ∧
                (∀ j ∈ Icc (1 : ℕ) 3,
                  |iteratedDerivWithin j N₁ S ρ| ≤ CB / |u|^(j + 1)) ∧
                derivWithin N₁ S ρ = (g₁ ρ * derivWithin Φ₁ S ρ / 2 - N₁ ρ) / (2 * ρ)
            size (J u) (R u) (γB u) (g u) (Φ u) (N u) ∧
            size (JE u) (RE u) (γE u) (gE u) (ΦE u) (NE u)) →
          ∀ loss : ℝ, loss = η ∨ loss = 2 * η →
          ∀ u ∈ I, ∀ v ∈ L,
            let x := |u|
            let ρ := R u v
            let ρE := RE u v
            (∀ i : ℕ, i ≤ 2 →
              |iteratedDerivWithin i (γE u) (JE u) ρE -
                iteratedDerivWithin i (γB u) (J u) ρ| ≤ C * ε * x^(-2 - (i : ℝ) - loss)) ∧
            |gE u ρE - g u ρ| ≤ C * ε * (x^(2 - loss) + v * x^(β - loss)) ∧
            (∀ j ∈ Icc (1 : ℕ) 2,
              |iteratedDerivWithin j (gE u) (JE u) ρE -
                iteratedDerivWithin j (g u) (J u) ρ| ≤ C * ε * x^(-(j : ℝ) - loss)) ∧
            (∀ j ∈ Icc (1 : ℕ) 2,
              |iteratedDerivWithin j (ΦE u) (JE u) ρE -
                (1 - ε) * iteratedDerivWithin j (Φ u) (J u) ρ| ≤ C * ε * x^(-(j : ℝ) - loss)) ∧
            |NE u ρE - (1 - ε) * N u ρ| ≤ C * ε * x^(1 - α - loss) ∧
            |derivWithin (NE u) (JE u) ρE -
              (1 - ε) * derivWithin (N u) (J u) ρ| ≤ C * ε * x^(-2 - loss)

end CriticalCollapse.Skel

module

public import CriticalCollapse.Proofs.P66ExtA.Definition62Root
public import CriticalCollapse.Proofs.P66ExtA.ExteriorAssembly
public import CriticalCollapse.Proofs.Remainder.BootSource
public import CriticalCollapse.Proofs.RiiEps.BackgroundClosed

@[expose] public section

namespace CriticalCollapse.Skel

open Set B0 B0x287 BnChainA DoubleNull Elem Geom LocRi191 NCData P66ExtA Remainder

set_option autoImplicit false

/-- The full exterior of the prescribed Definition 6.2 development, with estimates on the
natural and common widths and scalar convergence on the retained initial cone. -/
def P_exterior_region_epsilon_proposition : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (Λ : ℝ), Λ < 0 →
    let c := b0c n
    let q := c^2
    let α := b0alpha n
    let κ := kappaLN n c Λ
    ∀ η ∈ Ioc (0 : ℝ) (min (1 / (4 * (n : ℝ))) ((2 - α) / 4)),
    ∀ CE ≥ (1 : ℝ),
    let κ₁ := min 1 (κ / (2 * CE)) * (4 : ℝ)^(-(q + 2))
    ∃ U > 0, U ≤ 1 ∧ ∃ VStar > 0, VStar ≤ 1 ∧ ∃ C > 0,
    ∀ uIn ∈ Ico (-U) 0, ∀ V₀ ∈ Ioc 0 VStar,
    ∀ Ωb rb φb : ℝ × ℝ → ℝ,
    let DB := b0P n uIn V₀
    IsDoubleNullSolution 3 Λ DB Ωb rb φb →
    (∀ k : ℕ, 2 ≤ k →
      IsDoubleNullSolution k Λ (b0D uIn) (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n)) →
    HasCenterData (b0D uIn) (phiCenterLog c)
      (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) →
    HasCurveCData c Λ uIn (b0D uIn) CE
      (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) →
    (∀ p ∈ regionExt uIn V₀,
        CE⁻¹ * |Real.log (-p.1)| ≤ |φb p| ∧ |φb p| ≤ CE * |Real.log (-p.1)| ∧
        CE⁻¹ * |p.1|⁻¹ ≤ |partialU (regionExt uIn V₀) φb p| ∧
        |partialU (regionExt uIn V₀) φb p| ≤ CE * |p.1|⁻¹ ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V₀))^[j] φb) p| ≤
            CE * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V₀))^[j - 1]
            (partialU (regionExt uIn V₀) (partialV (regionExt uIn V₀) φb))) p| ≤
              CE * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1) - 1)) ∧
        |rb p + p.1 / 2| ≤ CE * |p.1| ^ (b0c n ^ (2 : ℕ) + 2) ∧
        |partialU (regionExt uIn V₀) rb p + 1 / 2| ≤
          CE * |p.1| ^ (b0c n ^ (2 : ℕ) + 1) ∧
        |partialV (regionExt uIn V₀) rb p - (kappaLN n (b0c n) Λ) / 2 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2)| ≤
          CE * (|(kappaLN n (b0c n) Λ) / 2 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2)| * |p.1| ^ (2 - b0alpha n)) ∧
        (∀ i : ℕ, i ≤ 4 → |((partialV (regionExt uIn V₀))^[i] rb) p| ≤
          CE * |p.1| ^ ((i : ℝ) * (b0c n ^ (2 : ℕ) + 1) + 1)) ∧
        |partialU (regionExt uIn V₀) rb p| ≤ CE ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ 4 →
          |((partialV (regionExt uIn V₀))^[i - 1]
            (partialU (regionExt uIn V₀) (partialV (regionExt uIn V₀) rb))) p| ≤
              CE * |p.1| ^ ((i : ℝ) * (b0c n ^ (2 : ℕ) + 1))) ∧
        CE⁻¹ * |p.1| ^ (b0c n ^ (2 : ℕ)) ≤ Ωb p ∧ Ωb p ≤ CE * |p.1| ^ (b0c n ^ (2 : ℕ)) ∧
        |partialU (regionExt uIn V₀) Ωb p| ≤ CE * |p.1| ^ (b0c n ^ (2 : ℕ) - 1) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V₀))^[j] (fun p => Real.log (Ωb p))) p| ≤
            CE * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V₀))^[j - 1]
            (partialU (regionExt uIn V₀)
              (partialV (regionExt uIn V₀) (fun p => Real.log (Ωb p))))) p| ≤
            CE * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1) - 1))) →
    ∀ VSharp ∈ Ioc 0 (min (κ₁ * V₀ / 2) V₀),
    ∃ εStar > 0, εStar ≤ min 1 (eps1 uIn) ∧ ∃ CIn > 0,
    ∀ ε ∈ Ioo 0 εStar,
      let t := uEps ε
      let T := bnTildeV n uIn V₀ Ωb rb ε
      let a₀ := phiCenterLog ((1 - ε) * c)
      ∀ (K J : ℝ → ℝ) (XL : ℝ → ℝ × ℝ × ℝ),
        IsIncrDiffeoOn 4 K (Function.invFunOn K (Icc (b0VGamma n t) V₀))
          (Icc (b0VGamma n t) V₀) (Icc t (K V₀)) →
        (∀ V, HasDerivAt K (J V) V ∧ 0 < J V) →
        EqOn K (GammaCe.inverseOutgoingChart n) (Icc (b0VGamma n t) (b0VC n Λ t)) →
        ∀ dev : BackwardDevelopment 3 Λ (kM uIn t (K V₀)) (dataM uIn t (K V₀))
          centerLine a₀ (fun p => Real.exp (Gcc258.mixedDatum t a₀ XL p).2.1)
          (fun p => (Gcc258.mixedDatum t a₀ XL p).1) (fun p => (Gcc258.mixedDatum t a₀ XL p).2.2),
        IsMaximalBackwardDevelopment dev →
        (∀ V ∈ Icc (b0VGamma n t) V₀,
          let s := partialV DB rb (t, V)
          let γ := Gt36.bondiGamma DB Ωb rb (t, V)
          dev.radius (t, K V) = rb (t, V) ∧
          dev.scalar (t, K V) = (1 - ε) * φb (t, V) ∧
          dev.lapse (t, K V) * J V = (2 : ℝ)^(ε * (2 - ε)) * γ^((1 - ε)^2) * s) →
        let W := T V₀
        let H := K ∘ Function.invFunOn T (Icc 0 V₀)
        let Q := exteriorRectangle uIn t W
        let QSharp := exteriorRectangle uIn t VSharp
        let Ω := outgoingChartLapse (Icc 0 W) H dev.lapse
        let r := outgoingChartField H dev.radius
        let φ := outgoingChartField H dev.scalar
        uIn < t ∧ t < 0 ∧
        IsIncrDiffeoOn 4 T (Function.invFunOn T (Icc 0 V₀)) (Icc 0 V₀) (Icc 0 W) ∧
        0 < VSharp ∧ VSharp < V₀ ∧ 2 * VSharp ≤ W ∧
        outgoingChartDomain (Icc uIn t) (Icc 0 W) H dev.domain = Q ∧
        QSharp ⊆ DB ∩ Q ∧
        IsDoubleNullSolution 3 Λ Q Ω r φ ∧
        (∀ V ∈ Icc 0 V₀,
          r (t, T V) = rb (t, V) ∧ φ (t, T V) = (1 - ε) * φb (t, V) ∧
          Ω (t, T V) = |t|^(-ε * q * (2 - ε)) * Ωb (t, V)) ∧
        (∀ p ∈ Q,
          let x := |p.1|
          |r p + p.1 / 2| ≤ C * x^(q + 2) ∧
          |partialU Q r p + 1 / 2| ≤ C * x^(q + 1) ∧
          C⁻¹ * x^(q + 2) ≤ partialV Q r p ∧ partialV Q r p ≤ C * x^(q + 2) ∧
          (∀ i : ℕ, i ≤ 4 → |((partialV Q)^[i] r) p| ≤ C * x^((i : ℝ) * (q + 1) + 1)) ∧
          C⁻¹ * x^q ≤ Ω p ∧ Ω p ≤ C * x^q ∧
          (∀ j ∈ Icc (1 : ℕ) 3,
            |((partialV Q)^[j] (fun z => Real.log (Ω z))) p| ≤ C * x^((j : ℝ) * (q + 1)) ∧
            |((partialV Q)^[j] φ) p| ≤ C * x^((j : ℝ) * (q + 1))) ∧
          |partialU Q φ p| ≤ C * x^(-1 : ℝ)) ∧
        (let Γ := Gt36.bondiGamma Q Ω r
         let G := Gt36.bondiGammabar Q r
         let N := partialU Q φ
         (∀ u ∈ Icc uIn t,
           let J := Icc (r (u, 0)) (r (u, W))
           ContDiffOn ℝ 3 (exteriorBondiRadialAt Q r Γ 0 u) J ∧
           ContDiffOn ℝ 3 (exteriorBondiRadialAt Q r G 0 u) J ∧
           ContDiffOn ℝ 3 (exteriorBondiRadialAt Q r φ 0 u) J ∧
           ContDiffOn ℝ 3 (exteriorBondiRadialAt Q r N 0 u) J) ∧
         ∀ p ∈ Q,
           let x := |p.1|
           C⁻¹ * x^(-2 : ℝ) ≤ Γ p ∧ Γ p ≤ C * x^(-2 : ℝ) ∧
           |G p| ≤ C ∧ |N p| ≤ C * x^(-1 : ℝ) ∧
           ∀ j ∈ Icc (1 : ℕ) 3,
             |exteriorBondiRadialAt Q r Γ j p.1 (r p)| ≤ C * x^(-2 - (j : ℝ)) ∧
             |exteriorBondiRadialAt Q r G j p.1 (r p)| ≤ C * x^(-(j : ℝ)) ∧
             |exteriorBondiRadialAt Q r φ j p.1 (r p)| ≤ C * x^(-(j : ℝ)) ∧
             |exteriorBondiRadialAt Q r N j p.1 (r p)| ≤ C * x^(-1 - (j : ℝ))) ∧
        (∀ p ∈ QSharp,
          let x := |p.1|
          let dV := fun z => partialV Q φ z - (1 - ε) * partialV DB φb z
          let dU := fun z => partialU Q φ z - (1 - ε) * partialU DB φb z
          outgoingDifferenceEnergy dV p.1 t p.2 ≤ C * ε^2 * x^(2 * (q + 1 - 2 * η)) ∧
          incomingDifferenceEnergy dU p.1 t p.2 ≤ C * ε^2 * x^(2 * (2 - α - 2 * η)) ∧
          |Ω p - Ωb p| ≤ C * ε * x^(q - 2 * η) ∧
          |partialV Q r p - partialV DB rb p| ≤ C * ε * x^(q + 2 - 2 * η)) ∧
        (∀ p ∈ QSharp,
          let x := |p.1|
          |r p - rb p| ≤ C * ε * x^(q + 2 - 2 * η) ∧
          |partialU Q r p - partialU DB rb p| ≤
            C * ε * (x^(2 - 2 * η) + p.2 * x^(q + 1 - 2 * η)) ∧
          |partialU Q φ p - (1 - ε) * partialU DB φb p| ≤ C * ε * x^(1 - α - 2 * η) ∧
          |partialV Q φ p - (1 - ε) * partialV DB φb p| ≤ C * ε * x^(q + 1 - 2 * η)) ∧
        (let Γ := Gt36.bondiGamma Q Ω r
         let Γb := Gt36.bondiGamma DB Ωb rb
         let G := Gt36.bondiGammabar Q r
         let Gb := Gt36.bondiGammabar DB rb
         let N := partialU Q φ
         let Nb := partialU DB φb
         ∀ p ∈ QSharp,
           let x := |p.1|
           (∀ i : ℕ, i ≤ 2 →
             |exteriorBondiRadialAt Q r Γ i p.1 (r p) -
               exteriorBondiRadialAt DB rb Γb i p.1 (rb p)| ≤ C * ε * x^(-2 - (i : ℝ) - 2 * η)) ∧
           |G p - Gb p| ≤ C * ε * (x^(2 - 2 * η) + p.2 * x^(q + 1 - 2 * η)) ∧
           (∀ j ∈ Icc (1 : ℕ) 2,
             |exteriorBondiRadialAt Q r G j p.1 (r p) -
               exteriorBondiRadialAt DB rb Gb j p.1 (rb p)| ≤ C * ε * x^(-(j : ℝ) - 2 * η) ∧
             |exteriorBondiRadialAt Q r φ j p.1 (r p) -
               (1 - ε) * exteriorBondiRadialAt DB rb φb j p.1 (rb p)| ≤
                 C * ε * x^(-(j : ℝ) - 2 * η)) ∧
           |N p - (1 - ε) * Nb p| ≤ C * ε * x^(1 - α - 2 * η) ∧
           |exteriorBondiRadialAt Q r N 1 p.1 (r p) -
             (1 - ε) * exteriorBondiRadialAt DB rb Nb 1 p.1 (rb p)| ≤ C * ε * x^(-2 - 2 * η)) ∧
        (let I := Icc uIn (H VSharp)
         let R := fun ξ => dev.radius (uIn, ξ)
         let fε := fun ρ => dev.scalar (uIn, Function.invFunOn R I ρ)
         let JE := Icc (R (K 0)) (R (H VSharp))
         let J := Icc 0 (rb (uIn, V₀))
         let f := RiiEps.backgroundConeData n uIn V₀ rb φb
         (fun w => r (uIn, w)) '' Icc 0 VSharp = JE ∧ JE ⊆ J ∧
         ∀ ρ ∈ JE, ∀ i : ℕ, i ≤ 2 →
           |iteratedDerivWithin i fε JE ρ - iteratedDerivWithin i f J ρ| ≤ CIn * ε)

end CriticalCollapse.Skel

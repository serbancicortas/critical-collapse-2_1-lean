module

public import CriticalCollapse.Proofs.P66ExtA.Definition62Root
public import CriticalCollapse.Proofs.P66ExtA.ExteriorAssembly
public import CriticalCollapse.Proofs.Remainder.BootSource
public import CriticalCollapse.Proofs.RiiEps.BackgroundClosed

@[expose] public section

namespace CriticalCollapse.Skel

open Set B0 B0x287 BnChainA DoubleNull Elem Geom LocRi191 NCData P66ExtA Remainder

set_option autoImplicit false

/-- The sections 5 and 6 width thresholds persist on every later incoming cone.
The exterior existence and difference estimates use the same fixed background width. -/
def COV_V6 : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (Λ : ℝ), Λ < 0 →
    let c := b0c n
    let q := c^2
    let α := b0alpha n
    let κ := kappaLN n c Λ
    ∀ η ∈ Ioc (0 : ℝ) (min (1 / (4 * (n : ℝ))) ((2 - α) / 4)),
    ∀ CE ≥ (1 : ℝ),
    let κ₁ := min 1 (κ / (2 * CE)) * (4 : ℝ)^(-(q + 2))
    ∃ U₆ > 0, U₆ ≤ 1 ∧ ∃ W₆ > 0, W₆ ≤ 1 ∧ ∃ C > 0,
    ∀ U₅ W₅ : ℝ, 0 < U₅ → 0 < W₅ →
    ∀ uIn₀ ∈ Ico (-(min U₅ U₆)) 0, ∀ V₀ ∈ Ioc 0 (min W₅ W₆),
    ∀ Ωb rb φb : ℝ × ℝ → ℝ,
    let DB₀ := b0P n uIn₀ V₀
    IsDoubleNullSolution 3 Λ DB₀ Ωb rb φb →
    (∀ k : ℕ, 2 ≤ k →
      IsDoubleNullSolution k Λ (b0D uIn₀) (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n)) →
    HasCenterData (b0D uIn₀) (phiCenterLog c)
      (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) →
    HasCurveCData c Λ uIn₀ (b0D uIn₀) CE
      (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) →
    (∀ p ∈ regionExt uIn₀ V₀,
        CE⁻¹ * |Real.log (-p.1)| ≤ |φb p| ∧ |φb p| ≤ CE * |Real.log (-p.1)| ∧
        CE⁻¹ * |p.1|⁻¹ ≤ |partialU (regionExt uIn₀ V₀) φb p| ∧
        |partialU (regionExt uIn₀ V₀) φb p| ≤ CE * |p.1|⁻¹ ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn₀ V₀))^[j] φb) p| ≤
            CE * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn₀ V₀))^[j - 1]
            (partialU (regionExt uIn₀ V₀) (partialV (regionExt uIn₀ V₀) φb))) p| ≤
              CE * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1) - 1)) ∧
        |rb p + p.1 / 2| ≤ CE * |p.1| ^ (b0c n ^ (2 : ℕ) + 2) ∧
        |partialU (regionExt uIn₀ V₀) rb p + 1 / 2| ≤
          CE * |p.1| ^ (b0c n ^ (2 : ℕ) + 1) ∧
        |partialV (regionExt uIn₀ V₀) rb p - (kappaLN n (b0c n) Λ) / 2 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2)| ≤
          CE * (|(kappaLN n (b0c n) Λ) / 2 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2)| * |p.1| ^ (2 - b0alpha n)) ∧
        (∀ i : ℕ, i ≤ 4 → |((partialV (regionExt uIn₀ V₀))^[i] rb) p| ≤
          CE * |p.1| ^ ((i : ℝ) * (b0c n ^ (2 : ℕ) + 1) + 1)) ∧
        |partialU (regionExt uIn₀ V₀) rb p| ≤ CE ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ 4 →
          |((partialV (regionExt uIn₀ V₀))^[i - 1]
            (partialU (regionExt uIn₀ V₀) (partialV (regionExt uIn₀ V₀) rb))) p| ≤
              CE * |p.1| ^ ((i : ℝ) * (b0c n ^ (2 : ℕ) + 1))) ∧
        CE⁻¹ * |p.1| ^ (b0c n ^ (2 : ℕ)) ≤ Ωb p ∧ Ωb p ≤ CE * |p.1| ^ (b0c n ^ (2 : ℕ)) ∧
        |partialU (regionExt uIn₀ V₀) Ωb p| ≤ CE * |p.1| ^ (b0c n ^ (2 : ℕ) - 1) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn₀ V₀))^[j] (fun p => Real.log (Ωb p))) p| ≤
            CE * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn₀ V₀))^[j - 1]
            (partialU (regionExt uIn₀ V₀)
              (partialV (regionExt uIn₀ V₀) (fun p => Real.log (Ωb p))))) p| ≤
            CE * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1) - 1))) →
    let V₆ := V₀
    let VSharp := min (κ₁ * V₀ / 2) V₆
    VSharp = κ₁ * V₀ / 2 ∧
    ∀ uIn ∈ Ico uIn₀ 0,
      |uIn| ≤ min U₅ U₆ ∧ V₆ ≤ min W₅ W₆ ∧
      let DB := b0P n uIn V₀
      ∃ εStar > 0, εStar ≤ min 1 (eps1 uIn) ∧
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
            |partialV Q φ p - (1 - ε) * partialV DB φb p| ≤ C * ε * x^(q + 1 - 2 * η))

end CriticalCollapse.Skel

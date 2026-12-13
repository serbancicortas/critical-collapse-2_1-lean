module

public import CriticalCollapse.Proofs.Skel.P_region_ii_epsilon_part_1_proposition_c1_difference_double_null

@[expose] public section
namespace CriticalCollapse.Cond

open Set B0 B0x287 Elem NCData O2Chain

/-- Proposition 6.4 (L.2607–2612). On the prescribed development the C¹
interface takes the two logarithmic bounds and the weak outgoing energy.
The v2 predecessor derives the background and matching-curve rows. -/
theorem firstStrip_prescribedC1_of_logEnergy
    (hC1 : Skel.P_region_ii_epsilon_part_1_proposition_c1_difference_double_null) :
  ∀ (n : ℕ), 4 ≤ n → ∀ (Λ : ℝ), Λ < 0 →
    let c := b0c n
    let α := alphaC c
    ∃ η₀ > 0, η₀ ≤ (2 - α) / 40 ∧
    ∀ η ∈ Ioc (0 : ℝ) η₀,
    let θ := η / (40 * (n : ℝ))
    ∀ C₀ > 0, ∀ Cb₁ > 0,
    ∃ C > 0, ∃ U > 0, ∃ E > 0, E ≤ 1 / (200 * (n : ℝ)^2) ∧
    ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog c)
        (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) →
    ∀ ε ∈ Ioo (0 : ℝ) (min E (eps1 uIn)),
      let d := cEps c ε
      let S := RrChainC.firstStrip c Λ uIn ε
      let T := EpsChainB.firstStripV n c Λ uIn ε
      let D := b0D uIn
      let Ω := paperLapse n Ωb
      let r := rb ∘ toUV n
      let φ := φb ∘ toUV n
      ∀ (De : Set (ℝ × ℝ)) (Ωe re φe : ℝ × ℝ → ℝ),
        S ⊆ De → regionIEps uIn (uEps ε) c Λ ε ⊆ De →
        IsDoubleNullSolution 3 Λ De Ωe re φe → HasCenterData De (phiCenterLog d) Ωe re φe →
        (∀ v, (uEps ε,v) ∈ regionIEps uIn (uEps ε) c Λ ε →
          re (uEps ε,v) = r (uEps ε,v) ∧ φe (uEps ε,v) = (1-ε)*φ (uEps ε,v)) →
        (∀ p ∈ S, 0 < partialV De re p) →
      let γ := Model2.renormLapse D Ω r
      let γe := Model2.renormLapse De Ωe re
      let dv := chartVPartial n (c^2) D r
      let dve := chartVPartial (RrChainC.firstStripIndex c ε) (d^2) De re
      let ell := fun u : ℝ => 1 + Real.log (1 / |u|)
      (∀ p ∈ S,
        |Real.log (γe p / γ p)| ≤ (2 * C₀) * ε * ell p.1 ∧
        |Real.log (dve p) - Real.log (dv p)| ≤ (2 * C₀) * ε * ell p.1) →
      let inv := fun z : ℝ × ℝ => (z.1, b0vOfV n z.2)
      let R := re ∘ inv
      let Φ := φe ∘ inv
      let scaled := fun z => (1 - ε) * φb z
      let P := differenceV T n ε Φ scaled
      let Q := differenceU T Φ scaled
      let ΔuR := differenceU T R rb
      let ΔVuR := differenceV T n ε (partialU T R) (partialU T rb)
      (∀ z ∈ T, EpsChainB.differenceEnergyV n c Λ uIn ε Φ φb z ≤
        (8 * Cb₁) * ε^2 * |z.1|^(α + c^2 - 1 - 4 * θ)) →
      ∀ z ∈ T,
        let x := |z.1|
        let y := |z.2|
        |R z - rb z| ≤ C * ε * x^(c^2 + 2 - η) ∧
        |ΔuR z| ≤ C * ε * x^(2 - η) ∧
        |ΔVuR z| ≤ C * ε * (x^(c^2 + 1 - η) + y^(2 * (n : ℝ) - 1 - η) * x^(-1 : ℝ)) ∧
        |Q z| ≤ C * ε * x^(1 - α - η) ∧
        |P z| ≤ C * ε * (x^(c^2 + 1 - η) + y^((n : ℝ) - 1 - η) * x^(-(1 / 2 : ℝ))) ∧
        |differenceV T n ε (γe ∘ inv) (γ ∘ inv) z| ≤
          C * ε * (x^(c^2 - 1 - η) + y^(2 * (n : ℝ) - 2 - η) * x^(-c^2 - 4)) :=
  hC1

end CriticalCollapse.Cond

module

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.WeakBootstrap
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.EnergyChartReadings
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.MatchingData
import CriticalCollapse.Proofs.RrChainE.FirstStripPhysicalBootstrapEnergy
import CriticalCollapse.Proofs.MiscBGB.PhysicalSolution

@[expose] public section
namespace CriticalCollapse.Cond

open Set B0 B0x287 Elem Geom O2Chain NCData MiscBGB RiiEps EpsChainB

/-- Proposition 6.4, lines 2574–2582. The energy and logarithmic
bootstraps close on the same mixed solution that carries the frozen data. -/
theorem firstStrip_prescribedClosedBootstrap :
  ∀ (n : ℕ), 4 ≤ n → ∀ (Λ : ℝ), Λ < 0 →
    let c := b0c n
    let α := alphaC c
    ∃ η₀ > 0, η₀ ≤ (2 - α) / 40 ∧
    ∀ η ∈ Ioc (0 : ℝ) η₀,
    let θ := η / (40*(n:ℝ))
    ∃ C₀ > 0, ∃ Cb₁ > 0, ∃ Cb₂ > 0,
    let M₃ := 2 * C₀
    let M₄ := 2 * C₀
    let M₁ := 8 * Cb₁
    let M₂ := 4 * Cb₂
    ∃ U > 0, ∃ E > 0, E ≤ 1 / (200 * (n : ℝ)^2) ∧
    ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog c)
        (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) →
    ∀ ε ∈ Ioo (0 : ℝ) (min E (eps1 uIn)),
      let d := cEps c ε
      let S := RrChainC.firstStrip c Λ uIn ε
      let D := b0D uIn
      let Ω := paperLapse n Ωb
      let r := rb ∘ toUV n
      let I := NCData.regionIEps uIn (uEps ε) c Λ ε
      let De := I ∪ S
      ∀ Ωe re φe : ℝ × ℝ → ℝ, uIn < uEps ε → De ⊆ D → IsDoubleNullSolution 3 Λ De Ωe re φe →
        HasCenterData De (phiCenterLog d) Ωe re φe → HasCenterData I (phiCenterLog d) Ωe re φe →
        (∀ v, (uEps ε,v) ∈ I → re (uEps ε,v) = r (uEps ε,v) ∧
          φe (uEps ε,v) = (1-ε)*φb (toUV n (uEps ε,v))) →
      let γ := Model2.renormLapse D Ω r
      let γe := Model2.renormLapse De Ωe re
      let dv := chartVPartial n (c^2) D r
      let dve := chartVPartial (RrChainC.firstStripIndex c ε) (d^2) De re
      let Φ := fun p : ℝ × ℝ => φe (p.1, b0vOfV n p.2)
      let E₁ := EpsChainB.differenceEnergyV n c Λ uIn ε Φ φb
      let E₂ := EpsChainB.differenceEnergyU n c Λ uIn ε Φ φb
      let β₁ := α + c^2 - 1 - 4 * θ
      let β₂ := (5 * (n : ℝ) - 1) / (4 * (n : ℝ)^2) - 4 * θ
      let ell := fun u : ℝ => 1 + Real.log (1 / |u|)
      let L₃ := fun p => |Real.log (γe p / γ p)|
      let L₄ := fun p => |Real.log (dve p) - Real.log (dv p)|
      let bootstrap := fun p : ℝ × ℝ =>
        E₁ (toUV n p) ≤ M₁ * ε^2 * |p.1|^β₁ ∧
        E₂ (toUV n p) ≤ M₂ * ε^2 * |p.1|^β₂ ∧
        L₃ p ≤ M₃ * ε * ell p.1 ∧ L₄ p ≤ M₄ * ε * ell p.1
      (∀ p ∈ S, 0 < partialV De re p) →
      ∀ p ∈ S, bootstrap p := by
  intro n hn Λ hΛ c α
  obtain ⟨η₀,hη₀,hcap,H⟩ := firstStrip_prescribedWeakBootstrap n hn Λ hΛ
  refine ⟨η₀,hη₀,hcap,?_⟩
  intro η hη θ
  obtain ⟨C₀,hC₀,Cb₁,hCb₁,Cb₂,hCb₂,U,hU,E,hE,hcap,H⟩ := H η hη
  refine ⟨C₀,hC₀,Cb₁,hCb₁,Cb₂,hCb₂,U,hU,E,hE,hcap,?_⟩
  intro a ha V₀ hV Ωb rb φb hs hc ε he d S D Ω r I De Ωe re φe _ hDB hse hce hci htr
  exact H a ha V₀ hV Ωb rb φb hs hc ε he De Ωe re φe
    subset_union_right subset_union_left hDB hse hce hci htr

end CriticalCollapse.Cond

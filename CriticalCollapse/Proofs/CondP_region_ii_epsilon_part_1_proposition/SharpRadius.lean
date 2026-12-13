module

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.BackgroundCoefficients
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.MatchingData
public import CriticalCollapse.Proofs.EpsChainB.Bootstrap
import CriticalCollapse.Proofs.FrontierSEG3.Main
import CriticalCollapse.Proofs.LocRi191.RegionPast
import CriticalCollapse.Proofs.RrChainB.FirstStripConstructedContract

@[expose] public section
namespace CriticalCollapse.Cond

open Set B0 B0x287 Elem NCData O2Chain

/-- Proposition 6.4, lines 2609–2614. The two weak logarithmic comparisons
give the sharp radius estimates and the signed mixed-radius identity on the
prescribed development. The matching and background constants are uniform. -/
theorem firstStrip_prescribedSharpRadius :
  ∀ (n : ℕ), 4 ≤ n → ∀ (Λ : ℝ), Λ < 0 →
    let c := b0c n
    let α := alphaC c
    ∃ η₀ > 0, η₀ ≤ (2 - α) / 40 ∧
    ∀ η ∈ Ioc (0 : ℝ) η₀,
    let θ := η / (40 * (n : ℝ))
    ∀ C₀ > 0,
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
      ∀ z ∈ T,
        let p := inv z
        let mixed := differenceV T n ε (partialU T R) (partialU T rb) z
        |R z - rb z| ≤ C * θ⁻¹ * ε * |z.1|^(c^2 + 2 - θ) ∧
        |differenceU T R rb z| ≤ C * θ⁻¹ * ε * |z.1|^(2 - θ) ∧
        |mixed| ≤ C * θ⁻¹ * ε * |z.1|^(c^2 + 1 - θ) ∧
        mixed = (Λ / 2) * γ p * r p * dv p *
          ((1 + (γe p / γ p - 1)) * (1 + (R z - rb z) / r p) *
            Real.exp (Real.log (dve p) - Real.log (dv p)) - 1) := by
  intro n hn Λ hΛ c α
  obtain ⟨η₀,hη₀,hηBound,HC⟩ := FrontierSEG3.iifR n hn Λ hΛ
  refine ⟨η₀,hη₀,hηBound,?_⟩
  intro η hη θ C₀ hC₀
  obtain ⟨C,hC,U,hU,E,hE,hcap,H⟩ := HC η hη C₀ hC₀
  obtain ⟨Ur,hUr,Er,hEr,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,HR⟩ :=
    RrChainB.rr64B1_constructedSourceContract hn hΛ 0 le_rfl
  refine ⟨C,hC,min U Ur,lt_min hU hUr,min E Er,lt_min hE hEr,
    (min_le_left _ _).trans hcap,?_⟩
  intro uIn hu V₀ hV₀ Ωb rb φb hs hc ε he d S T D Ω r φ De Ωe re φe
    hSD hID hse hce htr _ γ γe dv dve ell hlogs inv R z hz
  have cone {a : ℝ} (ha : min U Ur ≤ a) : uIn ∈ Ico (-a) 0 :=
    ⟨(neg_le_neg ha).trans hu.1,hu.2⟩
  have cut {a : ℝ} (ha : min E Er ≤ a) : ε ∈ Ioo 0 (min a (eps1 uIn)) :=
    ⟨he.1,he.2.trans_le (min_le_min_right _ ha)⟩
  obtain ⟨_,_,_,_,_,_,_,_,hUnique,_⟩ :=
    HR uIn (cone (min_le_right _ _)) V₀ hV₀ Ωb rb φb hs hc ε (cut (min_le_right _ _))
  have hCenterI := LocRi191.hasCenterData_restrict
    (LocRi191.gtContU_solution_two hse) hce hID hUnique
  obtain ⟨h₁,_,h₂,h₃,h₄⟩ := H uIn (cone (min_le_left _ _)) V₀ hV₀ Ωb rb φb hs hc ε
    (cut (min_le_left _ _)) De Ωe re φe hSD hID hse hCenterI htr hlogs z hz
  exact ⟨h₁,h₂,h₃,h₄⟩

end CriticalCollapse.Cond

module

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.ClosedBootstrap
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.PrescribedBootstrap
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.PrescribedC1
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.SharpRadius

@[expose] public section
namespace CriticalCollapse.Cond

open Set B0 B0x287 Elem NCData O2Chain

/-- The four printed bootstrap estimates, six double-null comparisons, and three
sharp radius estimates hold on one prescribed development, with uniform constants. -/
theorem firstStrip_prescribedDifferenceEstimates
    (hClosure : Skel.P_region_ii_epsilon_part_1_proposition_difference_bootstrap_closure)
    (hC1 : Skel.P_region_ii_epsilon_part_1_proposition_c1_difference_double_null) :
  ∀ (n : ℕ), 4 ≤ n → ∀ (Λ : ℝ), Λ < 0 →
    let c := b0c n
    let α := alphaC c
    ∃ η₀ > 0, η₀ ≤ (2 - α) / 40 ∧
    ∀ η ∈ Ioc (0 : ℝ) η₀,
    let θ := η / (40*(n:ℝ))
    ∀ B > 0, ∃ C > 0, ∃ C₁ > 0, ∃ Cᵣ > 0,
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
      let T := EpsChainB.firstStripV n c Λ uIn ε
      let inv := fun q : ℝ × ℝ => (q.1,b0vOfV n q.2)
      let R := re ∘ inv
      let Φ := φe ∘ inv
      let scaled := fun q => (1-ε)*φb q
      let P := differenceV T n ε Φ scaled
      let Q := differenceU T Φ scaled
      let ΔuR := differenceU T R rb
      let ΔVuR := differenceV T n ε (partialU T R) (partialU T rb)
      let d₁ := 2 - (8 * (n : ℝ) - 1) / (2 * (n : ℝ)^2) - 2 * η
      let d₂ := (5 * (n : ℝ) - 1) / (4 * (n : ℝ)^2) - 2 * η
      (∀ p ∈ S, 0 < partialV De re p) →
      (∀ p ∈ S, B⁻¹ * (|p.2|^(d^2) * |p.1|^(-d^2) + |p.1|^2)⁻¹ ≤ γe p) →
      (∀ p ∈ S,
        EpsChainB.differenceEnergyV n c Λ uIn ε Φ φb (toUV n p) ≤ C * ε^2 * |p.1|^d₁ ∧
        EpsChainB.differenceEnergyU n c Λ uIn ε Φ φb (toUV n p) ≤ C * ε^2 * |p.1|^d₂ ∧
        |(γe p)⁻¹ - (γ p)⁻¹| ≤ C * ε * (|p.2 / p.1|^(c^2 - η) + |p.1|^(2 - η)) ∧
        |differenceV T n ε R rb (toUV n p)| ≤ C * ε *
          (|b0Vchart n p.2|^(2 * (n : ℝ) - 1 - η) + |p.1|^(c^2 + 2 - η))) ∧
      (∀ z ∈ T,
        let x := |z.1|
        let y := |z.2|
        |R z - rb z| ≤ C₁ * ε * x^(c^2 + 2 - η) ∧
        |ΔuR z| ≤ C₁ * ε * x^(2 - η) ∧
        |ΔVuR z| ≤ C₁ * ε * (x^(c^2 + 1 - η) + y^(2 * (n : ℝ) - 1 - η) * x^(-1 : ℝ)) ∧
        |Q z| ≤ C₁ * ε * x^(1 - α - η) ∧
        |P z| ≤ C₁ * ε * (x^(c^2 + 1 - η) + y^((n : ℝ) - 1 - η) * x^(-(1 / 2 : ℝ))) ∧
        |differenceV T n ε (γe ∘ inv) (γ ∘ inv) z| ≤
          C₁ * ε * (x^(c^2 - 1 - η) + y^(2 * (n : ℝ) - 2 - η) * x^(-c^2 - 4))) ∧
      ∀ z ∈ T,
        |R z - rb z| ≤ Cᵣ * θ⁻¹ * ε * |z.1|^(c^2 + 2 - θ) ∧
        |ΔuR z| ≤ Cᵣ * θ⁻¹ * ε * |z.1|^(2 - θ) ∧
        |ΔVuR z| ≤ Cᵣ * θ⁻¹ * ε * |z.1|^(c^2 + 1 - θ) := by
  intro n hn Λ hΛ c α
  obtain ⟨ηw,hw,hcap,W⟩ := firstStrip_prescribedClosedBootstrap n hn Λ hΛ
  obtain ⟨ηd,hd,_,H⟩ := firstStrip_prescribedDifferenceRows_of_weakBootstrap hClosure n hn Λ hΛ
  obtain ⟨ηc,hc,_,K⟩ := firstStrip_prescribedC1_of_logEnergy hC1 n hn Λ hΛ
  obtain ⟨ηr,hr,_,J⟩ := firstStrip_prescribedSharpRadius n hn Λ hΛ
  let η₀ := min ηw (min ηd (min ηc ηr))
  refine ⟨η₀,lt_min hw (lt_min hd (lt_min hc hr)),(min_le_left _ _).trans hcap,?_⟩
  intro η hη θ B hB
  have par {z : ℝ} (hz : η₀ ≤ z) : η ∈ Ioc 0 z := ⟨hη.1,hη.2.trans hz⟩
  obtain ⟨C₀,h₀,B₁,h₁,B₂,h₂,Uw,hw,Ew,hew,hcap,W⟩ := W η (par (min_le_left _ _))
  obtain ⟨C,hC,Ud,hd,Ed,hed,_,H⟩ := H η (par (by simp [η₀,min_le_iff])) C₀ h₀ B₁ h₁ B₂ h₂ B hB
  obtain ⟨C₁,hC₁,Uc,hc,Ec,hec,_,K⟩ := K η (par (by simp [η₀,min_le_iff])) C₀ h₀ B₁ h₁
  obtain ⟨Cᵣ,hCᵣ,Ur,hr,Er,her,_,J⟩ := J η (par (by simp [η₀,min_le_iff])) C₀ h₀
  let U := min Uw (min Ud (min Uc Ur))
  let E := min Ew (min Ed (min Ec Er))
  refine ⟨C,hC,C₁,hC₁,Cᵣ,hCᵣ,U,lt_min hw (lt_min hd (lt_min hc hr)),E,
    lt_min hew (lt_min hed (lt_min hec her)),(min_le_left _ _).trans hcap,?_⟩
  intro a ha V₀ hV Ωb rb φb hs hc ε he d S D Ω r I De Ωe re φe ht hDB hse hce hci htr
    γ γe T inv R Φ scaled P Q ΔuR ΔVuR d₁ d₂ hpos hlower
  have cone {Z : ℝ} (h : U ≤ Z) : a ∈ Ico (-Z) 0 := ⟨(neg_le_neg h).trans ha.1,ha.2⟩
  have cut {Z : ℝ} (h : E ≤ Z) : ε ∈ Ioo 0 (min Z (eps1 a)) :=
    ⟨he.1,he.2.trans_le (min_le_min_right _ h)⟩
  have weak := W a (cone (min_le_left _ _)) V₀ hV Ωb rb φb hs hc ε (cut (min_le_left _ _))
    Ωe re φe ht hDB hse hce hci htr hpos
  have logs := fun p (hp : p ∈ S) => (weak p hp).2.2
  refine ⟨H a (cone (by simp [U,min_le_iff])) V₀ hV Ωb rb φb hs hc ε (cut (by simp [E,min_le_iff]))
    De Ωe re φe ht subset_union_right (LocRi191.gtContU_solution_two hse) hpos hlower weak,?_,?_⟩
  · apply K a (cone (by simp [U,min_le_iff])) V₀ hV Ωb rb φb hs hc ε (cut (by simp [E,min_le_iff]))
      De Ωe re φe subset_union_right subset_union_left hse hce htr hpos logs
    rintro _ ⟨p,hp,rfl⟩
    exact (weak p hp).1
  · have sharp := J a (cone (by simp [U,min_le_iff])) V₀ hV Ωb rb φb hs hc ε
      (cut (by simp [E,min_le_iff])) De Ωe re φe subset_union_right subset_union_left hse hce htr hpos logs
    exact fun z hz => ⟨(sharp z hz).1,(sharp z hz).2.1,(sharp z hz).2.2.1⟩

end CriticalCollapse.Cond

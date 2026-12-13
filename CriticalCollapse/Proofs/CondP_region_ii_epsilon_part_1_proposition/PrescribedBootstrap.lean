module

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.BackgroundCoefficients
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.EnergyImprovement
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.LogarithmicRows

@[expose] public section
namespace CriticalCollapse.Cond

open Set B0 B0x287 Elem NCData O2Chain

/-- Proposition 6.4 (L.2576–2579). On the prescribed development with the
attained lower lapse and positive radius slope, all four printed estimates
follow from the full-strip weak bootstrap. -/
theorem firstStrip_prescribedDifferenceRows_of_weakBootstrap
    (hClosure : Skel.P_region_ii_epsilon_part_1_proposition_difference_bootstrap_closure) :
  ∀ (n : ℕ), 4 ≤ n → ∀ (Λ : ℝ), Λ < 0 →
    let c := b0c n
    let α := alphaC c
    ∃ η₀ > 0, η₀ ≤ (2 - α) / 40 ∧
    ∀ η ∈ Ioc 0 η₀,
    let θ := η / (40 * (n : ℝ))
    ∀ C₀ > 0, ∀ Cb₁ > 0, ∀ Cb₂ > 0, ∀ B > 0,
    let M₁ := 8 * Cb₁
    let M₂ := 4 * Cb₂
    let M₃ := 2 * C₀
    let M₄ := 2 * C₀
    ∃ C > 0, ∃ U > 0, ∃ E > 0, E ≤ 1 / (200 * (n : ℝ)^2) ∧
    ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog c)
        (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) →
    ∀ ε ∈ Ioo 0 (min E (eps1 uIn)),
      let cε := cEps c ε
      let S := RrChainC.firstStrip c Λ uIn ε
      let T := EpsChainB.firstStripV n c Λ uIn ε
      let DB := b0D uIn
      let r := rb ∘ toUV n
      ∀ (D : Set (ℝ × ℝ)) (Ωε rε φε : ℝ × ℝ → ℝ),
        uIn < uEps ε → S ⊆ D → IsDoubleNullSolution 2 Λ D Ωε rε φε →
        (∀ p ∈ S, 0 < partialV D rε p) →
      let γε := Model2.renormLapse D Ωε rε
      let γ := Model2.renormLapse DB (paperLapse n Ωb) r
      let dvε := chartVPartial (RrChainC.firstStripIndex c ε) (cε^2) D rε
      let dv := chartVPartial n (c^2) DB r
      let inv := fun p : ℝ × ℝ => (p.1, b0vOfV n p.2)
      let R := rε ∘ inv
      let Φ := φε ∘ inv
      let E₁ := EpsChainB.differenceEnergyV n c Λ uIn ε Φ φb ∘ toUV n
      let E₂ := EpsChainB.differenceEnergyU n c Λ uIn ε Φ φb ∘ toUV n
      let β₁ := α + c^2 - 1 - 4 * θ
      let β₂ := (5 * (n : ℝ) - 1) / (4 * (n : ℝ)^2) - 4 * θ
      let d₁ := 2 - (8 * (n : ℝ) - 1) / (2 * (n : ℝ)^2) - 2 * η
      let d₂ := (5 * (n : ℝ) - 1) / (4 * (n : ℝ)^2) - 2 * η
      let ℓ := fun u : ℝ => 1 + Real.log (1 / |u|)
      let bootstrap := fun p : ℝ × ℝ =>
        E₁ p ≤ M₁ * ε^2 * |p.1|^β₁ ∧ E₂ p ≤ M₂ * ε^2 * |p.1|^β₂ ∧
        |Real.log (γε p / γ p)| ≤ M₃ * ε * ℓ p.1 ∧
        |Real.log (dvε p) - Real.log (dv p)| ≤ M₄ * ε * ℓ p.1
      (∀ p ∈ S, B⁻¹ * (|p.2|^(cε^2) * |p.1|^(-cε^2) + |p.1|^2)⁻¹ ≤ γε p) →
      (∀ p ∈ S, bootstrap p) →
      ∀ p ∈ S,
        E₁ p ≤ C * ε^2 * |p.1|^d₁ ∧
        E₂ p ≤ C * ε^2 * |p.1|^d₂ ∧
        |(γε p)⁻¹ - (γ p)⁻¹| ≤ C * ε * (|p.2 / p.1|^(c^2 - η) + |p.1|^(2 - η)) ∧
        |differenceV T n ε R rb (toUV n p)| ≤ C * ε *
          (|b0Vchart n p.2|^(2 * (n : ℝ) - 1 - η) + |p.1|^(c^2 + 2 - η)) := by
  intro n hn Λ hΛ c α
  obtain ⟨η₀,hη₀,hlim,H⟩ := firstStrip_closure_of_bootstrap hClosure n hn Λ hΛ
  refine ⟨min η₀ 1,lt_min hη₀ one_pos,(min_le_left _ _).trans hlim,?_⟩
  intro η hη θ C₀ hC₀ Cb₁ hb₁ Cb₂ hb₂ B hB M₁ M₂ M₃ M₄
  have hη1 := hη.2.trans (min_le_right _ _)
  have hm : 0 < M₃ := mul_pos two_pos hC₀
  obtain ⟨A,hA,UA,hUA,EA,hEA,HA⟩ := firstStrip_c1BackgroundCoefficients hn hΛ
  obtain ⟨C₃,h₃,U₃,hU₃,E₃,hE₃,H₃⟩ := firstStrip_a3FromLog hn hΛ hη.1 hη1 hm hB
  obtain ⟨C₄,h₄,H₄⟩ := firstStrip_a4FromLog hn hΛ hη.1 hη1 hm hA
  obtain ⟨C,hC,UC,hUC,EC,hEC,hecap,HC⟩ := H η ⟨hη.1,hη.2.trans (min_le_left _ _)⟩
    C₀ hC₀ Cb₁ hb₁ Cb₂ hb₂ C₃ h₃ C₄ h₄
  let U := min UC (min UA U₃)
  let E := min EC (min EA (min E₃ (1/16)))
  refine ⟨C,hC,U,lt_min hUC (lt_min hUA hU₃),E,lt_min hEC (lt_min hEA (lt_min hE₃ (by norm_num))),
    (min_le_left _ _).trans hecap,?_⟩
  intro uIn hu V₀ hV₀ Ωb rb φb hS hcenter ε he d S T DB r D Ωe re φe htime hsub hsol
    hslope γe γ dve dv inv R Φ E₁ E₂ β₁ β₂ d₁ d₂ ell boot hlower hboot
  have cone {A : ℝ} (h : U ≤ A) : uIn ∈ Ico (-A) 0 := ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have cut {A : ℝ} (h : E ≤ A) : ε < A := he.2.trans_le ((min_le_left _ _).trans h)
  have bg := HA uIn (cone (by simp [U,min_le_iff])) V₀ hV₀ Ωb rb φb hS hcenter ε
    ⟨he.1,cut (by simp [E,min_le_iff])⟩
  have hphys := LocRi191.gtContU_solution_two (B0ChainB.paperChart_solutionAndPartialV hn hu.2 hV₀ hS).1
  apply HC uIn (cone (min_le_left _ _)) V₀ hV₀ Ωb rb φb hS hcenter ε
    ⟨he.1,he.2.trans_le (min_le_min_right _ (min_le_left _ _))⟩ D Ωe re φe hsub hsol hboot
  · intro p hp
    have hbg := bg p hp
    exact H₃ uIn (cone (by simp [U,min_le_iff])) ε ⟨he.1,(cut (by simp [E,min_le_iff])).le⟩
      p hp (γ p) (γe p) (div_pos (hphys.2.2.2.2.2.1 p hbg.1) hbg.2.1)
      (div_pos (hsol.2.2.2.2.2.1 p (hsub hp)) (hslope p hp)) (hlower p hp) (hboot p hp).2.2.1
  · intro p hp
    obtain ⟨_,hv,_,_,_,_,hdv,_⟩ := bg p hp
    exact H₄ htime ⟨he.1,(cut (by simp [E,min_le_iff])).le⟩ hsub (fun z hz => (bg z hz).1)
      hsol hphys p hp hv (hslope p hp) hdv (hboot p hp).2.2.2

end CriticalCollapse.Cond

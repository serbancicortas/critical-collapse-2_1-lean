module

public import CriticalCollapse.Proofs.Skel.O2_BOOT
import CriticalCollapse.Proofs.FrontierSEG3.Main

@[expose] public section
namespace CriticalCollapse.Cond

open Set B0 B0x287 Elem Geom O2Chain NCData

/-- Read the v2 whole-strip bootstrap with the loss `4θ` used by the
difference interfaces. supplies both energies on the prescribed data. -/
theorem firstStrip_prescribedWeakBootstrap :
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
      ∀ (De : Set (ℝ × ℝ)) (Ωe re φe : ℝ × ℝ → ℝ),
        let I := NCData.regionIEps uIn (uEps ε) c Λ ε
        S ⊆ De → I ⊆ De → De ⊆ D → IsDoubleNullSolution 3 Λ De Ωe re φe →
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
  obtain ⟨η₀,hη₀,hcap,H⟩ := FrontierSEG3.o2Boot n hn Λ hΛ
  refine ⟨η₀,hη₀,hcap,?_⟩
  intro η hη θ
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hθ : 0 < θ := div_pos hη.1 (by positivity)
  have hθη : 2*θ ≤ η := by
    dsimp only [θ]
    rw [← mul_div_assoc]
    exact (div_le_iff₀ (by positivity)).mpr
      (by nlinarith only [hnR,hη.1,mul_nonneg hη.1.le (sub_nonneg.mpr hnR)])
  obtain ⟨C₀,hC₀,Cb₁,hCb₁,Cb₂,hCb₂,U,hU,E,hE,hEcap,rows⟩ :=
    H (2*θ) ⟨by positivity,hθη.trans hη.2⟩
  refine ⟨C₀,hC₀,Cb₁,hCb₁,Cb₂,hCb₂,U,hU,E,hE,hEcap,?_⟩
  intro uIn hu V₀ hV₀ Ωb rb φb hs hc ε he d S D Ω r De Ωe re φe I
    hSD hID _ hse _ hci htr γ γe dv dve Φ E₁ E₂ β₁ β₂ ell L₃ L₄ bootstrap _ p hp
  simpa only [show 2*(2*θ) = 4*θ by ring] using
    rows uIn hu V₀ hV₀ Ωb rb φb hs hc ε he De Ωe re φe hSD hID hse hci htr p hp

end CriticalCollapse.Cond

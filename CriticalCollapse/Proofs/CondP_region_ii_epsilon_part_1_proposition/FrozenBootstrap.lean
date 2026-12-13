module

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.FrozenScalarEnergy

@[expose] public section

namespace CriticalCollapse.Cond

open Set MeasureTheory B0 Elem EpsChainB NCData FirstStripCorrected

set_option autoImplicit false

/-- Transfer the four difference-bootstrap rows to the exact derivatives and
integrals in the frozen first-strip proposition. -/
theorem firstStrip_frozenBootstrap {n : ℕ} (hn : 4 ≤ n) {Λ a ε η C : ℝ}
    (hΛ : Λ < 0) (he : 0 < ε) (he₁ : ε < 1)
    {D1 D_bg P_full : Set (ℝ × ℝ)}
    {Ω2ε rε φε Ω2 r φ rBgV φBgV rVeε φVeε : ℝ × ℝ → ℝ}
    (hb : 0 < 1 - ((1-ε)*b0c n)^2) :
    let c := b0c n
    let cε := (1-ε)*c
    let N : ℝ := n
    let S1 := RrChainC.firstStrip c Λ a ε
    let coordVε := coordVEpsMap c ε
    let S1V := (fun p : ℝ × ℝ => (p.1,coordVε p.2)) '' S1
    let T := EpsChainB.firstStripV n c Λ a ε
    let inv := fun q : ℝ × ℝ => (q.1,b0vOfV n q.2)
    let VCε := fun u' => coordV n (vCurve cε Λ u')
    let uCε := fun V' => uCurve cε Λ (-|V'| ^ (2 * N))
    S1 ⊆ D1 → S1 ⊆ D_bg → T ⊆ P_full →
    UniqueDiffOn ℝ S1 → UniqueDiffOn ℝ D1 → UniqueDiffOn ℝ D_bg → UniqueDiffOn ℝ P_full →
    ContDiffOn ℝ 2 rε D1 → ContDiffOn ℝ 2 φε D1 →
    ContDiffOn ℝ 2 r D_bg → ContDiffOn ℝ 2 φ D_bg →
    ContDiffOn ℝ 2 rBgV P_full → ContDiffOn ℝ 2 φBgV P_full →
    EqOn (rBgV ∘ toUV n) r S1 → EqOn (φBgV ∘ toUV n) φ S1 →
    (∀ p ∈ S1, rVeε (p.1, coordVε p.2) = rε p ∧ φVeε (p.1, coordVε p.2) = φε p) →
    (∀ p ∈ S1,
      differenceEnergyV n c Λ a ε (φε ∘ inv) φBgV (toUV n p) ≤
        C * ε^2 * |p.1|^(2 - (8 * N - 1) / (2 * N^2) - 2 * η) ∧
      differenceEnergyU n c Λ a ε (φε ∘ inv) φBgV (toUV n p) ≤
        C * ε^2 * |p.1|^((5 * N - 1) / (4 * N^2) - 2 * η) ∧
      |(lapseGamma D1 Ω2ε rε p)⁻¹ - (lapseGamma D_bg Ω2 r p)⁻¹| ≤
        C * ε * (|p.2 / p.1|^(c^2 - η) + |p.1|^(2 - η)) ∧
      |differenceV T n ε (rε ∘ inv) rBgV (toUV n p)| ≤ C * ε *
        (|b0Vchart n p.2|^(2 * N - 1 - η) + |p.1|^(c^2 + 2 - η))) →
    (∀ p ∈ S1,
      let V := coordV n p.2
      let γε := lapseGamma D1 Ω2ε rε
      let γ_bg := lapseGamma D_bg Ω2 r
      let dVφ : ℝ × ℝ → ℝ := fun q =>
        partialV S1V φVeε (q.1, coordVε (-|q.2| ^ (2 * n))) -
          (1 - ε) * partialV P_full φBgV q
      let dUφ : ℝ × ℝ → ℝ := fun q =>
        partialU S1V φVeε (q.1, coordVε (-|q.2| ^ (2 * n))) -
          (1 - ε) * partialU P_full φBgV q
      (∫ V' in VCε p.1..V, dVφ (p.1, V') ^ 2) +
          (∫ u' in p.1..uCε V, ∫ V' in VCε u'..V, |u'|⁻¹ * dVφ (u', V') ^ 2) ≤
        C * (ε ^ 2 * |p.1| ^ (2 - (8 * N - 1) / (2 * N ^ 2) - 2 * η)) ∧
      (∫ u' in p.1..uCε V, |u'| ^ (c ^ 2) * dUφ (u', V) ^ 2) ≤
        C * (ε ^ 2 * |p.1| ^ ((5 * N - 1) / (4 * N ^ 2) - 2 * η)) ∧
      |(γε p)⁻¹ - (γ_bg p)⁻¹| ≤
        C * (ε * (|p.2 / p.1| ^ (c ^ 2 - η) + |p.1| ^ (2 - η))) ∧
      |partialV S1V rVeε (p.1, coordVε p.2) - partialV P_full rBgV (p.1, V)| ≤
        C * (ε * (|V| ^ (2 * N - 1 - η) + |p.1| ^ (c ^ 2 + 2 - η)))) := by
  intro c cε N S1 coordVε S1V T inv VCε uCε hSD hSB hTP hS hD hDb hP hrε hφε hr hφ hrBg hφBg hR hΦ hFields
    hRows p hp V γε γ_bg dVφ dUφ
  have hEnd : Rrx294.epsilonSeam c Λ ε < 0 := vCurveEps_neg c Λ ε (uEps ε) hΛ
    (mul_pos (sub_pos.mpr he₁) (b0Par_c_pos n hn)).ne' (uEps_neg he)
  have hNeg : ∀ x ∈ S1, x.2 < 0 := fun x hx => hx.2.trans_lt hEnd
  have hE := firstStrip_frozenScalarEnergy hn hΛ he he₁ hb hSD hSB hTP hS hD hDb hP hφε hφ hφBg hΦ
    (fun q hq => (hFields q hq).2) p hp
  have hRad := (firstStrip_frozenFieldReadings hn hb hNeg hSD hSB hS hD hDb hP hrε hrBg hr hR
    hTP (fun q hq => (hFields q hq).1) p hp).2.1
  obtain ⟨hA1,hA2,hA3,hA4⟩ := hRows p hp
  have hPow (v : ℝ) : -|v|^(2*n) = b0vOfV n v := by
    unfold b0vOfV
    rw [← Real.rpow_natCast]
    push_cast
    rfl
  let Fv := fun q : ℝ × ℝ =>
    partialV S1V φVeε (q.1,coordVε (b0vOfV n q.2)) - (1-ε)*partialV P_full φBgV q
  let Fu := fun q : ℝ × ℝ =>
    partialU S1V φVeε (q.1,coordVε (b0vOfV n q.2)) - (1-ε)*partialU P_full φBgV q
  have hv : dVφ = Fv := by funext q; simp only [dVφ,Fv,hPow]
  have hu : dUφ = Fu := by funext q; simp only [dUφ,Fu,hPow]
  change differenceEnergyV n c Λ a ε (φε ∘ inv) φBgV (toUV n p) =
      (∫ y in VCε p.1..V, Fv (p.1,y)^2) +
        (∫ x in p.1..uCε V, ∫ y in VCε x..V, |x|⁻¹*Fv (x,y)^2) ∧
    differenceEnergyU n c Λ a ε (φε ∘ inv) φBgV (toUV n p) =
      ∫ x in p.1..uCε V, |x|^(c^2)*Fu (x,V)^2 at hE
  rw [← hv,← hu] at hE
  change differenceV T n ε (rε ∘ inv) rBgV (toUV n p) =
    partialV S1V rVeε (p.1,coordVε p.2) - partialV P_full rBgV (p.1,V) at hRad
  rw [hE.1] at hA1
  rw [hE.2] at hA2
  rw [hRad] at hA4
  have hV : b0Vchart n p.2 = V := rfl
  rw [hV] at hA4
  exact ⟨by simpa only [mul_assoc] using hA1, by simpa only [mul_assoc] using hA2,
    by simpa only [mul_assoc] using hA3, by simpa only [mul_assoc] using hA4⟩

end CriticalCollapse.Cond

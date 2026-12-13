module

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.CorrectedStatement
public import CriticalCollapse.Proofs.BdBondi.Identities
public import CriticalCollapse.Proofs.B0.Regions

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 BdBondi

set_option autoImplicit false

/-- The six families returned by the Bondi C² predecessor give the ten
explicit bounds in the frozen statement, with the same constant and pairing. -/
theorem firstStrip_frozenBondiC2 {n : ℕ} {α η ε C : ℝ} {D1 D_bg S1 : Set (ℝ × ℝ)}
    {Ω2ε rε φε Ω2 r φ : ℝ × ℝ → ℝ} :
    let γ := Gt36.bondiGamma D_bg Ω2 r
    let γε := Gt36.bondiGamma D1 Ω2ε rε
    let γbar := Gt36.bondiGammabar D_bg r
    let γbarε := Gt36.bondiGammabar D1 rε
    let Dr := BdBondi.radial D_bg r
    let Drε := BdBondi.radial D1 rε
    let N := partialU D_bg φ
    let Nε := partialU D1 φε
    (∀ p ∈ S1,
      let x := |p.1|
      let error := ε * |b0Vchart n p.2| * x^(-10 : ℝ)
      (∀ i : ℕ, i ≤ 2 →
        |(Drε^[i]) γε p - (Dr^[i]) γ p| ≤ C * (ε * x^(-2 - (i : ℝ) - η) + error)) ∧
      |γbarε p - γbar p| ≤ C * ε * x^(2 - η) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 2 →
        |(Drε^[j]) γbarε p - (Dr^[j]) γbar p| ≤ C * (ε * x^(-(j : ℝ) - η) + error)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 2 →
        |(Drε^[j]) φε p - (1 - ε) * (Dr^[j]) φ p| ≤ C * (ε * x^(-(j : ℝ) - η) + error)) ∧
      |Nε p - (1 - ε) * N p| ≤ C * ε * x^(1 - α - η) ∧
      |Drε Nε p - (1 - ε) * Dr N p| ≤ C * (ε * x^(-2 - η) + error)) →
    ∀ p ∈ S1,
      let V := coordV n p.2
      let γε := lapseGamma D1 Ω2ε rε
      let γ_bg := lapseGamma D_bg Ω2 r
      let γBarε := lapseGammaBar D1 rε
      let γBar_bg := lapseGammaBar D_bg r
      |γε p - γ_bg p| ≤ C * (ε * |p.1| ^ (-2 - η) + ε * |V| * |p.1| ^ (-10 : ℝ)) ∧
      |bondiDr1 D1 rε γε p - bondiDr1 D_bg r γ_bg p| ≤
        C * (ε * |p.1| ^ (-3 - η) + ε * |V| * |p.1| ^ (-10 : ℝ)) ∧
      |bondiDr2 D1 rε γε p - bondiDr2 D_bg r γ_bg p| ≤
        C * (ε * |p.1| ^ (-4 - η) + ε * |V| * |p.1| ^ (-10 : ℝ)) ∧
      |γBarε p - γBar_bg p| ≤ C * (ε * |p.1| ^ (2 - η)) ∧
      |bondiDr1 D1 rε γBarε p - bondiDr1 D_bg r γBar_bg p| ≤
        C * (ε * |p.1| ^ (-1 - η) + ε * |V| * |p.1| ^ (-10 : ℝ)) ∧
      |bondiDr2 D1 rε γBarε p - bondiDr2 D_bg r γBar_bg p| ≤
        C * (ε * |p.1| ^ (-2 - η) + ε * |V| * |p.1| ^ (-10 : ℝ)) ∧
      |bondiDr1 D1 rε φε p - (1 - ε) * bondiDr1 D_bg r φ p| ≤
        C * (ε * |p.1| ^ (-1 - η) + ε * |V| * |p.1| ^ (-10 : ℝ)) ∧
      |bondiDr2 D1 rε φε p - (1 - ε) * bondiDr2 D_bg r φ p| ≤
        C * (ε * |p.1| ^ (-2 - η) + ε * |V| * |p.1| ^ (-10 : ℝ)) ∧
      |partialU D1 φε p - (1 - ε) * partialU D_bg φ p| ≤
        C * (ε * |p.1| ^ (1 - α - η)) ∧
      |bondiDr1 D1 rε (partialU D1 φε) p -
          (1 - ε) * bondiDr1 D_bg r (partialU D_bg φ) p| ≤
        C * (ε * |p.1| ^ (-2 - η) + ε * |V| * |p.1| ^ (-10 : ℝ)) := by
  intro γ γε γbar γbarε Dr Drε N Nε h p hp V γe γb γbare γbarb
  obtain ⟨hγ,hbar,hDbar,hφ,hN,hDN⟩ := h p hp
  have i0 := hγ 0 (by decide)
  have i1 := hγ 1 (by decide)
  have i2 := hγ 2 (by decide)
  have j1 := hDbar 1 (by decide) (by decide)
  have j2 := hDbar 2 (by decide) (by decide)
  have k1 := hφ 1 (by decide) (by decide)
  have k2 := hφ 2 (by decide) (by decide)
  simp only [γ,γε,γbar,γbarε,Dr,Drε,N,Nε,γe,γb,γbare,γbarb,V,
    Gt36.bondiGammabar,BdBondi.radial,lapseGamma,lapseGammaBar,
    bondiDr1,bondiDr2,coordV,b0Vchart] at i0 i1 i2 hbar j1 j2 k1 k2 hN hDN ⊢
  norm_num at i0 i1 i2 hbar j1 j2 k1 k2 hDN ⊢
  exact ⟨i0,i1,i2,by simpa only [mul_assoc] using hbar,j1,j2,k1,k2,
    by simpa only [mul_assoc] using hN,hDN⟩

end CriticalCollapse.Cond

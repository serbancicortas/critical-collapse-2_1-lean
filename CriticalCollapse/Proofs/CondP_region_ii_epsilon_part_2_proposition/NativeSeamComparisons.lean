module

public import CriticalCollapse.Proofs.BdFam.Families
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.LowerSeamEstimates

@[expose] public section

namespace CriticalCollapse.Cond

open Set BdFam BdBondi Gt36 B0 B0x287 NCData Rrx294 Elem

/-- Restrict the six native first-strip Bondi comparison rows (paper
L.2616–2621) to the physical seam used by both audited interfaces (L.2732).
The first-strip coefficient and remainder are preserved for every family. -/
theorem regionIIEpsilonPart2_nativeSeamComparisons
    {n : ℕ} {c Λ ε uIn C η α : ℝ} (hΛ : Λ < 0) (hc : cEps c ε ≠ 0) (he : 0 < ε)
    {D₁ Dv : Set (ℝ × ℝ)} {Ω₁ r₁ φ₁ Ω r φ : ℝ × ℝ → ℝ} :
    let Dr := radial Dv r
    let Drε := radial D₁ r₁
    let γ := bondiGamma Dv Ω r
    let γε := bondiGamma D₁ Ω₁ r₁
    let γbar := bondiGammabar Dv r
    let γbarε := bondiGammabar D₁ r₁
    let N := partialU Dv φ
    let Nε := partialU D₁ φ₁
    (∀ p ∈ RrChainC.firstStrip c Λ uIn ε,
        let x := |p.1|
        let error := ε * |b0Vchart n p.2| * x^(-10 : ℝ)
        (∀ i : ℕ, i ≤ 2 →
          |(Drε^[i]) γε p - (Dr^[i]) γ p| ≤ C * (ε * x^(-2 - (i : ℝ) - η) + error)) ∧
        |γbarε p - γbar p| ≤ C * ε * x^(2 - η) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 2 →
          |(Drε^[j]) γbarε p - (Dr^[j]) γbar p| ≤ C * (ε * x^(-(j : ℝ) - η) + error)) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 2 →
          |(Drε^[j]) φ₁ p - (1 - ε) * (Dr^[j]) φ p| ≤ C * (ε * x^(-(j : ℝ) - η) + error)) ∧
        |Nε p - (1 - ε) * N p| ≤ C * ε * x^(1 - α - η) ∧
        |Drε Nε p - (1 - ε) * Dr N p| ≤ C * (ε * x^(-2 - η) + error)) →
    let vε := epsilonSeam c Λ ε
    let Vε := b0Vchart n vε
    ∀ u ∈ Icc uIn (uEps ε),
      (∀ q : KFamily,
        |q.value D₁ Ω₁ r₁ φ₁ (u, vε) - q.scale ε * q.value Dv Ω r φ (u, vε)| ≤
          C * (ε * |u|^(-q.weight - η) + ε * |Vε| * |u|^(-10 : ℝ))) ∧
      |γbarε (u,vε) - γbar (u,vε)| ≤ C * ε * |u|^(2 - η) ∧
      |Nε (u,vε) - (1 - ε) * N (u,vε)| ≤ C * ε * |u|^(1 - α - η) := by
  intro Dr Drε γ γε γbar γbarε N Nε h vε Vε u hu
  obtain ⟨hg,hb₀,hb,hφ,hN,hn⟩ := h (u,vε)
    (RrChainC.strip2Z0_incomingInFirstStrip hΛ hc he hu)
  refine ⟨?_,hb₀,hN⟩
  intro q
  cases q with
  | gamma i =>
    have H := hg i.val (by omega)
    simpa [KFamily.value,KFamily.weight,KFamily.scale,neg_add,sub_eq_add_neg,add_comm,add_left_comm,add_assoc,Dr,Drε,γ,γε,Vε] using H
  | gammabar j =>
    have H := hb (j.val+1) (by omega) (by omega)
    simpa [KFamily.value,KFamily.weight,KFamily.scale,Dr,Drε,γbar,γbarε,Vε] using H
  | scalar j =>
    have H := hφ (j.val+1) (by omega) (by omega)
    simpa [KFamily.value,KFamily.weight,KFamily.scale,Dr,Drε,Vε] using H
  | radialNull => exact hn

end CriticalCollapse.Cond

#print axioms CriticalCollapse.Cond.regionIIEpsilonPart2_nativeSeamComparisons

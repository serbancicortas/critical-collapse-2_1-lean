module

public import CriticalCollapse.Proofs.P66ExtB.ExteriorPositivity

set_option autoImplicit false

@[expose] public section
namespace CriticalCollapse.P66ExtB
open Set

/-- Graph node B0-EXTPOS (BRANCH-ZERO L.431-435; source threshold
correction in DEPGRAPH): supplies the complete actual-field B0 premise
used by SourceJacobian and SourceTransferJacobian. The complete P51E3
H1-H13 conclusion is retained before projecting H7 inside the proof.
This is conditional on P51E3-lambda0, not a claim that its export landed. -/
theorem exteriorPositivity_from_source_rows {CE κ q α : ℝ}
    (hCE : 0 < CE) (hκ : 0 < κ) (hα : 0 < 2-α)
    (a V₀ : ℝ) (r φ Ω : ℝ × ℝ → ℝ) :
    let I := Ico a (0 : ℝ)
    ∀ (_hP51E3Lambda0 : ∀ a₁ ∈ I,
      let Q := Ico a₁ (0 : ℝ) ×ˢ Icc 0 V₀
      ∀ p ∈ Q,
      CE⁻¹*|Real.log (-p.1)| ≤ |φ p| ∧ |φ p| ≤ CE*|Real.log (-p.1)| ∧
      CE⁻¹*|p.1|^(-1 : ℝ) ≤ |partialU Q φ p| ∧
      |partialU Q φ p| ≤ CE*|p.1|^(-1 : ℝ) ∧
      (∀ j ∈ Icc (1 : ℕ) 3,
        |((partialV Q)^[j] φ) p| ≤ CE*|p.1|^((j : ℝ)*(q+1))) ∧
      (∀ j ∈ Icc (1 : ℕ) 3,
        |partialU Q ((partialV Q)^[j] φ) p| ≤ CE*|p.1|^((j : ℝ)*(q+1)-1)) ∧
      |r p+p.1/2| ≤ CE*|p.1|^(q+2) ∧
      |partialU Q r p+1/2| ≤ CE*|p.1|^(q+1) ∧
      |partialV Q r p-κ/2*|p.1|^(q+2)| ≤ CE*|p.1|^(q+2)*|p.1|^(2-α) ∧
      (∀ i ≤ 4, |((partialV Q)^[i] r) p| ≤ CE*|p.1|^((i : ℝ)*(q+1)+1)) ∧
      (∀ i ≤ 4, |partialU Q ((partialV Q)^[i] r) p| ≤ CE*|p.1|^((i : ℝ)*(q+1))) ∧
      CE⁻¹*|p.1|^q ≤ Ω p ∧ Ω p ≤ CE*|p.1|^q ∧
      |partialU Q Ω p| ≤ CE*|p.1|^(q-1) ∧
      (∀ j ∈ Icc (1 : ℕ) 3,
        |((partialV Q)^[j] (fun p => Real.log (Ω p))) p| ≤ CE*|p.1|^((j : ℝ)*(q+1))) ∧
      (∀ j ∈ Icc (1 : ℕ) 3,
        |partialU Q ((partialV Q)^[j] (fun p => Real.log (Ω p))) p| ≤
          CE*|p.1|^((j : ℝ)*(q+1)-1))),
    ∀ a₁ ∈ I,
      |a₁| ≤ min (1/2 : ℝ) ((κ/(4*CE))^(1/(2-α))) →
      ∀ p ∈ Ico a₁ 0 ×ˢ Icc 0 V₀,
        κ/4*|p.1|^(q+2) ≤ partialV (Ico a₁ 0 ×ˢ Icc 0 V₀) r p ∧
        0 < κ/4*|p.1|^(q+2) := by
  intro I hRows a₁ ha₁ hSmall
  apply b0Extpos_of_h7 hCE hκ hα a₁ V₀ ha₁.2 r hSmall
  intro p hp
  obtain ⟨_,_,_,_,_,_,_,_,hH7,_⟩ := hRows a₁ ha₁ p hp
  exact hH7

end CriticalCollapse.P66ExtB

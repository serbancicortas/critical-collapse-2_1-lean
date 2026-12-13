module

public import CriticalCollapse.Proofs.P66ExtB.FullBackgroundInputs

set_option autoImplicit false

@[expose] public section
namespace CriticalCollapse.P66ExtB
open Set

/-- Graph node P66-JAC (P66-BOOTSTRAP L389-405; P66-CLOSE section 2):
all J0/J2/J3/J4/W clauses from complete H1-H13 and original-domain
matching. Positivity follows internally from H7, as allowed by the graph;
no B0-EXTPOS premise on a restricted derivative domain is assumed. -/
theorem p66Jac_from_background_rows {CE κ q α : ℝ}
    (hCE : 1 ≤ CE) (hκ : 0 < κ) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (_hα : 0 < 2-α) :
    let A := max (max CE (4/κ)) 1
    ∀ (a V₀ ε₀ Λ : ℝ), a < 0 → 0 < V₀ → 0 < ε₀ →
    ∀ (Ω r φ : ℝ × ℝ → ℝ) (vneg : ℝ → ℝ) (Sminus : Set (ℝ × ℝ)),
    let I := Ico a (0 : ℝ)
    let D := I ×ˢ Icc 0 V₀
    let N := fun ε => Icc a (Elem.uEps ε) ×ˢ Icc (vneg ε) 0
    IsDoubleNullSolution 3 Λ D Ω r φ →
    IsDoubleNullSolution 3 Λ Sminus Ω r φ →
    (∀ ε ∈ Ioo 0 ε₀, vneg ε < 0 ∧ N ε ⊆ Sminus) →
    (∀ p ∈ Sminus, 0 < partialV Sminus r p) →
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
    ∀ (_hJetMatching : ∀ u ∈ I,
      Ω (u,0) = Ω (u,0) ∧ r (u,0) = r (u,0) ∧ φ (u,0) = φ (u,0) ∧
      (∀ j ≤ 3, ((partialV D)^[j] φ) (u,0) = ((partialV Sminus)^[j] φ) (u,0)) ∧
      (∀ j ≤ 3, ((partialV D)^[j] (fun p => Real.log (Ω p))) (u,0) =
        ((partialV Sminus)^[j] (fun p => Real.log (Ω p))) (u,0)) ∧
      (∀ j ≤ 4, ((partialV D)^[j] r) (u,0) = ((partialV Sminus)^[j] r) (u,0))),
    ∃ δ > 0, ∀ ε ∈ Ioo 0 δ,
      let u := Elem.uEps ε
      let U := |u|
      let S := Icc (vneg ε) V₀
      let γ := fun v => Ω (u,v) / derivWithin (fun v => r (u,v)) S v
      let F := fun v => ∫ t in (0 : ℝ)..v, (2*U^q/γ t)^(ε*(2-ε))
      let T := Icc (F (vneg ε)) (F V₀)
      let V := Function.invFunOn F S
      let l := fun v => Real.log (γ v)
      let κJ := 128*A^2
      u ∈ I ∧ ε < ε₀ ∧ F 0 = 0 ∧ F (vneg ε) < F V₀ ∧ F '' S = T ∧
      ContDiffOn ℝ 4 F S ∧ ContDiffOn ℝ 4 V T ∧
      LeftInvOn V F S ∧ RightInvOn V F T ∧
      MapsTo V (Icc 0 (F V₀)) (Icc 0 V₀) ∧
      κJ⁻¹*V₀ ≤ F V₀ ∧ F V₀ ≤ κJ*V₀ ∧
      ContDiffOn ℝ 4 (fun v => r (u,v)) S ∧ ContDiffOn ℝ 3 l S ∧
      ∀ w ∈ Icc 0 (F V₀),
        let J := derivWithin V T w
        κJ⁻¹ ≤ 2/A^2 ∧ 2/A^2 ≤ J ∧ J ≤ κJ ∧
        iteratedDerivWithin 2 V T w = ε*(2-ε)*J^2*derivWithin l S (V w) ∧
        |iteratedDerivWithin 2 V T w| ≤ 4*ε*κJ^2*A^2*U^(q+1) ∧
        iteratedDerivWithin 3 V T w = ε*(2-ε)*J^3*
          (2*(ε*(2-ε))*(derivWithin l S (V w))^2+iteratedDerivWithin 2 l S (V w)) ∧
        |iteratedDerivWithin 3 V T w| ≤ 22*ε*κJ^3*A^4*U^(2*(q+1)) := by
  dsimp only
  exact p66Jac_full_of_inputs hCE hκ hq hq1 _hα

end CriticalCollapse.P66ExtB

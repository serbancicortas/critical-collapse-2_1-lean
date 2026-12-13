module

public import CriticalCollapse.Proofs.P66ExtB.JacobianFromRows
public import CriticalCollapse.Proofs.P66ExtB.SourceTransferJacobian
public import CriticalCollapse.Proofs.P66ExtB.SourcePositivity

set_option autoImplicit false

@[expose] public section
namespace CriticalCollapse.P66ExtB
open Set

/-- Graph node P66-TRANS (P66-BOOTSTRAP L406-420; P66-CLOSE section 3):
construct the complete J0/J2/J3/J4/W predecessor internally before proving
all prescribed L rows on the positive strip. Complete H1-H13 and original
background jet matching are the only named unproved predecessor inputs.
The small background threshold precedes all cones and epsilon ranges. -/
theorem p66Trans_prescribed_with_constructed_jacobian {CE κ q α : ℝ}
    (hCE : 1 ≤ CE) (hκ : 0 < κ) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hα : 0 < 2-α) :
    let A := max (max CE (4/κ)) 1
    let κJ := 128*A^2
    let K := 38*κJ^3*A^4
    ∃ U ∈ Ioc (0 : ℝ) 1,
    ∀ (a V₀ ε₀ Λ : ℝ), a < 0 → |a| ≤ U → 0 < V₀ → 0 < ε₀ →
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
    let oldS := Icc (vneg ε) V₀
    let γ := fun v => Ω (Elem.uEps ε,v)/derivWithin (fun v => r (Elem.uEps ε,v)) oldS v
    let F := fun v => ∫ t in (0 : ℝ)..v, (2*|Elem.uEps ε|^q/γ t)^(ε*(2-ε))
    let W := F V₀
    let V := Function.invFunOn F oldS
    let b := Elem.uEps ε
    let β := q+1
    let shift := -ε*q*(2-ε)*Real.log |b|
    let φL := fun w => (1-ε)*φ (b,V w)
    let ωL := fun w => shift+Real.log (Ω (b,V w))
    let rL := fun w => r (b,V w)
    let CL := 5*K^3*CE
    let ψ := exteriorPsi φL (fun j => iteratedDerivWithin j φL (Icc 0 W) 0)
    ContDiffOn ℝ 3 φL (Icc 0 W) ∧ ContDiffOn ℝ 3 ωL (Icc 0 W) ∧
    ContDiffOn ℝ 4 rL (Icc 0 W) ∧
    ∀ w ∈ Icc 0 W,
      (∀ j ∈ Icc (1 : ℕ) 3, |iteratedDerivWithin j φL (Icc 0 W) w| ≤ CL*|b|^((j : ℝ)*β)) ∧
      (∀ j ∈ Icc (1 : ℕ) 3, |iteratedDerivWithin j ωL (Icc 0 W) w| ≤ CL*|b|^((j : ℝ)*β)) ∧
      (∀ j ∈ Icc (1 : ℕ) 3, |iteratedDerivWithin j rL (Icc 0 W) w| ≤ CL*|b|^((j : ℝ)*β+1)) ∧
      (κ/4)/κJ*|b|^(β+1) ≤ derivWithin rL (Icc 0 W) w ∧
      derivWithin rL (Icc 0 W) w ≤ κJ*CE*|b|^(β+1) ∧
      iteratedDerivWithin 2 rL (Icc 0 W) w =
        derivWithin ωL (Icc 0 W) w*derivWithin rL (Icc 0 W) w-
          rL w*(derivWithin φL (Icc 0 W) w)^2 ∧
      (|ψ w| ≤ CL*w^3*|b|^(3*β) ∧
        |derivWithin ψ (Icc 0 W) w| ≤ CL*w^2*|b|^(3*β) ∧
        |iteratedDerivWithin 2 ψ (Icc 0 W) w| ≤ CL*w*|b|^(3*β)) ∧
      (∀ j ≤ 1,
        |iteratedDerivWithin j ωL (Icc 0 W) w-iteratedDerivWithin j ωL (Icc 0 W) 0| ≤
          CL*w*|b|^(((j : ℝ)+1)*β)) ∧
      (∀ i ≤ 1,
        |iteratedDerivWithin (i+1) rL (Icc 0 W) w-iteratedDerivWithin (i+1) rL (Icc 0 W) 0| ≤
          CL*w*|b|^(((i : ℝ)+2)*β+1)) := by
  dsimp only
  obtain ⟨U,hU,hTransfer⟩ := prescribedTransfer_of_source_jacobian hCE hκ hq hq1 hα
  refine ⟨U,hU,?_⟩
  intro a V₀ ε₀ Λ ha haU hV₀ hε₀ Ω r φ vneg Sminus
    hPos hBg hDomain hSlope hRows hMatch
  obtain ⟨δJ,hδJ,hJac⟩ := p66Jac_from_background_rows hCE hκ hq hq1 hα
    a V₀ ε₀ Λ ha hV₀ hε₀ Ω r φ vneg Sminus
    hPos hBg hDomain hSlope hRows hMatch
  let ε₁ := min ε₀ δJ
  have hε₁ : 0 < ε₁ := lt_min hε₀ hδJ
  have he0 {ε : ℝ} (he : ε ∈ Ioo 0 ε₁) : ε ∈ Ioo 0 ε₀ :=
    ⟨he.1,he.2.trans_le (min_le_left _ _)⟩
  have heJ {ε : ℝ} (he : ε ∈ Ioo 0 ε₁) : ε ∈ Ioo 0 δJ :=
    ⟨he.1,he.2.trans_le (min_le_right _ _)⟩
  have hB0 := exteriorPositivity_from_source_rows (by linarith : 0 < CE)
    hκ hα a V₀ r φ Ω hRows
  exact hTransfer a V₀ ε₁ Λ ha haU hV₀ hε₁ Ω r φ vneg hPos
    (fun ε he => (hDomain ε (he0 he)).1) hRows hB0
    (fun ε he => ⟨(hJac ε (heJ he)).1,he.2,(hJac ε (heJ he)).2.2⟩)

end CriticalCollapse.P66ExtB

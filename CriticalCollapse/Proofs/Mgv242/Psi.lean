module

public import CriticalCollapse.Proofs.Mgv242.Main

@[expose] public section
namespace CriticalCollapse.Mgv242
open Set Filter Topology Mgd230 MeasureTheory Mg155 Cont180

/-- (§7 setting): `ψ := r^{3/2} X` as a Bondi field, `X = ∂_rφ`. -/
noncomputable def bondiPsi (D : Set (ℝ × ℝ)) (r φ : ℝ × ℝ → ℝ) (a : ℝ) : ℝ × ℝ → ℝ :=
  fun q => q.2 ^ (3 / 2 : ℝ) * bondiX D r φ a q

section
variable {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
  {Ω r φ : ℝ × ℝ → ℝ} {a : ℝ}
variable (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ) (ha : 0 < a)
  (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q)
include hΛ hd ha hDp hv

/-- The Bondi image has unique derivatives (the chart has invertible derivative). -/
lemma bondiImage_uniqueDiffWithinAt {p : ℝ × ℝ} (hp : p ∈ deltaP a) :
    UniqueDiffWithinAt ℝ (bondiImage D r a) (chartMap (uB D r) r p) := by
  obtain ⟨hSU, hs, hinj, hΨ, hcd, hcv, hAS⟩ := bondi_ctx hΛ hd ha hDp hv
  have hmaps : MapsTo Prod.fst (deltaP a) (Ico 0 a) := fun q hq => fst_mem_Ico hq
  have hB : HasFDerivWithinAt (chartMap (uB D r) r)
      ((bondiC D r p • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderivWithin ℝ r (deltaP a) p))
      (deltaP a) p :=
    ((hcd p hp).1.comp_hasFDerivWithinAt p
      (hasFDerivWithinAt_fst (𝕜 := ℝ) (p := p) (s := deltaP a)) hmaps).prodMk
      (dn_dr hs hp).hasFDerivWithinAt
  have hc : bondiC D r p ≠ 0 := (hcd p hp).2.ne'
  have hA : partialV (deltaP a) r p ≠ 0 := (hAS p hp).2.2.ne'
  refine hB.uniqueDiffWithinAt (hSU p hp) ?_
  refine Function.Surjective.denseRange ?_
  intro z
  refine ⟨(z.1 / bondiC D r p,
    (z.2 - fderivWithin ℝ r (deltaP a) p (z.1 / bondiC D r p, 0)) / partialV (deltaP a) r p), ?_⟩
  have e : ∀ w : ℝ × ℝ, fderivWithin ℝ r (deltaP a) p w =
      w.1 * partialU (deltaP a) r p + w.2 * partialV (deltaP a) r p := by
    intro w
    rw [Calc.fderivWithin_eq_partials]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
    ring
  have e0 : fderivWithin ℝ r (deltaP a) p (z.1 / bondiC D r p, 0) =
      z.1 / bondiC D r p * partialU (deltaP a) r p := by
    rw [e]; simp
  ext
  · simp only [ContinuousLinearMap.prod_apply, smul_apply,
      ContinuousLinearMap.coe_fst', smul_eq_mul]
    field_simp
  · simp only [ContinuousLinearMap.prod_apply]
    rw [e]
    simp only
    rw [e0] at *
    field_simp
    ring

/-- `X = ∂_rφ` is differentiable within the Bondi image. -/
lemma bondiX_differentiableWithinAt {q : ℝ × ℝ} (hq : q ∈ bondiImage D r a) :
    DifferentiableWithinAt ℝ (bondiX D r φ a) (bondiImage D r a) q := by
  obtain ⟨hSU, hs, hinj, hΨ, hcd, hcv, hAS⟩ := bondi_ctx hΛ hd ha hDp hv
  set Ψ := Function.invFunOn (chartMap (uB D r) r) (deltaP a) with hΨdef
  have hmapsΨ : MapsTo Ψ (bondiImage D r a) (deltaP a) :=
    (surjOn_image (chartMap (uB D r) r) (deltaP a)).mapsTo_invFunOn
  have hXeq : EqOn (bondiX D r φ a)
      (fun q' => partialV (deltaP a) φ (Ψ q') / partialV (deltaP a) r (Ψ q'))
      (bondiImage D r a) := by
    rintro _ ⟨p', hp', rfl⟩
    simp only [hΨdef, left_inv hΛ hd ha hDp hv hp']
    exact val_X hΛ hd ha hDp hv hp'
  have hp' := hmapsΨ hq
  have hG : DifferentiableWithinAt ℝ
      (fun p' => partialV (deltaP a) φ p' / partialV (deltaP a) r p') (deltaP a) (Ψ q) :=
    dwa_div (dn_dφv hs hp') (dn_dA hs hp') (hAS _ hp').2.2.ne'
  exact ((hG.comp q (hΨ q hq) hmapsΨ).congr hXeq (hXeq hq))

/-- `ψ = r^{3/2} X` is differentiable within the Bondi image. -/
lemma bondiPsi_differentiableWithinAt {q : ℝ × ℝ} (hq : q ∈ bondiImage D r a) :
    DifferentiableWithinAt ℝ (bondiPsi D r φ a) (bondiImage D r a) q := by
  have h2 : DifferentiableWithinAt ℝ (fun q' : ℝ × ℝ => q'.2) (bondiImage D r a) q :=
    differentiableWithinAt_snd
  have h1 : DifferentiableWithinAt ℝ (fun q' : ℝ × ℝ => q'.2 ^ (3 / 2 : ℝ))
      (bondiImage D r a) q :=
    h2.rpow_const (Or.inr (by norm_num))
  exact h1.mul (bondiX_differentiableWithinAt hΛ hd ha hDp hv hq)

end
end CriticalCollapse.Mgv242

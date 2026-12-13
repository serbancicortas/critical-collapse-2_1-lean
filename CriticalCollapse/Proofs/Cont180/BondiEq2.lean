module

public import CriticalCollapse.Proofs.Cont180.BondiEq1

@[expose] public section

namespace CriticalCollapse.Cont180

open Set Mg155

section Clauses

variable {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ} {a : ℝ}

lemma dn_mass_diff {S : Set (ℝ × ℝ)} (hs : IsDoubleNullSolution k Λ S Ω2 r φ) {p : ℝ × ℝ}
    (hp : p ∈ S) : DifferentiableWithinAt ℝ (hawkingMass Λ S Ω2 r) S p := by
  have hΩ := hs.2.2.2.2.2.1 p hp
  have dI : DifferentiableWithinAt ℝ (fun q => (Ω2 q)⁻¹) S p := dwa_inv (dn_dΩ hs hp) hΩ.ne'
  have d1 : DifferentiableWithinAt ℝ (fun q => 4 * (Ω2 q)⁻¹) S p := dI.const_mul 4
  have d2 : DifferentiableWithinAt ℝ (fun q => 4 * (Ω2 q)⁻¹ * partialU S r q) S p :=
    d1.mul (dn_dB hs hp)
  have d3 : DifferentiableWithinAt ℝ
      (fun q => 4 * (Ω2 q)⁻¹ * partialU S r q * partialV S r q) S p := d2.mul (dn_dA hs hp)
  have d4 : DifferentiableWithinAt ℝ (fun q => Λ * r q ^ 2) S p :=
    ((dn_dr hs hp).pow 2).const_mul Λ
  have d5 : DifferentiableWithinAt ℝ
      (fun q => 4 * (Ω2 q)⁻¹ * partialU S r q * partialV S r q - Λ * r q ^ 2) S p := d3.sub d4
  exact d5.add_const 1

variable (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ) (ha : 0 < a)
  (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q)
include hΛ h ha hDp hv

lemma pull_at {G : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : p ∈ deltaP a)
    (hG : DifferentiableWithinAt ℝ G (deltaP a) p) :
    partialV (bondiImage D r a) (bondiPullback D r a G) (chartMap (uB D r) r p) =
      partialV (deltaP a) G p / partialV (deltaP a) r p ∧
    partialU (bondiImage D r a) (bondiPullback D r a G) (chartMap (uB D r) r p) =
      (partialU (deltaP a) G p - partialU (deltaP a) r p / partialV (deltaP a) r p *
        partialV (deltaP a) G p) / bondiC D r p := by
  obtain ⟨hSU, hs, hinj, hΨ, hcd, hcv, hAS⟩ := bondi_ctx hΛ h ha hDp hv
  exact pull_partials hSU hinj hΨ hp (fun q hq => fst_mem_Ico hq) (hcd p hp).1 (dn_dr hs hp) hG
    (hAS p hp).2.2.ne' (hcd p hp).2.ne'

lemma left_inv {p : ℝ × ℝ} (hp : p ∈ deltaP a) :
    Function.invFunOn (chartMap (uB D r) r) (deltaP a) (chartMap (uB D r) r p) = p := by
  obtain ⟨-, -, hinj, -⟩ := bondi_ctx hΛ h ha hDp hv
  exact hinj.leftInvOn_invFunOn hp

lemma val_gam {p : ℝ × ℝ} (hp : p ∈ deltaP a) :
    bondiGam D Ω2 r a (chartMap (uB D r) r p) =
      Ω2 p / (bondiC D r p * partialV (deltaP a) r p) := by
  obtain ⟨-, -, -, -, -, -, hAS⟩ := bondi_ctx hΛ h ha hDp hv
  simp only [bondiGam, bondiPullback, left_inv hΛ h ha hDp hv hp, bondiGammaB, bondiC,
    (hAS p hp).1]

lemma val_gb {p : ℝ × ℝ} (hp : p ∈ deltaP a) :
    bondiGamBar D r a (chartMap (uB D r) r p) =
      -2 * partialU (deltaP a) r p / bondiC D r p := by
  obtain ⟨-, -, -, -, -, -, hAS⟩ := bondi_ctx hΛ h ha hDp hv
  simp only [bondiGamBar, bondiPullback, left_inv hΛ h ha hDp hv hp, bondiGammabarB, bondiC,
    (hAS p hp).2.1]

lemma val_m {p : ℝ × ℝ} (hp : p ∈ deltaP a) :
    bondiMass Λ D Ω2 r a (chartMap (uB D r) r p) = hawkingMass Λ (deltaP a) Ω2 r p := by
  obtain ⟨-, -, -, -, -, -, hAS⟩ := bondi_ctx hΛ h ha hDp hv
  simp only [bondiMass, bondiPullback, left_inv hΛ h ha hDp hv hp, hawkingMass,
    (hAS p hp).1, (hAS p hp).2.1]

lemma gamD {p : ℝ × ℝ} (hp : p ∈ deltaP a) :
    bondiGammaB D Ω2 r p = Ω2 p / (bondiC D r p * partialV (deltaP a) r p) := by
  obtain ⟨-, -, -, -, -, -, hAS⟩ := bondi_ctx hΛ h ha hDp hv
  simp only [bondiGammaB, bondiC, (hAS p hp).1]

lemma gbD {p : ℝ × ℝ} (hp : p ∈ deltaP a) :
    bondiGammabarB D r p = -2 * partialU (deltaP a) r p / bondiC D r p := by
  obtain ⟨-, -, -, -, -, -, hAS⟩ := bondi_ctx hΛ h ha hDp hv
  simp only [bondiGammabarB, bondiC, (hAS p hp).2.1]

lemma mD {p : ℝ × ℝ} (hp : p ∈ deltaP a) :
    hawkingMass Λ D Ω2 r p = hawkingMass Λ (deltaP a) Ω2 r p := by
  obtain ⟨-, -, -, -, -, -, hAS⟩ := bondi_ctx hΛ h ha hDp hv
  simp only [hawkingMass, (hAS p hp).1, (hAS p hp).2.1]

lemma val_X {p : ℝ × ℝ} (hp : p ∈ deltaP a) :
    bondiX D r φ a (chartMap (uB D r) r p) =
      partialV (deltaP a) φ p / partialV (deltaP a) r p := by
  obtain ⟨-, hs, -⟩ := bondi_ctx hΛ h ha hDp hv
  exact (pull_at hΛ h ha hDp hv hp (dn_dφ hs hp)).1

lemma val_W {p : ℝ × ℝ} (hp : p ∈ deltaP a) :
    bondiW D r φ a (chartMap (uB D r) r p) =
      (partialU (deltaP a) φ p - partialU (deltaP a) r p / partialV (deltaP a) r p *
        partialV (deltaP a) φ p) / bondiC D r p := by
  obtain ⟨-, hs, -⟩ := bondi_ctx hΛ h ha hDp hv
  exact (pull_at hΛ h ha hDp hv hp (dn_dφ hs hp)).2

lemma val_Y {p : ℝ × ℝ} (hp : p ∈ deltaP a) :
    bondiY D r φ a (chartMap (uB D r) r p) =
      partialU (deltaP a) φ p / bondiC D r p := by
  obtain ⟨-, hs, hinj, hΨ, hcd, hcv, hAS⟩ := bondi_ctx hΛ h ha hDp hv
  have hA := (hAS p hp).2.2.ne'
  have hc := (hcd p hp).2.ne'
  unfold bondiY
  rw [val_W hΛ h ha hDp hv hp, val_gb hΛ h ha hDp hv hp, val_X hΛ h ha hDp hv hp]
  field_simp
  ring

end Clauses

end CriticalCollapse.Cont180

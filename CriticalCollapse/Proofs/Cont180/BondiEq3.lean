module

public import CriticalCollapse.Proofs.Cont180.BondiEq2

@[expose] public section

namespace CriticalCollapse.Cont180

open Set Mg155

section Clauses3

variable {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ} {a : ℝ}
variable (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ) (ha : 0 < a)
  (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q)
include hΛ h ha hDp hv

/-- (B6) in the Bondi chart. -/
lemma clause_B6 : ∀ q ∈ bondiImage D r a, bondiMass Λ D Ω2 r a q =
    1 - 2 * bondiGamBar D r a q / bondiGam D Ω2 r a q + |Λ| * q.2 ^ 2 := by
  rintro _ ⟨p, hp, rfl⟩
  have := (mgBondiEq_mass_centre hΛ h hDp hv).1 p hp
  simp only [bondiMass, bondiGam, bondiGamBar, bondiPullback, left_inv hΛ h ha hDp hv hp]
  simpa [chartMap] using this

/-- On `Γ` (Bondi radius `0`): `γ̄ = 1`, `γ = 2`. -/
lemma clause_gamma : ∀ q ∈ bondiImage D r a, q.2 = 0 →
    bondiGamBar D r a q = 1 ∧ bondiGam D Ω2 r a q = 2 := by
  rintro _ ⟨p, hp, rfl⟩ h0
  have hr0 : r p = 0 := by simpa [chartMap] using h0
  have hc : p ∈ centerLine := ((h.2.2.2.2.2.2.1 p (hDp hp)).2).mp hr0
  have hpe : p = (p.1, p.1) := Prod.ext rfl hc.symm
  have := (mgBondiEq_mass_centre hΛ h hDp hv).2 p.1 (fst_mem_Ico hp)
  rw [← hpe] at this
  simp only [bondiGam, bondiGamBar, bondiPullback, left_inv hΛ h ha hDp hv hp]
  exact this

/-- (B3) in the Bondi chart. -/
lemma clause_B3 : ∀ q ∈ bondiImage D r a, partialV (bondiImage D r a) (bondiGamBar D r a) q =
    |Λ| * q.2 * bondiGam D Ω2 r a q := by
  obtain ⟨hSU, hs, hinj, hΨ, hcd, hcv, hAS⟩ := bondi_ctx hΛ h ha hDp hv
  rintro _ ⟨p, hp, rfl⟩
  have hpi := deltaP_closure_interior ha hp
  have hc := hcd p hp
  have dgb : DifferentiableWithinAt ℝ
      (fun q => -2 * partialU (deltaP a) r q / bondiC D r q) (deltaP a) p :=
    dwa_div ((dn_dB hs hp).const_mul (-2)) (hcv p hp).1 hc.2.ne'
  have hgD : DifferentiableWithinAt ℝ (bondiGammabarB D r) (deltaP a) p :=
    dgb.congr (fun q hq => gbD hΛ h ha hDp hv hq) (gbD hΛ h ha hDp hv hp)
  have hpull := (pull_at hΛ h ha hDp hv hp hgD).1
  have e1 : partialV (deltaP a) (bondiGammabarB D r) p = -Λ * Ω2 p * r p / bondiC D r p := by
    rw [Calc.partialV_congr (fun q hq => gbD hΛ h ha hDp hv hq) hp]
    exact dn_gammabar_v hs hp hpi (hcv p hp).1 (hcv p hp).2 hc.2.ne'
  have hW : partialV (bondiImage D r a) (bondiGamBar D r a) (chartMap (uB D r) r p) =
      partialV (bondiImage D r a) (bondiPullback D r a (bondiGammabarB D r))
        (chartMap (uB D r) r p) := rfl
  rw [hW, hpull, e1, val_gam hΛ h ha hDp hv hp]
  have hA := (hAS p hp).2.2.ne'
  have hΩ := (hs.2.2.2.2.2.1 p hp).ne'
  have hc0 := hc.2.ne'
  have h2 : (chartMap (uB D r) r p).2 = r p := rfl
  rw [h2, abs_of_neg hΛ]
  field_simp

/-- (B2) in the Bondi chart. -/
lemma clause_B2 : ∀ q ∈ bondiImage D r a,
    partialV (bondiImage D r a) (fun s => Real.log (bondiGam D Ω2 r a s)) q =
      q.2 * bondiX D r φ a q ^ 2 := by
  obtain ⟨hSU, hs, hinj, hΨ, hcd, hcv, hAS⟩ := bondi_ctx hΛ h ha hDp hv
  rintro _ ⟨p, hp, rfl⟩
  have hΩ := hs.2.2.2.2.2.1 p hp
  have hA := (hAS p hp).2.2.ne'
  have hc := hcd p hp
  have hcA : DifferentiableWithinAt ℝ
      (fun q => bondiC D r q * partialV (deltaP a) r q) (deltaP a) p :=
    (hcv p hp).1.mul (dn_dA hs hp)
  have hcA0 : bondiC D r p * partialV (deltaP a) r p ≠ 0 := mul_ne_zero hc.2.ne' hA
  have dγS : DifferentiableWithinAt ℝ
      (fun q => Ω2 q / (bondiC D r q * partialV (deltaP a) r q)) (deltaP a) p :=
    dwa_div (dn_dΩ hs hp) hcA hcA0
  have dγD : DifferentiableWithinAt ℝ (bondiGammaB D Ω2 r) (deltaP a) p :=
    dγS.congr (fun q hq => gamD hΛ h ha hDp hv hq) (gamD hΛ h ha hDp hv hp)
  have hγ0 : bondiGammaB D Ω2 r p ≠ 0 := by
    rw [gamD hΛ h ha hDp hv hp]; exact div_ne_zero hΩ.ne' hcA0
  have dG : DifferentiableWithinAt ℝ (fun q => Real.log (bondiGammaB D Ω2 r q)) (deltaP a) p :=
    dγD.log hγ0
  have hpull := (pull_at hΛ h ha hDp hv hp dG).1
  have e1 : partialV (deltaP a) (fun q => Real.log (bondiGammaB D Ω2 r q)) p =
      r p * partialV (deltaP a) φ p ^ 2 / partialV (deltaP a) r p := by
    rw [Calc.partialV_congr (s := deltaP a)
      (g := fun q => Real.log (Ω2 q / (bondiC D r q * partialV (deltaP a) r q)))
      (fun q hq => by simp only [gamD hΛ h ha hDp hv hq]) hp]
    exact dn_logGamma_v hs hp (hcv p hp).1 (hcv p hp).2 hc.2.ne' hA
  have hW : partialV (bondiImage D r a) (fun s => Real.log (bondiGam D Ω2 r a s))
      (chartMap (uB D r) r p) = partialV (bondiImage D r a)
        (bondiPullback D r a (fun q => Real.log (bondiGammaB D Ω2 r q)))
        (chartMap (uB D r) r p) := rfl
  rw [hW, hpull, e1, val_X hΛ h ha hDp hv hp]
  have h2 : (chartMap (uB D r) r p).2 = r p := rfl
  rw [h2]
  field_simp

/-- (B5) in the Bondi chart. -/
lemma clause_B5 : ∀ q ∈ bondiImage D r a, partialV (bondiImage D r a) (bondiMass Λ D Ω2 r a) q =
    2 * q.2 * (bondiGamBar D r a q / bondiGam D Ω2 r a q) * bondiX D r φ a q ^ 2 := by
  obtain ⟨hSU, hs, hinj, hΨ, hcd, hcv, hAS⟩ := bondi_ctx hΛ h ha hDp hv
  rintro _ ⟨p, hp, rfl⟩
  have hpi := deltaP_closure_interior ha hp
  have hΩ := hs.2.2.2.2.2.1 p hp
  have hA := (hAS p hp).2.2.ne'
  have hc := hcd p hp
  have dmD : DifferentiableWithinAt ℝ (hawkingMass Λ D Ω2 r) (deltaP a) p :=
    (dn_mass_diff hs hp).congr (fun q hq => mD hΛ h ha hDp hv hq) (mD hΛ h ha hDp hv hp)
  have hpull := (pull_at hΛ h ha hDp hv hp dmD).1
  have e1 : partialV (deltaP a) (hawkingMass Λ D Ω2 r) p =
      -4 * (Ω2 p)⁻¹ * r p * partialU (deltaP a) r p * partialV (deltaP a) φ p ^ 2 := by
    rw [Calc.partialV_congr (fun q hq => mD hΛ h ha hDp hv hq) hp]
    exact dn_mass_v hs hp hpi
  unfold bondiMass
  rw [hpull, e1]
  have h2 : (chartMap (uB D r) r p).2 = r p := rfl
  rw [h2, val_gb hΛ h ha hDp hv hp, val_gam hΛ h ha hDp hv hp, val_X hΛ h ha hDp hv hp]
  have hΩ0 := hΩ.ne'
  have hc0 := hc.2.ne'
  field_simp
  ring

end Clauses3

end CriticalCollapse.Cont180

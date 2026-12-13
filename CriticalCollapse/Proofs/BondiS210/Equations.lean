module

public import CriticalCollapse.Proofs.BondiS210.Transport

@[expose] public section

namespace CriticalCollapse.BondiS210

open Set Mg155 Cont180 Mixed204

section W3v

variable {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D P : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
variable (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ)
  (hSU0 : UniqueDiffOn ℝ (P \ centerLine)) (hP : P ⊆ D)
  (hpast : ∀ p ∈ P, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ P)
  (hv : ∀ q ∈ P, 0 < partialV D r q)
include hΛ h hSU0 hP hpast hv

/-- Graph node MG-W3V#bondi-forms (MASS-GAP L1126): (B3) on the general Bondi image. -/
lemma clause_B3 : ∀ q ∈ bondiImage D r (P \ centerLine), partialV (bondiImage D r (P \ centerLine)) (bondiGamBar D r (P \ centerLine)) q =
    |Λ| * q.2 * bondiGam D Ω2 r (P \ centerLine) q := by
  have hDp : P \ centerLine ⊆ D := fun q hq => hP hq.1
  obtain ⟨hSU, hs, hinj, hΨ, hcd, hcv, hAS⟩ := bondi_ctx hΛ h hSU0 hP hpast hv
  rintro _ ⟨p, hp, rfl⟩
  have hpi := pastSet_subset_closure_interior (hP.trans h.2.1) hpast hSU0 hp
  have hc := hcd p hp
  have dgb : DifferentiableWithinAt ℝ
      (fun q => -2 * partialU (P \ centerLine) r q / bondiC D r q) (P \ centerLine) p :=
    dwa_div ((dn_dB hs hp).const_mul (-2)) (hcv p hp).1 hc.2.ne'
  have hgD : DifferentiableWithinAt ℝ (bondiGammabarB D r) (P \ centerLine) p :=
    dgb.congr (fun q hq => gbD hΛ h hSU0 hP hpast hv hq) (gbD hΛ h hSU0 hP hpast hv hp)
  have hpull := (pull_at hΛ h hSU0 hP hpast hv hp hgD).1
  have e1 : partialV (P \ centerLine) (bondiGammabarB D r) p = -Λ * Ω2 p * r p / bondiC D r p := by
    rw [Calc.partialV_congr (fun q hq => gbD hΛ h hSU0 hP hpast hv hq) hp]
    exact dn_gammabar_v hs hp hpi (hcv p hp).1 (hcv p hp).2 hc.2.ne'
  have hW : partialV (bondiImage D r (P \ centerLine)) (bondiGamBar D r (P \ centerLine)) (chartMap (uB D r) r p) =
      partialV (bondiImage D r (P \ centerLine)) (bondiPullback D r (P \ centerLine) (bondiGammabarB D r))
        (chartMap (uB D r) r p) := rfl
  rw [hW, hpull, e1, val_gam hΛ h hSU0 hP hpast hv hp]
  have hA := (hAS p hp).2.2.ne'
  have hΩ := (hs.2.2.2.2.2.1 p hp).ne'
  have hc0 := hc.2.ne'
  have h2 : (chartMap (uB D r) r p).2 = r p := rfl
  rw [h2, abs_of_neg hΛ]
  field_simp

/-- Graph node MG-W3V#bondi-forms (MASS-GAP L1126): (B2) on the general Bondi image. -/
lemma clause_B2 : ∀ q ∈ bondiImage D r (P \ centerLine),
    partialV (bondiImage D r (P \ centerLine)) (fun s => Real.log (bondiGam D Ω2 r (P \ centerLine) s)) q =
      q.2 * bondiX D r φ (P \ centerLine) q ^ 2 := by
  have hDp : P \ centerLine ⊆ D := fun q hq => hP hq.1
  obtain ⟨hSU, hs, hinj, hΨ, hcd, hcv, hAS⟩ := bondi_ctx hΛ h hSU0 hP hpast hv
  rintro _ ⟨p, hp, rfl⟩
  have hΩ := hs.2.2.2.2.2.1 p hp
  have hA := (hAS p hp).2.2.ne'
  have hc := hcd p hp
  have hcA : DifferentiableWithinAt ℝ
      (fun q => bondiC D r q * partialV (P \ centerLine) r q) (P \ centerLine) p :=
    (hcv p hp).1.mul (dn_dA hs hp)
  have hcA0 : bondiC D r p * partialV (P \ centerLine) r p ≠ 0 := mul_ne_zero hc.2.ne' hA
  have dγS : DifferentiableWithinAt ℝ
      (fun q => Ω2 q / (bondiC D r q * partialV (P \ centerLine) r q)) (P \ centerLine) p :=
    dwa_div (dn_dΩ hs hp) hcA hcA0
  have dγD : DifferentiableWithinAt ℝ (bondiGammaB D Ω2 r) (P \ centerLine) p :=
    dγS.congr (fun q hq => gamD hΛ h hSU0 hP hpast hv hq) (gamD hΛ h hSU0 hP hpast hv hp)
  have hγ0 : bondiGammaB D Ω2 r p ≠ 0 := by
    rw [gamD hΛ h hSU0 hP hpast hv hp]; exact div_ne_zero hΩ.ne' hcA0
  have dG : DifferentiableWithinAt ℝ (fun q => Real.log (bondiGammaB D Ω2 r q)) (P \ centerLine) p :=
    dγD.log hγ0
  have hpull := (pull_at hΛ h hSU0 hP hpast hv hp dG).1
  have e1 : partialV (P \ centerLine) (fun q => Real.log (bondiGammaB D Ω2 r q)) p =
      r p * partialV (P \ centerLine) φ p ^ 2 / partialV (P \ centerLine) r p := by
    rw [Calc.partialV_congr (s := P \ centerLine)
      (g := fun q => Real.log (Ω2 q / (bondiC D r q * partialV (P \ centerLine) r q)))
      (fun q hq => by simp only [gamD hΛ h hSU0 hP hpast hv hq]) hp]
    exact dn_logGamma_v hs hp (hcv p hp).1 (hcv p hp).2 hc.2.ne' hA
  have hW : partialV (bondiImage D r (P \ centerLine)) (fun s => Real.log (bondiGam D Ω2 r (P \ centerLine) s))
      (chartMap (uB D r) r p) = partialV (bondiImage D r (P \ centerLine))
        (bondiPullback D r (P \ centerLine) (fun q => Real.log (bondiGammaB D Ω2 r q)))
        (chartMap (uB D r) r p) := rfl
  rw [hW, hpull, e1, val_X hΛ h hSU0 hP hpast hv hp]
  have h2 : (chartMap (uB D r) r p).2 = r p := rfl
  rw [h2]
  field_simp


end W3v

end CriticalCollapse.BondiS210

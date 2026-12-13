module

public import CriticalCollapse.Proofs.Cont180.BondiEq3

@[expose] public section

namespace CriticalCollapse.Cont180

open Set Mg155

section Clauses4

variable {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ} {a : ℝ}
variable (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ) (ha : 0 < a)
  (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q)
include hΛ h ha hDp hv

omit hΛ h ha hDp hv in
lemma mem_image_chart {p : ℝ × ℝ} (hp : p ∈ deltaP a) :
    chartMap (uB D r) r p ∈ bondiImage D r a := mem_image_of_mem _ hp

/-- (B4) in the Bondi chart: `n m = -4 r γ⁻¹ Y²`, `n = ∂_u - (γ̄/2) ∂_r`. -/
lemma clause_B4 : ∀ q ∈ bondiImage D r a,
    partialU (bondiImage D r a) (bondiMass Λ D Ω2 r a) q -
      1 / 2 * bondiGamBar D r a q * partialV (bondiImage D r a) (bondiMass Λ D Ω2 r a) q =
    -4 * q.2 * (bondiGam D Ω2 r a q)⁻¹ * bondiY D r φ a q ^ 2 := by
  obtain ⟨hSU, hs, hinj, hΨ, hcd, hcv, hAS⟩ := bondi_ctx hΛ h ha hDp hv
  rintro _ ⟨p, hp, rfl⟩
  have hpi := deltaP_closure_interior ha hp
  have hΩ := hs.2.2.2.2.2.1 p hp
  have hA := (hAS p hp).2.2.ne'
  have hc := hcd p hp
  have dmD : DifferentiableWithinAt ℝ (hawkingMass Λ D Ω2 r) (deltaP a) p :=
    (dn_mass_diff hs hp).congr (fun q hq => mD hΛ h ha hDp hv hq) (mD hΛ h ha hDp hv hp)
  have hpull := pull_at hΛ h ha hDp hv hp dmD
  have e1 : partialV (deltaP a) (hawkingMass Λ D Ω2 r) p =
      -4 * (Ω2 p)⁻¹ * r p * partialU (deltaP a) r p * partialV (deltaP a) φ p ^ 2 := by
    rw [Calc.partialV_congr (fun q hq => mD hΛ h ha hDp hv hq) hp]
    exact dn_mass_v hs hp hpi
  have e2 : partialU (deltaP a) (hawkingMass Λ D Ω2 r) p =
      -4 * (Ω2 p)⁻¹ * r p * partialV (deltaP a) r p * partialU (deltaP a) φ p ^ 2 := by
    rw [Calc.partialU_congr (fun q hq => mD hΛ h ha hDp hv hq) hp]
    exact dn_mass_u hs hp
  unfold bondiMass
  rw [hpull.2, hpull.1, e1, e2, val_gb hΛ h ha hDp hv hp, val_gam hΛ h ha hDp hv hp,
    val_Y hΛ h ha hDp hv hp]
  have h2 : (chartMap (uB D r) r p).2 = r p := rfl
  rw [h2]
  have hΩ0 := hΩ.ne'
  have hc0 := hc.2.ne'
  field_simp
  ring

/-- Centre values: at a point of `Δ_p` with `r = 0`, `∂_u r = -∂_v r` and `∂_uφ = ∂_vφ`. -/
lemma centre_vals {p : ℝ × ℝ} (hp : p ∈ deltaP a) (hr0 : r p = 0) :
    partialU (deltaP a) r p = -partialV (deltaP a) r p ∧
      partialU (deltaP a) φ p = partialV (deltaP a) φ p := by
  obtain ⟨hSU, hs, hinj, hΨ, hcd, hcv, hAS⟩ := bondi_ctx hΛ h ha hDp hv
  have hsolD := h.2.2.2.2.2.1
  have hc : p ∈ centerLine := ((h.2.2.2.2.2.2.1 p (hDp hp)).2).mp hr0
  have hpe : p = (p.1, p.1) := Prod.ext rfl hc.symm
  have hreg := BPIds2.gt04_regularCentre_of_isDevelopment h
  have hD : (p.1, p.1) ∈ D := by rw [← hpe]; exact hDp hp
  have hfo := BPIds2.gt04_centre_firstOrder hreg hD
  have hpar := BPIds2.gt04_centre_scalarParity hreg hD
  rw [← hpe] at hfo hpar
  have hk : (k : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (show k ≠ 0 by have := hsolD.1; omega)
  have dφ : DifferentiableWithinAt ℝ φ D p :=
    DoubleNull.differentiableWithinAt_of_contDiffOn hsolD.2.2.2.2.1 hk (hDp hp)
  rw [(hAS p hp).2.1, (hAS p hp).1, Model2.partialU_subset hDp hSU hp dφ,
    Model2.partialV_subset hDp hSU hp dφ]
  exact ⟨hfo.1, hpar⟩

/-- (B1) in the Bondi chart. -/
lemma clause_B1 : ∀ q ∈ bondiImage D r a, 0 < q.2 →
    2 * partialU (bondiImage D r a) (bondiX D r φ a) q + q.2⁻¹ * bondiW D r φ a q -
      q.2⁻¹ * partialV (bondiImage D r a)
        (fun s => s.2 * bondiGamBar D r a s * bondiX D r φ a s) q = 0 := by
  obtain ⟨hSU, hs, hinj, hΨ, hcd, hcv, hAS⟩ := bondi_ctx hΛ h ha hDp hv
  rintro _ ⟨p, hp, rfl⟩ hq
  have h2 : (chartMap (uB D r) r p).2 = r p := rfl
  rw [h2] at hq ⊢
  have hρ : r p ≠ 0 := hq.ne'
  have hpi := deltaP_closure_interior ha hp
  have hA := (hAS p hp).2.2.ne'
  have hc := hcd p hp
  have hmem := mem_image_chart (D := D) (r := r) hp
  have dX0 := dn_dX0 hs hp hA
  have dgb : DifferentiableWithinAt ℝ
      (fun q => -2 * partialU (deltaP a) r q / bondiC D r q) (deltaP a) p :=
    dwa_div ((dn_dB hs hp).const_mul (-2)) (hcv p hp).1 hc.2.ne'
  have d1 : DifferentiableWithinAt ℝ (fun q => r q *
      (-2 * partialU (deltaP a) r q / bondiC D r q)) (deltaP a) p := (dn_dr hs hp).mul dgb
  have dG1 : DifferentiableWithinAt ℝ (fun q => r q *
      (-2 * partialU (deltaP a) r q / bondiC D r q) *
      (partialV (deltaP a) φ q / partialV (deltaP a) r q)) (deltaP a) p := d1.mul dX0
  have hXeq := eqOn_pullback (G := fun q => partialV (deltaP a) φ q / partialV (deltaP a) r q)
    hinj (fun p' hp' => val_X hΛ h ha hDp hv hp')
  have hUX : partialU (bondiImage D r a) (bondiX D r φ a) (chartMap (uB D r) r p) =
      (partialU (deltaP a) (fun q => partialV (deltaP a) φ q / partialV (deltaP a) r q) p -
        partialU (deltaP a) r p / partialV (deltaP a) r p *
          partialV (deltaP a) (fun q => partialV (deltaP a) φ q / partialV (deltaP a) r q) p) /
        bondiC D r p := by
    rw [Calc.partialU_congr (s := bondiImage D r a) hXeq hmem]
    exact (pull_at hΛ h ha hDp hv hp dX0).2
  have hF3 := eqOn_pullback (F := fun s : ℝ × ℝ => s.2 * bondiGamBar D r a s * bondiX D r φ a s)
    (G := fun q => r q * (-2 * partialU (deltaP a) r q / bondiC D r q) *
      (partialV (deltaP a) φ q / partialV (deltaP a) r q)) hinj (fun p' hp' => by
    have h2' : (chartMap (uB D r) r p').2 = r p' := rfl
    show (chartMap (uB D r) r p').2 * bondiGamBar D r a (chartMap (uB D r) r p') *
      bondiX D r φ a (chartMap (uB D r) r p') = r p' *
        (-2 * partialU (deltaP a) r p' / bondiC D r p') *
        (partialV (deltaP a) φ p' / partialV (deltaP a) r p')
    rw [h2', val_gb hΛ h ha hDp hv hp', val_X hΛ h ha hDp hv hp'])
  have hV3 : partialV (bondiImage D r a)
      (fun s => s.2 * bondiGamBar D r a s * bondiX D r φ a s) (chartMap (uB D r) r p) =
      partialV (deltaP a) (fun q => r q * (-2 * partialU (deltaP a) r q / bondiC D r q) *
        (partialV (deltaP a) φ q / partialV (deltaP a) r q)) p / partialV (deltaP a) r p := by
    rw [Calc.partialV_congr (s := bondiImage D r a) hF3 hmem]
    exact (pull_at hΛ h ha hDp hv hp dG1).1
  rw [hUX, hV3, val_W hΛ h ha hDp hv hp]
  exact dn_B1 hs hp hpi (hcv p hp).1 (hcv p hp).2 hc.2.ne' hA hρ

end Clauses4

end CriticalCollapse.Cont180

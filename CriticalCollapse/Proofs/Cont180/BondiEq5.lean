module

public import CriticalCollapse.Proofs.Cont180.BondiEq4

@[expose] public section

namespace CriticalCollapse.Cont180

open Set Mg155

section Clauses5

variable {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ} {a : ℝ}
variable (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ) (ha : 0 < a)
  (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q)
include hΛ h ha hDp hv

lemma val_dY {p : ℝ × ℝ} (hp : p ∈ deltaP a) :
    partialV (bondiImage D r a) (bondiY D r φ a) (chartMap (uB D r) r p) =
      partialV (deltaP a) (fun q => partialU (deltaP a) φ q / bondiC D r q) p /
        partialV (deltaP a) r p := by
  obtain ⟨hSU, hs, hinj, hΨ, hcd, hcv, hAS⟩ := bondi_ctx hΛ h ha hDp hv
  have dY0 : DifferentiableWithinAt ℝ (fun q => partialU (deltaP a) φ q / bondiC D r q)
      (deltaP a) p := dwa_div (dn_dφu hs hp) (hcv p hp).1 (hcd p hp).2.ne'
  have hYeq := eqOn_pullback (F := bondiY D r φ a)
    (G := fun q => partialU (deltaP a) φ q / bondiC D r q) hinj
    (fun p' hp' => val_Y hΛ h ha hDp hv hp')
  rw [Calc.partialV_congr (s := bondiImage D r a) hYeq (mem_image_chart (D := D) (r := r) hp)]
  exact (pull_at hΛ h ha hDp hv hp dY0).1

lemma val_dX {p : ℝ × ℝ} (hp : p ∈ deltaP a) :
    partialV (bondiImage D r a) (bondiX D r φ a) (chartMap (uB D r) r p) =
      partialV (deltaP a) (fun q => partialV (deltaP a) φ q / partialV (deltaP a) r q) p /
        partialV (deltaP a) r p ∧
    partialU (bondiImage D r a) (bondiX D r φ a) (chartMap (uB D r) r p) =
      (partialU (deltaP a) (fun q => partialV (deltaP a) φ q / partialV (deltaP a) r q) p -
        partialU (deltaP a) r p / partialV (deltaP a) r p *
          partialV (deltaP a) (fun q => partialV (deltaP a) φ q / partialV (deltaP a) r q) p) /
        bondiC D r p := by
  obtain ⟨hSU, hs, hinj, hΨ, hcd, hcv, hAS⟩ := bondi_ctx hΛ h ha hDp hv
  have dX0 := dn_dX0 hs hp (hAS p hp).2.2.ne'
  have hXeq := eqOn_pullback (G := fun q => partialV (deltaP a) φ q / partialV (deltaP a) r q)
    (F := bondiX D r φ a) hinj (fun p' hp' => val_X hΛ h ha hDp hv hp')
  rw [Calc.partialV_congr (s := bondiImage D r a) hXeq (mem_image_chart (D := D) (r := r) hp),
    Calc.partialU_congr (s := bondiImage D r a) hXeq (mem_image_chart (D := D) (r := r) hp)]
  exact pull_at hΛ h ha hDp hv hp dX0

lemma val_dgb {p : ℝ × ℝ} (hp : p ∈ deltaP a) :
    partialV (bondiImage D r a) (bondiGamBar D r a) (chartMap (uB D r) r p) =
      partialV (deltaP a) (fun q => -2 * partialU (deltaP a) r q / bondiC D r q) p /
        partialV (deltaP a) r p := by
  obtain ⟨hSU, hs, hinj, hΨ, hcd, hcv, hAS⟩ := bondi_ctx hΛ h ha hDp hv
  have dgb : DifferentiableWithinAt ℝ
      (fun q => -2 * partialU (deltaP a) r q / bondiC D r q) (deltaP a) p :=
    dwa_div ((dn_dB hs hp).const_mul (-2)) (hcv p hp).1 (hcd p hp).2.ne'
  have hgD : DifferentiableWithinAt ℝ (bondiGammabarB D r) (deltaP a) p :=
    dgb.congr (fun q hq => gbD hΛ h ha hDp hv hq) (gbD hΛ h ha hDp hv hp)
  have hpull := (pull_at hΛ h ha hDp hv hp hgD).1
  have hW : partialV (bondiImage D r a) (bondiGamBar D r a) (chartMap (uB D r) r p) =
      partialV (bondiImage D r a) (bondiPullback D r a (bondiGammabarB D r))
        (chartMap (uB D r) r p) := rfl
  rw [hW, hpull, Calc.partialV_congr (fun q hq => gbD hΛ h ha hDp hv hq) hp]

/-- (B1-out) in the Bondi chart: `2 r ∂_r Y + Y = (γ̄/2) X`. -/
lemma clause_B1out : ∀ q ∈ bondiImage D r a,
    2 * q.2 * partialV (bondiImage D r a) (bondiY D r φ a) q + bondiY D r φ a q =
      bondiGamBar D r a q / 2 * bondiX D r φ a q := by
  obtain ⟨hSU, hs, hinj, hΨ, hcd, hcv, hAS⟩ := bondi_ctx hΛ h ha hDp hv
  rintro _ ⟨p, hp, rfl⟩
  have h2 : (chartMap (uB D r) r p).2 = r p := rfl
  rw [h2]
  have hpi := deltaP_closure_interior ha hp
  have hA := (hAS p hp).2.2.ne'
  have hc := hcd p hp
  rw [val_dY hΛ h ha hDp hv hp, val_Y hΛ h ha hDp hv hp, val_gb hΛ h ha hDp hv hp,
    val_X hΛ h ha hDp hv hp]
  by_cases hρ : r p = 0
  · obtain ⟨hB, hφ⟩ := centre_vals hΛ h ha hDp hv hp hρ
    rw [hρ, hB, hφ]
    have hc0 := hc.2.ne'
    field_simp
    ring
  · exact dn_B1out hs hp hpi (hcv p hp).1 (hcv p hp).2 hc.2.ne' hA hρ

/-- (B1-in) in the Bondi chart: `n X = ∂_r Y + ½ (∂_r γ̄) X = (γ̄ X - 2 Y)/(4 r) + ½ (∂_r γ̄) X`. -/
lemma clause_B1in : ∀ q ∈ bondiImage D r a, 0 < q.2 →
    partialU (bondiImage D r a) (bondiX D r φ a) q -
        bondiGamBar D r a q / 2 * partialV (bondiImage D r a) (bondiX D r φ a) q =
      partialV (bondiImage D r a) (bondiY D r φ a) q +
        1 / 2 * partialV (bondiImage D r a) (bondiGamBar D r a) q * bondiX D r φ a q ∧
    partialU (bondiImage D r a) (bondiX D r φ a) q -
        bondiGamBar D r a q / 2 * partialV (bondiImage D r a) (bondiX D r φ a) q =
      (bondiGamBar D r a q * bondiX D r φ a q - 2 * bondiY D r φ a q) / (4 * q.2) +
        1 / 2 * partialV (bondiImage D r a) (bondiGamBar D r a) q * bondiX D r φ a q := by
  obtain ⟨hSU, hs, hinj, hΨ, hcd, hcv, hAS⟩ := bondi_ctx hΛ h ha hDp hv
  rintro _ ⟨p, hp, rfl⟩ hq
  have h2 : (chartMap (uB D r) r p).2 = r p := rfl
  rw [h2] at hq ⊢
  have hρ : r p ≠ 0 := hq.ne'
  have hpi := deltaP_closure_interior ha hp
  have hA := (hAS p hp).2.2.ne'
  have hc := hcd p hp
  have key := dn_B1in hs hp hpi (hcv p hp).1 (hcv p hp).2 hc.2.ne' hA hρ
  rw [(val_dX hΛ h ha hDp hv hp).2, (val_dX hΛ h ha hDp hv hp).1, val_gb hΛ h ha hDp hv hp,
    val_dY hΛ h ha hDp hv hp, val_dgb hΛ h ha hDp hv hp, val_X hΛ h ha hDp hv hp,
    val_Y hΛ h ha hDp hv hp]
  refine ⟨key.1, ?_⟩
  rw [key.1, key.2]

end Clauses5

end CriticalCollapse.Cont180

module

public import CriticalCollapse.Proofs.Cont180.BondiEq5

@[expose] public section

namespace CriticalCollapse.Cont180

open Set Mg155

section Clauses6

variable {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ} {a : ℝ}
variable (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ) (ha : 0 < a)
  (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q)
include hΛ h ha hDp hv

/-- (B1-ξ) in the Bondi chart: `ξ := w - γ̄ X` satisfies `∂_r(r ξ) = - r ∂_r w` and
`ξ = 0` at `r = 0`. -/
lemma clause_Bxi : ∀ q ∈ bondiImage D r a,
    partialV (bondiImage D r a)
        (fun s => s.2 * (bondiW D r φ a s - bondiGamBar D r a s * bondiX D r φ a s)) q =
      - q.2 * partialV (bondiImage D r a) (bondiW D r φ a) q ∧
    (q.2 = 0 → bondiW D r φ a q - bondiGamBar D r a q * bondiX D r φ a q = 0) := by
  obtain ⟨hSU, hs, hinj, hΨ, hcd, hcv, hAS⟩ := bondi_ctx hΛ h ha hDp hv
  rintro _ ⟨p, hp, rfl⟩
  have h2 : (chartMap (uB D r) r p).2 = r p := rfl
  rw [h2]
  have hpi := deltaP_closure_interior ha hp
  have hA := (hAS p hp).2.2.ne'
  have hc := hcd p hp
  have hmem := mem_image_chart (D := D) (r := r) hp
  have hU := hSU p hp
  have dr := dn_dr hs hp
  have dB := dn_dB hs hp
  have dA := dn_dA hs hp
  have dBA : DifferentiableWithinAt ℝ
      (fun q => partialU (deltaP a) r q / partialV (deltaP a) r q) (deltaP a) p := dwa_div dB dA hA
  have dprod : DifferentiableWithinAt ℝ (fun q => partialU (deltaP a) r q /
      partialV (deltaP a) r q * partialV (deltaP a) φ q) (deltaP a) p := dBA.mul (dn_dφv hs hp)
  have dnum : DifferentiableWithinAt ℝ (fun q => partialU (deltaP a) φ q -
      partialU (deltaP a) r q / partialV (deltaP a) r q * partialV (deltaP a) φ q)
        (deltaP a) p := (dn_dφu hs hp).sub dprod
  have dw : DifferentiableWithinAt ℝ (fun q => (partialU (deltaP a) φ q -
      partialU (deltaP a) r q / partialV (deltaP a) r q * partialV (deltaP a) φ q) /
        bondiC D r q) (deltaP a) p := dwa_div dnum (hcv p hp).1 hc.2.ne'
  have dgb : DifferentiableWithinAt ℝ
      (fun q => -2 * partialU (deltaP a) r q / bondiC D r q) (deltaP a) p :=
    dwa_div (dB.const_mul (-2)) (hcv p hp).1 hc.2.ne'
  have dX := dn_dX0 hs hp hA
  have dgX : DifferentiableWithinAt ℝ (fun q => (-2 * partialU (deltaP a) r q / bondiC D r q) *
      (partialV (deltaP a) φ q / partialV (deltaP a) r q)) (deltaP a) p := dgb.mul dX
  have dsub : DifferentiableWithinAt ℝ (fun q => (partialU (deltaP a) φ q -
      partialU (deltaP a) r q / partialV (deltaP a) r q * partialV (deltaP a) φ q) /
        bondiC D r q - (-2 * partialU (deltaP a) r q / bondiC D r q) *
          (partialV (deltaP a) φ q / partialV (deltaP a) r q)) (deltaP a) p := dw.sub dgX
  have dG : DifferentiableWithinAt ℝ (fun q => r q * ((partialU (deltaP a) φ q -
      partialU (deltaP a) r q / partialV (deltaP a) r q * partialV (deltaP a) φ q) /
        bondiC D r q - (-2 * partialU (deltaP a) r q / bondiC D r q) *
          (partialV (deltaP a) φ q / partialV (deltaP a) r q))) (deltaP a) p := dr.mul dsub
  have hWeq := eqOn_pullback (F := bondiW D r φ a) (G := fun q => (partialU (deltaP a) φ q -
      partialU (deltaP a) r q / partialV (deltaP a) r q * partialV (deltaP a) φ q) /
        bondiC D r q) hinj (fun p' hp' => val_W hΛ h ha hDp hv hp')
  have hVw : partialV (bondiImage D r a) (bondiW D r φ a) (chartMap (uB D r) r p) =
      partialV (deltaP a) (fun q => (partialU (deltaP a) φ q -
        partialU (deltaP a) r q / partialV (deltaP a) r q * partialV (deltaP a) φ q) /
          bondiC D r q) p / partialV (deltaP a) r p := by
    rw [Calc.partialV_congr (s := bondiImage D r a) hWeq hmem]
    exact (pull_at hΛ h ha hDp hv hp dw).1
  have hF4 := eqOn_pullback (F := fun s : ℝ × ℝ => s.2 * (bondiW D r φ a s -
      bondiGamBar D r a s * bondiX D r φ a s))
    (G := fun q => r q * ((partialU (deltaP a) φ q -
      partialU (deltaP a) r q / partialV (deltaP a) r q * partialV (deltaP a) φ q) /
        bondiC D r q - (-2 * partialU (deltaP a) r q / bondiC D r q) *
          (partialV (deltaP a) φ q / partialV (deltaP a) r q))) hinj (fun p' hp' => by
    have h2' : (chartMap (uB D r) r p').2 = r p' := rfl
    show (chartMap (uB D r) r p').2 * (bondiW D r φ a (chartMap (uB D r) r p') -
      bondiGamBar D r a (chartMap (uB D r) r p') * bondiX D r φ a (chartMap (uB D r) r p')) =
        r p' * ((partialU (deltaP a) φ p' -
      partialU (deltaP a) r p' / partialV (deltaP a) r p' * partialV (deltaP a) φ p') /
        bondiC D r p' - (-2 * partialU (deltaP a) r p' / bondiC D r p') *
          (partialV (deltaP a) φ p' / partialV (deltaP a) r p'))
    rw [h2', val_W hΛ h ha hDp hv hp', val_gb hΛ h ha hDp hv hp', val_X hΛ h ha hDp hv hp'])
  have hV4 : partialV (bondiImage D r a)
      (fun s => s.2 * (bondiW D r φ a s - bondiGamBar D r a s * bondiX D r φ a s))
        (chartMap (uB D r) r p) =
      partialV (deltaP a) (fun q => r q * ((partialU (deltaP a) φ q -
      partialU (deltaP a) r q / partialV (deltaP a) r q * partialV (deltaP a) φ q) /
        bondiC D r q - (-2 * partialU (deltaP a) r q / bondiC D r q) *
          (partialV (deltaP a) φ q / partialV (deltaP a) r q))) p / partialV (deltaP a) r p := by
    rw [Calc.partialV_congr (s := bondiImage D r a) hF4 hmem]
    exact (pull_at hΛ h ha hDp hv hp dG).1
  have hξc : r p = 0 → (partialU (deltaP a) φ p -
      partialU (deltaP a) r p / partialV (deltaP a) r p * partialV (deltaP a) φ p) /
        bondiC D r p - (-2 * partialU (deltaP a) r p / bondiC D r p) *
          (partialV (deltaP a) φ p / partialV (deltaP a) r p) = 0 := by
    intro hρ
    obtain ⟨hB, hφ⟩ := centre_vals hΛ h ha hDp hv hp hρ
    rw [hB, hφ]
    have hc0 := hc.2.ne'
    field_simp
    ring
  constructor
  · rw [hV4, hVw]
    by_cases hρ : r p = 0
    · rw [DoubleNull.partialV_mul hU dr dsub, hξc hρ, hρ]
      simp
    · rw [dn_Bxi hs hp hpi (hcv p hp).1 (hcv p hp).2 hc.2.ne' hA hρ]
      ring
  · intro h0
    have hρ : r p = 0 := h0
    rw [val_W hΛ h ha hDp hv hp, val_gb hΛ h ha hDp hv hp, val_X hΛ h ha hDp hv hp]
    exact hξc hρ

end Clauses6

end CriticalCollapse.Cont180

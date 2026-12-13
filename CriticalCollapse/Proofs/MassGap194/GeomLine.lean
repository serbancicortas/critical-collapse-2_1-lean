module

public import CriticalCollapse.Proofs.Cont180.BondiEqMain
public import CriticalCollapse.Proofs.MassGap194.GeomRadial

@[expose] public section

namespace CriticalCollapse.MassGap194

open Set Mg155 Cont180

/-- Derivative of a function differentiable within `S` along the line `t ↦ (u,t)`. -/
lemma line_deriv {S : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ} {u t : ℝ} {J : Set ℝ}
    (hF : DifferentiableWithinAt ℝ F S (u, t)) (hmaps : MapsTo (fun s : ℝ => ((u, s) : ℝ × ℝ)) J S) :
    HasDerivWithinAt (fun s => F (u, s)) (partialV S F (u, t)) J t := by
  have hl : HasDerivWithinAt (fun s : ℝ => ((u, s) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) J t :=
    (hasDerivWithinAt_const t J u).prodMk (hasDerivWithinAt_id t J)
  have := hF.hasFDerivWithinAt.comp_hasDerivWithinAt t hl hmaps
  unfold partialV
  exact this

section Line

variable {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ} {a : ℝ}
variable (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ) (ha : 0 < a)
  (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q)
include hΛ h ha hDp hv

/-- Double-null facts behind (B2), (B3) at a point of `Δ_p`: differentiability of `γ̄`, `γ`,
positivity of `γ`, and `∂_v γ̄ = |Λ| r γ ∂_v r`, `∂_v log γ = r X² ∂_v r`. -/
lemma geom_dn {p : ℝ × ℝ} (hp : p ∈ deltaP a) :
    DifferentiableWithinAt ℝ (bondiGammabarB D r) (deltaP a) p ∧
    DifferentiableWithinAt ℝ (bondiGammaB D Ω2 r) (deltaP a) p ∧
    0 < bondiGammaB D Ω2 r p ∧
    partialV (deltaP a) (bondiGammabarB D r) p =
      |Λ| * r p * bondiGammaB D Ω2 r p * partialV (deltaP a) r p ∧
    partialV (deltaP a) (fun q => Real.log (bondiGammaB D Ω2 r q)) p =
      r p * bondiX D r φ a (chartMap (uB D r) r p) ^ 2 * partialV (deltaP a) r p := by
  obtain ⟨hSU, hs, hinj, hΨ, hcd, hcv, hAS⟩ := bondi_ctx hΛ h ha hDp hv
  have hc := hcd p hp
  have hA := (hAS p hp).2.2
  have hΩ := hs.2.2.2.2.2.1 p hp
  have dgb : DifferentiableWithinAt ℝ
      (fun q => -2 * partialU (deltaP a) r q / bondiC D r q) (deltaP a) p :=
    dwa_div ((dn_dB hs hp).const_mul (-2)) (hcv p hp).1 hc.2.ne'
  have hgD : DifferentiableWithinAt ℝ (bondiGammabarB D r) (deltaP a) p :=
    dgb.congr (fun q hq => gbD hΛ h ha hDp hv hq) (gbD hΛ h ha hDp hv hp)
  have hcA : DifferentiableWithinAt ℝ
      (fun q => bondiC D r q * partialV (deltaP a) r q) (deltaP a) p :=
    (hcv p hp).1.mul (dn_dA hs hp)
  have hcA0 : 0 < bondiC D r p * partialV (deltaP a) r p := mul_pos hc.2 hA
  have dγS : DifferentiableWithinAt ℝ
      (fun q => Ω2 q / (bondiC D r q * partialV (deltaP a) r q)) (deltaP a) p :=
    dwa_div (dn_dΩ hs hp) hcA hcA0.ne'
  have dγD : DifferentiableWithinAt ℝ (bondiGammaB D Ω2 r) (deltaP a) p :=
    dγS.congr (fun q hq => gamD hΛ h ha hDp hv hq) (gamD hΛ h ha hDp hv hp)
  have hγpos : 0 < bondiGammaB D Ω2 r p := by
    rw [gamD hΛ h ha hDp hv hp]; exact div_pos hΩ hcA0
  have hmem : chartMap (uB D r) r p ∈ bondiImage D r a := mem_image_of_mem _ hp
  have hγv : bondiGam D Ω2 r a (chartMap (uB D r) r p) = bondiGammaB D Ω2 r p := by
    simp only [bondiGam, bondiPullback, left_inv hΛ h ha hDp hv hp]
  refine ⟨hgD, dγD, hγpos, ?_, ?_⟩
  · have hpull := (pull_at hΛ h ha hDp hv hp hgD).1
    have hB3 := clause_B3 hΛ h ha hDp hv _ hmem
    have hW : partialV (bondiImage D r a) (bondiGamBar D r a) (chartMap (uB D r) r p) =
        partialV (bondiImage D r a) (bondiPullback D r a (bondiGammabarB D r))
          (chartMap (uB D r) r p) := rfl
    rw [hW, hpull, hγv] at hB3
    have h2 : (chartMap (uB D r) r p).2 = r p := rfl
    rw [h2] at hB3
    rw [div_eq_iff hA.ne'] at hB3
    exact hB3
  · have dG : DifferentiableWithinAt ℝ (fun q => Real.log (bondiGammaB D Ω2 r q)) (deltaP a) p :=
      dγD.log hγpos.ne'
    have hpull := (pull_at hΛ h ha hDp hv hp dG).1
    have hB2 := clause_B2 hΛ h ha hDp hv _ hmem
    have hW : partialV (bondiImage D r a) (fun s => Real.log (bondiGam D Ω2 r a s))
        (chartMap (uB D r) r p) = partialV (bondiImage D r a)
          (bondiPullback D r a (fun q => Real.log (bondiGammaB D Ω2 r q)))
          (chartMap (uB D r) r p) := rfl
    rw [hW, hpull] at hB2
    have h2 : (chartMap (uB D r) r p).2 = r p := rfl
    rw [h2, div_eq_iff hA.ne'] at hB2
    exact hB2

end Line

end CriticalCollapse.MassGap194

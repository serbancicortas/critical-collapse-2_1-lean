module

public import CriticalCollapse.Proofs.MassGap194.GeomLine

@[expose] public section

namespace CriticalCollapse.MassGap194

open Set Mg155 Cont180

section W3v

variable {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ} {a : ℝ}
variable (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ) (ha : 0 < a)
  (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q)
include hΛ h ha hDp hv

/-- A Bondi field that is the pull-back `G ∘ Φ⁻¹` of a field `G` continuous on `Δ_p` is
continuous on the Bondi domain `Φ(Δ_p)`. -/
lemma bondi_continuousOn_of_pull {F G : ℝ × ℝ → ℝ} (hG : ContinuousOn G (deltaP a))
    (hFG : ∀ p ∈ deltaP a, F (chartMap (uB D r) r p) = G p) :
    ContinuousOn F (bondiImage D r a) := by
  obtain ⟨-, -, hinj, hΨ, -⟩ := bondi_ctx hΛ h ha hDp hv
  have hmapsΨ : MapsTo (Function.invFunOn (chartMap (uB D r) r) (deltaP a))
      (bondiImage D r a) (deltaP a) :=
    (surjOn_image (chartMap (uB D r) r) (deltaP a)).mapsTo_invFunOn
  refine (hG.comp hΨ.continuousOn hmapsΨ).congr ?_
  rintro _ ⟨p, hp, rfl⟩
  simp only [Function.comp, left_inv hΛ h ha hDp hv hp, hFG p hp]

/-- Graph node MG-W3V#bondi-forms, first-order part
(intermediate): on `Φ(Δ_p)`, `X = Q/∂_v r` (`Q = ∂_vφ`),
`∂_r X = ∂_vQ/(∂_v r)² - Q ∂_v² r/(∂_v r)³`, and `X`, `∂_r X`, `w`, `Y` are continuous. -/
theorem mgW3v_bondiForms_firstOrder :
    (∀ p ∈ deltaP a,
      bondiX D r φ a (chartMap (uB D r) r p) =
        partialV (deltaP a) φ p / partialV (deltaP a) r p ∧
      partialV (bondiImage D r a) (bondiX D r φ a) (chartMap (uB D r) r p) =
        partialV (deltaP a) (partialV (deltaP a) φ) p / partialV (deltaP a) r p ^ 2 -
          partialV (deltaP a) φ p * partialV (deltaP a) (partialV (deltaP a) r) p /
            partialV (deltaP a) r p ^ 3) ∧
    ContinuousOn (bondiX D r φ a) (bondiImage D r a) ∧
    ContinuousOn (partialV (bondiImage D r a) (bondiX D r φ a)) (bondiImage D r a) ∧
    ContinuousOn (bondiW D r φ a) (bondiImage D r a) ∧
    ContinuousOn (bondiY D r φ a) (bondiImage D r a) := by
  obtain ⟨hSU, hs, hinj, hΨ, hcd, hcv, hAS⟩ := bondi_ctx hΛ h ha hDp hv
  set S := deltaP a with hS
  obtain ⟨hφ2, hr2, -⟩ := dn_c2 hs
  have hφ1 : ContDiffOn ℝ 1 (partialV S φ) S := DoubleNull.contDiffOn_partialV (n := 1) hφ2 hSU
  have hr1 : ContDiffOn ℝ 1 (partialV S r) S := DoubleNull.contDiffOn_partialV (n := 1) hr2 hSU
  have hφu : ContDiffOn ℝ 1 (partialU S φ) S := DoubleNull.contDiffOn_partialU (n := 1) hφ2 hSU
  have hru : ContDiffOn ℝ 1 (partialU S r) S := DoubleNull.contDiffOn_partialU (n := 1) hr2 hSU
  have hφvv : ContinuousOn (partialV S (partialV S φ)) S :=
    (DoubleNull.contDiffOn_partialV (n := 0) (by simpa using hφ1) hSU).continuousOn
  have hrvv : ContinuousOn (partialV S (partialV S r)) S :=
    (DoubleNull.contDiffOn_partialV (n := 0) (by simpa using hr1) hSU).continuousOn
  have hA0 : ∀ p ∈ S, partialV S r p ≠ 0 := fun p hp => (hAS p hp).2.2.ne'
  have hcc : ContinuousOn (bondiC D r) S := fun p hp => (hcv p hp).1.continuousWithinAt
  -- `X` as a pull-back
  set G : ℝ × ℝ → ℝ := fun p => partialV S φ p / partialV S r p
  have hXG : EqOn (bondiX D r φ a) (bondiPullback D r a G) (bondiImage D r a) := by
    rintro _ ⟨p, hp, rfl⟩
    simp only [bondiPullback, left_inv hΛ h ha hDp hv hp, G]
    exact val_X hΛ h ha hDp hv hp
  have hdX : ∀ p ∈ S, partialV (bondiImage D r a) (bondiX D r φ a) (chartMap (uB D r) r p) =
      partialV S (partialV S φ) p / partialV S r p ^ 2 -
        partialV S φ p * partialV S (partialV S r) p / partialV S r p ^ 3 := by
    intro p hp
    have dG : DifferentiableWithinAt ℝ G S p := dwa_div (dn_dφv hs hp) (dn_dA hs hp) (hA0 p hp)
    rw [Calc.partialV_congr hXG (mem_image_of_mem _ hp), (pull_at hΛ h ha hDp hv hp dG).1,
      partialV_div' (hSU p hp) (hA0 p hp) (dn_dφv hs hp) (dn_dA hs hp)]
    have := hA0 p hp
    rw [← hS]
    field_simp
  refine ⟨fun p hp => ⟨val_X hΛ h ha hDp hv hp, hdX p hp⟩, ?_, ?_, ?_, ?_⟩
  · exact bondi_continuousOn_of_pull hΛ h ha hDp hv
      (hφ1.continuousOn.div hr1.continuousOn hA0) (fun p hp => val_X hΛ h ha hDp hv hp)
  · refine bondi_continuousOn_of_pull hΛ h ha hDp hv ?_ hdX
    exact (hφvv.div (hr1.continuousOn.pow 2) (fun p hp => pow_ne_zero 2 (hA0 p hp))).sub
      ((hφ1.continuousOn.mul hrvv).div (hr1.continuousOn.pow 3)
        (fun p hp => pow_ne_zero 3 (hA0 p hp)))
  · refine bondi_continuousOn_of_pull hΛ h ha hDp hv ?_ (fun p hp => val_W hΛ h ha hDp hv hp)
    exact (hφu.continuousOn.sub ((hru.continuousOn.div hr1.continuousOn hA0).mul
      hφ1.continuousOn)).div hcc (fun p hp => (hcd p hp).2.ne')
  · exact bondi_continuousOn_of_pull hΛ h ha hDp hv
      (hφu.continuousOn.div hcc (fun p hp => (hcd p hp).2.ne'))
      (fun p hp => val_Y hΛ h ha hDp hv hp)

/-- Bondi radial partial of a pulled-back `C¹` double-null field `G`:
`∂_r (G ∘ Φ⁻¹) = (∂_v G/∂_v r) ∘ Φ⁻¹`, continuous on `Φ(Δ_p)`. -/
lemma bondi_partialV_pull_continuousOn {G : ℝ × ℝ → ℝ}
    (hG : ContDiffOn ℝ 1 G (deltaP a)) :
    (∀ p ∈ deltaP a, partialV (bondiImage D r a) (bondiPullback D r a G)
      (chartMap (uB D r) r p) = partialV (deltaP a) G p / partialV (deltaP a) r p) ∧
    ContinuousOn (partialV (bondiImage D r a) (bondiPullback D r a G)) (bondiImage D r a) := by
  obtain ⟨hSU, hs, hinj, hΨ, hcd, hcv, hAS⟩ := bondi_ctx hΛ h ha hDp hv
  have hval : ∀ p ∈ deltaP a, partialV (bondiImage D r a) (bondiPullback D r a G)
      (chartMap (uB D r) r p) = partialV (deltaP a) G p / partialV (deltaP a) r p := fun p hp =>
    (pull_at hΛ h ha hDp hv hp ((hG p hp).differentiableWithinAt (by norm_num))).1
  refine ⟨hval, bondi_continuousOn_of_pull hΛ h ha hDp hv ?_ hval⟩
  obtain ⟨-, hr2, -⟩ := dn_c2 hs
  have hr1 : ContDiffOn ℝ 1 (partialV (deltaP a) r) (deltaP a) :=
    DoubleNull.contDiffOn_partialV (n := 1) hr2 hSU
  exact (DoubleNull.contDiffOn_partialV (n := 0) (by simpa using hG) hSU).continuousOn.div
    hr1.continuousOn (fun p hp => (hAS p hp).2.2.ne')

/-- Graph node MG-W3V#bondi-forms, intermediate:
`∂_r w = (∂_v r)⁻¹ ∂_v[(P - (∂_u r/∂_v r) Q)/u_B']` exists and is continuous on `Φ(Δ_p)`. -/
theorem mgW3v_bondiForms_drW :
    ContinuousOn (partialV (bondiImage D r a) (bondiW D r φ a)) (bondiImage D r a) := by
  obtain ⟨hSU, hs, hinj, hΨ, hcd, hcv, hAS⟩ := bondi_ctx hΛ h ha hDp hv
  set S := deltaP a with hS
  obtain ⟨hφ2, hr2, -⟩ := dn_c2 hs
  have hφ1 : ContDiffOn ℝ 1 (partialV S φ) S := DoubleNull.contDiffOn_partialV (n := 1) hφ2 hSU
  have hr1 : ContDiffOn ℝ 1 (partialV S r) S := DoubleNull.contDiffOn_partialV (n := 1) hr2 hSU
  have hφu : ContDiffOn ℝ 1 (partialU S φ) S := DoubleNull.contDiffOn_partialU (n := 1) hφ2 hSU
  have hru : ContDiffOn ℝ 1 (partialU S r) S := DoubleNull.contDiffOn_partialU (n := 1) hr2 hSU
  have hk : (1 : WithTop ℕ∞) ≤ k := by exact_mod_cast (show 1 ≤ k by have := hs.1; omega)
  have hc1 : ContDiffOn ℝ 1 (bondiC D r) S :=
    ((uB_integrand_contDiffOn h hDp).of_le hk).comp contDiff_fst.contDiffOn
      (fun q hq => fst_mem_Ico hq)
  set Gw : ℝ × ℝ → ℝ := fun p =>
    (partialU S φ p - partialU S r p / partialV S r p * partialV S φ p) / bondiC D r p
  have hGw : ContDiffOn ℝ 1 Gw S :=
    (hφu.sub ((hru.div hr1 (fun p hp => (hAS p hp).2.2.ne')).mul hφ1)).div hc1
      (fun p hp => (hcd p hp).2.ne')
  have hWG : EqOn (bondiW D r φ a) (bondiPullback D r a Gw) (bondiImage D r a) := by
    rintro _ ⟨p, hp, rfl⟩
    simp only [bondiPullback, left_inv hΛ h ha hDp hv hp, Gw]
    exact val_W hΛ h ha hDp hv hp
  have hc := (bondi_partialV_pull_continuousOn hΛ h ha hDp hv hGw).2
  refine hc.congr (fun q hq => ?_)
  exact Calc.partialV_congr hWG hq

end W3v

end CriticalCollapse.MassGap194

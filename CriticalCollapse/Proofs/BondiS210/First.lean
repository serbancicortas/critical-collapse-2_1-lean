module

public import CriticalCollapse.Proofs.BondiS210.Transport

@[expose] public section

namespace CriticalCollapse.BondiS210

open Set Mg155 Cont180

section W3v

variable {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ} {P : Set (ℝ × ℝ)}
variable (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ) (hSU0 : UniqueDiffOn ℝ (P \ centerLine)) (hDp : P ⊆ D)
  (hpast : ∀ p ∈ P, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ P)
  (hv : ∀ q ∈ P, 0 < partialV D r q)
include hΛ h hSU0 hDp hpast hv

/-- Graph node MG-W3V#bondi-forms (MASS-GAP L1107): a Bondi field that is the pull-back `G ∘ Φ⁻¹` of a field `G` continuous on `P \ Γ` is
continuous on the Bondi domain `Φ(P \ Γ)`. -/
lemma bondi_continuousOn_of_pull {F G : ℝ × ℝ → ℝ} (hG : ContinuousOn G (P \ centerLine))
    (hFG : ∀ p ∈ P \ centerLine, F (chartMap (uB D r) r p) = G p) :
    ContinuousOn F (bondiImage D r (P \ centerLine)) := by
  obtain ⟨-, -, hinj, hΨ, -⟩ := bondi_ctx hΛ h hSU0 hDp hpast hv
  have hmapsΨ : MapsTo (Function.invFunOn (chartMap (uB D r) r) (P \ centerLine))
      (bondiImage D r (P \ centerLine)) (P \ centerLine) :=
    (surjOn_image (chartMap (uB D r) r) (P \ centerLine)).mapsTo_invFunOn
  refine (hG.comp hΨ.continuousOn hmapsΨ).congr ?_
  rintro _ ⟨p, hp, rfl⟩
  simp only [Function.comp, left_inv hΛ h hSU0 hDp hpast hv hp, hFG p hp]

/-- Graph node MG-W3V#bondi-forms, first-order part
(intermediate): on `Φ(P \ Γ)`, `X = Q/∂_v r` (`Q = ∂_vφ`),
`∂_r X = ∂_vQ/(∂_v r)² - Q ∂_v² r/(∂_v r)³`, and `X`, `∂_r X`, `w`, `Y` are continuous. -/
theorem mgW3v_bondiForms_firstOrder :
    (∀ p ∈ P \ centerLine,
      bondiX D r φ (P \ centerLine) (chartMap (uB D r) r p) =
        partialV (P \ centerLine) φ p / partialV (P \ centerLine) r p ∧
      partialV (bondiImage D r (P \ centerLine)) (bondiX D r φ (P \ centerLine)) (chartMap (uB D r) r p) =
        partialV (P \ centerLine) (partialV (P \ centerLine) φ) p / partialV (P \ centerLine) r p ^ 2 -
          partialV (P \ centerLine) φ p * partialV (P \ centerLine) (partialV (P \ centerLine) r) p /
            partialV (P \ centerLine) r p ^ 3) ∧
    ContinuousOn (bondiX D r φ (P \ centerLine)) (bondiImage D r (P \ centerLine)) ∧
    ContinuousOn (partialV (bondiImage D r (P \ centerLine)) (bondiX D r φ (P \ centerLine))) (bondiImage D r (P \ centerLine)) ∧
    ContinuousOn (bondiW D r φ (P \ centerLine)) (bondiImage D r (P \ centerLine)) ∧
    ContinuousOn (bondiY D r φ (P \ centerLine)) (bondiImage D r (P \ centerLine)) := by
  obtain ⟨hSU, hs, hinj, hΨ, hcd, hcv, hAS⟩ := bondi_ctx hΛ h hSU0 hDp hpast hv
  set S := P \ centerLine with hS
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
  have hXG : EqOn (bondiX D r φ (P \ centerLine)) (bondiPullback D r (P \ centerLine) G) (bondiImage D r (P \ centerLine)) := by
    rintro _ ⟨p, hp, rfl⟩
    simp only [bondiPullback, left_inv hΛ h hSU0 hDp hpast hv hp, G]
    exact val_X hΛ h hSU0 hDp hpast hv hp
  have hdX : ∀ p ∈ S, partialV (bondiImage D r (P \ centerLine)) (bondiX D r φ (P \ centerLine)) (chartMap (uB D r) r p) =
      partialV S (partialV S φ) p / partialV S r p ^ 2 -
        partialV S φ p * partialV S (partialV S r) p / partialV S r p ^ 3 := by
    intro p hp
    have dG : DifferentiableWithinAt ℝ G S p := dwa_div (dn_dφv hs hp) (dn_dA hs hp) (hA0 p hp)
    rw [Calc.partialV_congr hXG (mem_image_of_mem _ hp), (pull_at hΛ h hSU0 hDp hpast hv hp dG).1,
      partialV_div' (hSU p hp) (hA0 p hp) (dn_dφv hs hp) (dn_dA hs hp)]
    have := hA0 p hp
    rw [← hS]
    field_simp
  refine ⟨fun p hp => ⟨val_X hΛ h hSU0 hDp hpast hv hp, hdX p hp⟩, ?_, ?_, ?_, ?_⟩
  · exact bondi_continuousOn_of_pull hΛ h hSU0 hDp hpast hv
      (hφ1.continuousOn.div hr1.continuousOn hA0) (fun p hp => val_X hΛ h hSU0 hDp hpast hv hp)
  · refine bondi_continuousOn_of_pull hΛ h hSU0 hDp hpast hv ?_ hdX
    exact (hφvv.div (hr1.continuousOn.pow 2) (fun p hp => pow_ne_zero 2 (hA0 p hp))).sub
      ((hφ1.continuousOn.mul hrvv).div (hr1.continuousOn.pow 3)
        (fun p hp => pow_ne_zero 3 (hA0 p hp)))
  · refine bondi_continuousOn_of_pull hΛ h hSU0 hDp hpast hv ?_ (fun p hp => val_W hΛ h hSU0 hDp hpast hv hp)
    exact (hφu.continuousOn.sub ((hru.continuousOn.div hr1.continuousOn hA0).mul
      hφ1.continuousOn)).div hcc (fun p hp => (hcd p hp).2.ne')
  · exact bondi_continuousOn_of_pull hΛ h hSU0 hDp hpast hv
      (hφu.continuousOn.div hcc (fun p hp => (hcd p hp).2.ne'))
      (fun p hp => val_Y hΛ h hSU0 hDp hpast hv hp)

/-- Graph node MG-W3V#bondi-forms (MASS-GAP L1108): Bondi radial partial of a pulled-back `C¹` double-null field `G`:
`∂_r (G ∘ Φ⁻¹) = (∂_v G/∂_v r) ∘ Φ⁻¹`, continuous on `Φ(P \ Γ)`. -/
lemma bondi_partialV_pull_continuousOn {G : ℝ × ℝ → ℝ}
    (hG : ContDiffOn ℝ 1 G (P \ centerLine)) :
    (∀ p ∈ P \ centerLine, partialV (bondiImage D r (P \ centerLine)) (bondiPullback D r (P \ centerLine) G)
      (chartMap (uB D r) r p) = partialV (P \ centerLine) G p / partialV (P \ centerLine) r p) ∧
    ContinuousOn (partialV (bondiImage D r (P \ centerLine)) (bondiPullback D r (P \ centerLine) G)) (bondiImage D r (P \ centerLine)) := by
  obtain ⟨hSU, hs, hinj, hΨ, hcd, hcv, hAS⟩ := bondi_ctx hΛ h hSU0 hDp hpast hv
  have hval : ∀ p ∈ P \ centerLine, partialV (bondiImage D r (P \ centerLine)) (bondiPullback D r (P \ centerLine) G)
      (chartMap (uB D r) r p) = partialV (P \ centerLine) G p / partialV (P \ centerLine) r p := fun p hp =>
    (pull_at hΛ h hSU0 hDp hpast hv hp ((hG p hp).differentiableWithinAt (by norm_num))).1
  refine ⟨hval, bondi_continuousOn_of_pull hΛ h hSU0 hDp hpast hv ?_ hval⟩
  obtain ⟨-, hr2, -⟩ := dn_c2 hs
  have hr1 : ContDiffOn ℝ 1 (partialV (P \ centerLine) r) (P \ centerLine) :=
    DoubleNull.contDiffOn_partialV (n := 1) hr2 hSU
  exact (DoubleNull.contDiffOn_partialV (n := 0) (by simpa using hG) hSU).continuousOn.div
    hr1.continuousOn (fun p hp => (hAS p hp).2.2.ne')

/-- Graph node MG-W3V#bondi-forms, intermediate:
`∂_r w = (∂_v r)⁻¹ ∂_v[(P - (∂_u r/∂_v r) Q)/u_B']` exists and is continuous on `Φ(P \ Γ)`. -/
theorem mgW3v_bondiForms_drW :
    ContinuousOn (partialV (bondiImage D r (P \ centerLine)) (bondiW D r φ (P \ centerLine))) (bondiImage D r (P \ centerLine)) := by
  obtain ⟨hSU, hs, hinj, hΨ, hcd, hcv, hAS⟩ := bondi_ctx hΛ h hSU0 hDp hpast hv
  set S := P \ centerLine with hS
  obtain ⟨hφ2, hr2, -⟩ := dn_c2 hs
  have hφ1 : ContDiffOn ℝ 1 (partialV S φ) S := DoubleNull.contDiffOn_partialV (n := 1) hφ2 hSU
  have hr1 : ContDiffOn ℝ 1 (partialV S r) S := DoubleNull.contDiffOn_partialV (n := 1) hr2 hSU
  have hφu : ContDiffOn ℝ 1 (partialU S φ) S := DoubleNull.contDiffOn_partialU (n := 1) hφ2 hSU
  have hru : ContDiffOn ℝ 1 (partialU S r) S := DoubleNull.contDiffOn_partialU (n := 1) hr2 hSU
  have hk : (1 : WithTop ℕ∞) ≤ k := by exact_mod_cast (show 1 ≤ k by have := hs.1; omega)
  have hc1 : ContDiffOn ℝ 1 (bondiC D r) S :=
    (bondiC_contDiffOn h hDp hpast).of_le hk
  set Gw : ℝ × ℝ → ℝ := fun p =>
    (partialU S φ p - partialU S r p / partialV S r p * partialV S φ p) / bondiC D r p
  have hGw : ContDiffOn ℝ 1 Gw S :=
    (hφu.sub ((hru.div hr1 (fun p hp => (hAS p hp).2.2.ne')).mul hφ1)).div hc1
      (fun p hp => (hcd p hp).2.ne')
  have hWG : EqOn (bondiW D r φ (P \ centerLine)) (bondiPullback D r (P \ centerLine) Gw) (bondiImage D r (P \ centerLine)) := by
    rintro _ ⟨p, hp, rfl⟩
    simp only [bondiPullback, left_inv hΛ h hSU0 hDp hpast hv hp, Gw]
    exact val_W hΛ h hSU0 hDp hpast hv hp
  have hc := (bondi_partialV_pull_continuousOn hΛ h hSU0 hDp hpast hv hGw).2
  refine hc.congr (fun q hq => ?_)
  exact Calc.partialV_congr hWG hq

/-- Graph node MG-W3V#bondi-forms (MASS-GAP L1107): a Bondi field that is the pull-back of a field `G` continuous on `T ⊆ Δ_p` is continuous
on `Φ(T)`. -/
lemma bondi_continuousOn_of_pull_sub {T : Set (ℝ × ℝ)} {F G : ℝ × ℝ → ℝ}
    (hTS : T ⊆ P \ centerLine) (hG : ContinuousOn G T)
    (hFG : ∀ p ∈ T, F (chartMap (uB D r) r p) = G p) :
    ContinuousOn F (chartMap (uB D r) r '' T) := by
  obtain ⟨-, -, hinj, hΨ, -⟩ := bondi_ctx hΛ h hSU0 hDp hpast hv
  have hΨc := hΨ.continuousOn.mono (image_mono hTS)
  have hmaps : MapsTo (Function.invFunOn (chartMap (uB D r) r) (P \ centerLine))
      (chartMap (uB D r) r '' T) T := by
    rintro _ ⟨p, hp, rfl⟩
    rw [left_inv hΛ h hSU0 hDp hpast hv (hTS hp)]
    exact hp
  refine (hG.comp hΨc hmaps).congr ?_
  rintro _ ⟨p, hp, rfl⟩
  simp only [Function.comp, left_inv hΛ h hSU0 hDp hpast hv (hTS hp), hFG p hp]


/-- Graph node MG-W3V#bondi-forms (MASS-GAP L1107–1124): differentiability
of a field transported through the general Bondi inverse. -/
lemma bondi_differentiableOn_of_pull {F G : ℝ × ℝ → ℝ}
    (hG : DifferentiableOn ℝ G (P \ centerLine))
    (hFG : ∀ p ∈ P \ centerLine, F (chartMap (uB D r) r p) = G p) :
    DifferentiableOn ℝ F (bondiImage D r (P \ centerLine)) := by
  obtain ⟨-, -, hinj, hΨ, -⟩ := bondi_ctx hΛ h hSU0 hDp hpast hv
  have hm : MapsTo (Function.invFunOn (chartMap (uB D r) r) (P \ centerLine))
      (bondiImage D r (P \ centerLine)) (P \ centerLine) :=
    (surjOn_image (chartMap (uB D r) r) (P \ centerLine)).mapsTo_invFunOn
  refine (hG.comp hΨ hm).congr ?_
  rintro _ ⟨p, hp, rfl⟩
  simp only [Function.comp, left_inv hΛ h hSU0 hDp hpast hv hp, hFG p hp]

/-- Graph node MG-W3V#bondi-forms (MASS-GAP L1107–1112): the scalar
pullback and its two first Bondi partials are differentiable within the image. -/
lemma bondiFirst_differentiable :
    DifferentiableOn ℝ (bondiPullback D r (P \ centerLine) φ) (bondiImage D r (P \ centerLine)) ∧
    DifferentiableOn ℝ (bondiX D r φ (P \ centerLine)) (bondiImage D r (P \ centerLine)) ∧
    DifferentiableOn ℝ (bondiW D r φ (P \ centerLine)) (bondiImage D r (P \ centerLine)) := by
  obtain ⟨hSU, hs, hinj, hΨ, hcd, hcv, hAS⟩ := bondi_ctx hΛ h hSU0 hDp hpast hv
  set S := P \ centerLine
  obtain ⟨hφ2, hr2, -⟩ := dn_c2 hs
  have hQ : ContDiffOn ℝ 1 (partialV S φ) S := DoubleNull.contDiffOn_partialV hφ2 hSU
  have hA : ContDiffOn ℝ 1 (partialV S r) S := DoubleNull.contDiffOn_partialV hr2 hSU
  have hU : ContDiffOn ℝ 1 (partialU S r) S := DoubleNull.contDiffOn_partialU hr2 hSU
  have hP : ContDiffOn ℝ 1 (partialU S φ) S := DoubleNull.contDiffOn_partialU hφ2 hSU
  have hc : ContDiffOn ℝ 1 (bondiC D r) S := (bondiC_contDiffOn h hDp hpast).of_le
    (by exact_mod_cast (show 1 ≤ k by have := hs.1; omega))
  have hA0 : ∀ p ∈ S, partialV S r p ≠ 0 := fun p hp => (hAS p hp).2.2.ne'
  have hc0 : ∀ p ∈ S, bondiC D r p ≠ 0 := fun p hp => (hcd p hp).2.ne'
  refine ⟨bondi_differentiableOn_of_pull hΛ h hSU0 hDp hpast hv (fun p hp => dn_dφ hs hp)
    (fun p hp => congrArg φ (hinj.leftInvOn_invFunOn hp)), ?_, ?_⟩
  · exact bondi_differentiableOn_of_pull hΛ h hSU0 hDp hpast hv
      ((hQ.div hA hA0).differentiableOn (by norm_num))
      (fun p hp => val_X hΛ h hSU0 hDp hpast hv hp)
  · exact bondi_differentiableOn_of_pull hΛ h hSU0 hDp hpast hv
      (((hP.sub ((hU.div hA hA0).mul hQ)).div hc hc0).differentiableOn (by norm_num))
      (fun p hp => val_W hΛ h hSU0 hDp hpast hv hp)

end W3v

end CriticalCollapse.BondiS210

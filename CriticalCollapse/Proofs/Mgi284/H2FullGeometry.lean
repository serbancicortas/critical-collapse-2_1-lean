module

public import CriticalCollapse.Proofs.Mgh2292.EnergyIdentity

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290 Mixed204

/-- Graph node `MG-H2#coeff-kappa`:
commutation of the two within-domain Bondi partials of a C² source function,
including the centre and the initial boundary of the full Bondi domain. -/
theorem mgH2_fullBondi_commute {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ F : ℝ × ℝ → ℝ} {a : ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ)
    (ha : 0 < a) (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q)
    (hF : ContDiffOn ℝ 2 F (deltaP a)) :
    let U := bondiImage D r a
    let FB := bondiPullback D r a F
    ∀ q ∈ U, partialU U (partialV U FB) q = partialV U (partialU U FB) q := by
  dsimp only
  let S := deltaP a
  let U := bondiImage D r a
  obtain ⟨hSU, hs, hinj, hΨ, hcd, hcv, hAS⟩ := bondi_ctx hΛ h ha hDp hv
  have hr2 : ContDiffOn ℝ 2 r S := (dn_c2 hs).2.1
  have hA1 := DoubleNull.contDiffOn_partialV (n := 1) hr2 hSU
  have hV1 := DoubleNull.contDiffOn_partialU (n := 1) hr2 hSU
  have hFu1 := DoubleNull.contDiffOn_partialU (n := 1) hF hSU
  have hFv1 := DoubleNull.contDiffOn_partialV (n := 1) hF hSU
  have hcd1 := (uB_integrand_contDiffOn h hDp).of_le
    (show (1 : WithTop ℕ∞) ≤ k by exact_mod_cast (show 1 ≤ k by have := hs.1; omega))
  have hc1 : ContDiffOn ℝ 1 (bondiC D r) S := hcd1.comp contDiffOn_fst
    (fun q hq => fst_mem_Ico hq)
  have hA0 : ∀ p ∈ S, partialV S r p ≠ 0 := fun p hp => (hAS p hp).2.2.ne'
  have hc0 : ∀ p ∈ S, bondiC D r p ≠ 0 := fun p hp => (hcd p hp).2.ne'
  let MF : ℝ × ℝ → ℝ := fun p => partialV S F p / partialV S r p
  let LF : ℝ × ℝ → ℝ := fun p =>
    (partialU S F p - partialU S r p / partialV S r p * partialV S F p) / bondiC D r p
  have hM1 : ContDiffOn ℝ 1 MF S := hFv1.div hA1 hA0
  have hL1 : ContDiffOn ℝ 1 LF S :=
    (hFu1.sub ((hV1.div hA1 hA0).mul hFv1)).div hc1 hc0
  have eM : EqOn (partialV U (bondiPullback D r a F)) (bondiPullback D r a MF) U := by
    rintro _ ⟨p, hp, rfl⟩
    rw [(pull_at hΛ h ha hDp hv hp (hF.differentiableOn (by norm_num) p hp)).1]
    change _ = MF (Function.invFunOn (chartMap (uB D r) r) (deltaP a) (chartMap (uB D r) r p))
    rw [left_inv hΛ h ha hDp hv hp]
  have eL : EqOn (partialU U (bondiPullback D r a F)) (bondiPullback D r a LF) U := by
    rintro _ ⟨p, hp, rfl⟩
    rw [(pull_at hΛ h ha hDp hv hp (hF.differentiableOn (by norm_num) p hp)).2]
    change _ = LF (Function.invFunOn (chartMap (uB D r) r) (deltaP a) (chartMap (uB D r) r p))
    rw [left_inv hΛ h ha hDp hv hp]
  rintro _ ⟨p, hp, rfl⟩
  have hm : chartMap (uB D r) r p ∈ U := mem_image_of_mem _ hp
  rw [Calc.partialU_congr eM hm, Calc.partialV_congr eL hm,
    (pull_at hΛ h ha hDp hv hp (hM1.differentiableOn (by norm_num) p hp)).2,
    (pull_at hΛ h ha hDp hv hp (hL1.differentiableOn (by norm_num) p hp)).1]
  have hpi := deltaP_closure_interior ha hp
  exact bondiFields_commute (hSU p hp)
    (hFu1.differentiableOn (by norm_num) p hp)
    (hFv1.differentiableOn (by norm_num) p hp)
    (hA1.differentiableOn (by norm_num) p hp)
    (hV1.differentiableOn (by norm_num) p hp)
    (hc1.differentiableOn (by norm_num) p hp) (hA0 p hp) (hc0 p hp) (hcv p hp).2
    (DoubleNull.partialU_partialV_comm hF hSU hp hpi)
    (DoubleNull.partialU_partialV_comm hr2 hSU hp hpi)

/-- Graph node `MG-H2#coeff-kappa`:
the source gamma field is C² on the full centre-inclusive double-null triangle. -/
theorem mgH2_gamma_source_C2 {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (ha : 0 < a) (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) :
    ContDiffOn ℝ 2 (bondiGammaB D Ω r) (deltaP a) := by
  have hs := hd.2.2.2.2.2.1
  have hk2 : (2 : WithTop ℕ∞) ≤ k := by exact_mod_cast hs.1
  have hr3 : ContDiffOn ℝ 3 r D := hs.2.2.2.1.of_le
    (by exact_mod_cast (show 3 ≤ k + 1 by have := hs.1; omega))
  have hAD := (DoubleNull.contDiffOn_partialV (n := 2) hr3 hs.2.1).mono hDp
  have hΩ : ContDiffOn ℝ 2 Ω (deltaP a) := (hs.2.2.1.of_le hk2).mono hDp
  have hcd := (uB_integrand_contDiffOn hd hDp).of_le hk2
  have hc2 : ContDiffOn ℝ 2 (bondiC D r) (deltaP a) := hcd.comp contDiffOn_fst
    (fun q hq => fst_mem_Ico hq)
  obtain ⟨_,_,_,_,hcd0,_,_⟩ := bondi_ctx hΛ hd ha hDp hv
  exact hΩ.div (hc2.mul hAD) (fun q hq => mul_ne_zero (hcd0 q hq).2.ne' (hv q hq).ne')

/-- Graph node `MG-H2#coeff-kappa`:
gamma is C² within the full Bondi domain, including the centre. -/
theorem mgH2_full_gamma_C2 {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (ha : 0 < a) (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) :
    ContDiffOn ℝ 2 (bondiGam D Ω r a) (bondiImage D r a) := by
  exact Mgh2292.bondiPullback_contDiffOn_full hΛ hd ha hDp hv
    (n := 2) (Nat.le_trans hd.2.2.2.2.2.1.1 (Nat.le_succ k)) (mgH2_gamma_source_C2 hΛ hd ha hDp hv)

end CriticalCollapse.Mgi284

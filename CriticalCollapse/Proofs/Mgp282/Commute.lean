module

public import CriticalCollapse.Proofs.Mgp282.Geometry

@[expose] public section
namespace CriticalCollapse.Mgp282
open Set Mg155 Cont180 BondiS210 Mixed204

/-- Graph node MG-PSI-REG#stepB (MASS-GAP L590–597): the two Bondi
partials of a pulled-back C² function commute, including boundary points.
The proof uses accumulation by the interior of the source past set. -/
lemma bondi_partials_commute {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D P : Set (ℝ × ℝ)} {Ω2 r φ F : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ)
    (hP : P ⊆ D)
    (hpast : ∀ p ∈ P, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ P)
    (hv : ∀ q ∈ P, 0 < partialV D r q) (hSU : UniqueDiffOn ℝ (P \ centerLine))
    (hF : ContDiffOn ℝ 2 F (P \ centerLine)) :
    let U := bondiImage D r (P \ centerLine)
    let FB := bondiPullback D r (P \ centerLine) F
    ∀ q ∈ U, partialU U (partialV U FB) q = partialV U (partialU U FB) q := by
  dsimp only
  let S := P \ centerLine
  let U := bondiImage D r S
  obtain ⟨_, hs, hinj, hΨ, hcd, hcv, hAS⟩ := bondi_ctx hΛ h hSU hP hpast hv
  have hr2 : ContDiffOn ℝ 2 r S := (dn_c2 hs).2.1
  have hA1 := DoubleNull.contDiffOn_partialV (n := 1) hr2 hSU
  have hV1 := DoubleNull.contDiffOn_partialU (n := 1) hr2 hSU
  have hFu1 := DoubleNull.contDiffOn_partialU (n := 1) hF hSU
  have hFv1 := DoubleNull.contDiffOn_partialV (n := 1) hF hSU
  have hc1 : ContDiffOn ℝ 1 (bondiC D r) S := (bondiC_contDiffOn h hP hpast).of_le
    (by exact_mod_cast (show 1 ≤ k by have := hs.1; omega))
  have hA0 : ∀ p ∈ S, partialV S r p ≠ 0 := fun p hp => (hAS p hp).2.2.ne'
  have hc0 : ∀ p ∈ S, bondiC D r p ≠ 0 := fun p hp => (hcd p hp).2.ne'
  let MF : ℝ × ℝ → ℝ := fun p => partialV S F p / partialV S r p
  let LF : ℝ × ℝ → ℝ := fun p =>
    (partialU S F p - partialU S r p / partialV S r p * partialV S F p) / bondiC D r p
  have hM1 : ContDiffOn ℝ 1 MF S := hFv1.div hA1 hA0
  have hL1 : ContDiffOn ℝ 1 LF S :=
    (hFu1.sub ((hV1.div hA1 hA0).mul hFv1)).div hc1 hc0
  have eM : EqOn (partialV U (bondiPullback D r S F)) (bondiPullback D r S MF) U := by
    rintro _ ⟨p, hp, rfl⟩
    rw [(pull_at hΛ h hSU hP hpast hv hp (hF.differentiableOn (by norm_num) p hp)).1]
    change _ = MF (Function.invFunOn (chartMap (uB D r) r) (P \ centerLine) (chartMap (uB D r) r p))
    rw [left_inv hΛ h hSU hP hpast hv hp]
  have eL : EqOn (partialU U (bondiPullback D r S F)) (bondiPullback D r S LF) U := by
    rintro _ ⟨p, hp, rfl⟩
    rw [(pull_at hΛ h hSU hP hpast hv hp (hF.differentiableOn (by norm_num) p hp)).2]
    change _ = LF (Function.invFunOn (chartMap (uB D r) r) (P \ centerLine) (chartMap (uB D r) r p))
    rw [left_inv hΛ h hSU hP hpast hv hp]
  rintro _ ⟨p, hp, rfl⟩
  have hm : chartMap (uB D r) r p ∈ U := mem_image_of_mem _ hp
  rw [Calc.partialU_congr eM hm, Calc.partialV_congr eL hm,
    (pull_at hΛ h hSU hP hpast hv hp (hM1.differentiableOn (by norm_num) p hp)).2,
    (pull_at hΛ h hSU hP hpast hv hp (hL1.differentiableOn (by norm_num) p hp)).1]
  have hpi := pastSet_subset_closure_interior (hP.trans h.2.1) hpast hSU hp
  exact bondiFields_commute (hSU p hp)
    (hFu1.differentiableOn (by norm_num) p hp)
    (hFv1.differentiableOn (by norm_num) p hp)
    (hA1.differentiableOn (by norm_num) p hp)
    (hV1.differentiableOn (by norm_num) p hp)
    (hc1.differentiableOn (by norm_num) p hp) (hA0 p hp) (hc0 p hp) (hcv p hp).2
    (DoubleNull.partialU_partialV_comm hF hSU hp hpi)
    (DoubleNull.partialU_partialV_comm hr2 hSU hp hpi)

end CriticalCollapse.Mgp282

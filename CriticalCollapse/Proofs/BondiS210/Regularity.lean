module

public import CriticalCollapse.Proofs.BondiS210.First

@[expose] public section

namespace CriticalCollapse.BondiS210

open Set Mg155 Cont180

section Regularity

variable {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D P : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
variable (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ)
  (hSU0 : UniqueDiffOn ℝ (P \ centerLine)) (hP : P ⊆ D)
  (hpast : ∀ p ∈ P, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ P)
  (hv : ∀ q ∈ P, 0 < partialV D r q)
include hΛ h hSU0 hP hpast hv

/-- Graph node MG-W3V#bondi-forms (MASS-GAP L1107): the Bondi
image has unique within-domain derivatives, since the chart differential is onto. -/
lemma bondiImage_uniqueDiffOn : UniqueDiffOn ℝ (bondiImage D r (P \ centerLine)) := by
  obtain ⟨hSU, hs, hinj, hΨ, hcd, hcv, hAS⟩ := bondi_ctx hΛ h hSU0 hP hpast hv
  let S := P \ centerLine
  let A := fun p => ((bondiC D r p) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderivWithin ℝ r S p)
  have hmaps : MapsTo Prod.fst S {s : ℝ | (s, s) ∈ P} :=
    fun q hq => diagonal_mem h hP hpast hq.1
  have hd : ∀ p ∈ S, HasFDerivWithinAt (chartMap (uB D r) r) (A p) S p := fun p hp =>
    ((hcd p hp).1.comp_hasFDerivWithinAt p
      (hasFDerivWithinAt_fst (𝕜 := ℝ) (p := p) (s := S)) hmaps).prodMk (dn_dr hs hp).hasFDerivWithinAt
  apply hSU.image hd
  intro p hp
  apply Function.Surjective.denseRange
  rintro ⟨x, y⟩
  refine ⟨(x / bondiC D r p,
    (y - partialU S r p * (x / bondiC D r p)) / partialV S r p), ?_⟩
  have hc0 := (hcd p hp).2.ne'
  have hA0 : partialV S r p ≠ 0 := (hAS p hp).2.2.ne'
  apply Prod.ext
  · change bondiC D r p * (x / bondiC D r p) = x
    field_simp
  · change fderivWithin ℝ r S p
      (x / bondiC D r p, (y - partialU S r p * (x / bondiC D r p)) / partialV S r p) = y
    rw [Calc.clm_prod_decomp (fderivWithin ℝ r S p)]
    change partialU S r p * (x / bondiC D r p) +
      partialV S r p * ((y - partialU S r p * (x / bondiC D r p)) / partialV S r p) = y
    field_simp
    ring

omit hSU0 in

/-- Graph node MG-W3V#bondi-forms (MASS-GAP L1107): composition with the
Bondi inverse preserves the available within-domain C^n regularity. -/
lemma bondiPullback_contDiffOn {n : ℕ} {G : ℝ × ℝ → ℝ} (hn : n ≤ k + 1)
    (hG : ContDiffOn ℝ n G (P \ centerLine)) :
    ContDiffOn ℝ n (bondiPullback D r (P \ centerLine) G) (bondiImage D r (P \ centerLine)) := by
  obtain ⟨-, -, hInv⟩ := (BondiGauge160.mgBondiGaugeOnPositivePastSet hΛ h hP hpast hv).2
  exact hG.comp (hInv.of_le (by exact_mod_cast hn))
    (surjOn_image (chartMap (uB D r) r) (P \ centerLine)).mapsTo_invFunOn

/-- Graph node MG-W3V#bondi-forms (MASS-GAP L1126): gamma-bar and its
first Bondi u derivative are differentiable within the Bondi image. -/
lemma bondiGamBar_differentiable :
    DifferentiableOn ℝ (bondiGamBar D r (P \ centerLine)) (bondiImage D r (P \ centerLine)) ∧
    DifferentiableOn ℝ (partialU (bondiImage D r (P \ centerLine))
      (bondiGamBar D r (P \ centerLine))) (bondiImage D r (P \ centerLine)) := by
  obtain ⟨hSU, hs, hinj, hΨ, hcd, hcv, hAS⟩ := bondi_ctx hΛ h hSU0 hP hpast hv
  have hsD := h.2.2.2.2.2.1
  have hk2 : (2 : WithTop ℕ∞) ≤ k := by exact_mod_cast hsD.1
  have hr3 : ContDiffOn ℝ 3 r D := hsD.2.2.2.1.of_le
    (by exact_mod_cast (show 3 ≤ k + 1 by have := hsD.1; omega))
  have hUD := (DoubleNull.contDiffOn_partialU (n := 2) hr3 hsD.2.1).mono
    (show P \ centerLine ⊆ D from fun q hq => hP hq.1)
  have hc2 : ContDiffOn ℝ 2 (bondiC D r) (P \ centerLine) :=
    (bondiC_contDiffOn h hP hpast).of_le hk2
  have hγb : ContDiffOn ℝ 2 (bondiGammabarB D r) (P \ centerLine) :=
    (contDiffOn_const.mul hUD).div hc2 (fun q hq => (hcd q hq).2.ne')
  have hB : ContDiffOn ℝ 2 (bondiGamBar D r (P \ centerLine)) (bondiImage D r (P \ centerLine)) :=
    bondiPullback_contDiffOn (n := 2) hΛ h hP hpast hv (by have := hsD.1; omega) hγb
  exact ⟨hB.differentiableOn (by norm_num),
    (DoubleNull.contDiffOn_partialU (n := 1) hB
      (bondiImage_uniqueDiffOn hΛ h hSU0 hP hpast hv)).differentiableOn (by norm_num)⟩

end Regularity

end CriticalCollapse.BondiS210

module

public import CriticalCollapse.Proofs.BondiS210.Carriers

@[expose] public section

namespace CriticalCollapse.BondiS210

open Set Mg155 Cont180

section Context

variable {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D P : Set (ℝ × ℝ)}
  {Ω2 r φ : ℝ × ℝ → ℝ}

/-- Graph node MG-W3V#bondi-forms (MASS-GAP L1107): pastness supplies the
centre point below every point of the positive past set. -/
lemma diagonal_mem (h : IsDevelopment k Λ R φd D Ω2 r φ) (hDp : P ⊆ D)
    (hpast : ∀ p ∈ P, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ P)
    {p : ℝ × ℝ} (hp : p ∈ P) : (p.1, p.1) ∈ P := by
  have ht := h.2.1 (hDp hp)
  exact hpast p hp (p.1, p.1) ⟨ht.1, le_rfl, ht.2.1.trans ht.2.2⟩ le_rfl ht.2.1

/-- Graph node MG-W3V#bondi-forms (MASS-GAP L1107): `u_B'` is C^k on
the off-centre positive past set, by restriction of its diagonal integrand. -/
lemma bondiC_contDiffOn (h : IsDevelopment k Λ R φd D Ω2 r φ) (hDp : P ⊆ D)
    (hpast : ∀ p ∈ P, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ P) :
    ContDiffOn ℝ k (bondiC D r) (P \ centerLine) := by
  have hc := BondiGauge160.uB_integrand_contDiffOn h
    (I := {s : ℝ | (s, s) ∈ P}) (fun s hs => hDp hs)
  exact hc.comp contDiffOn_fst (fun q hq => diagonal_mem h hDp hpast hq.1)

/-- Graph node MG-W3V#bondi-forms (MASS-GAP L1107): general-domain
chart context, with derivatives within `P \ Γ` and its image. -/
theorem bondi_ctx (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ)
    (hSU0 : UniqueDiffOn ℝ (P \ centerLine)) (hDp : P ⊆ D)
    (hpast : ∀ p ∈ P, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ P)
    (hv : ∀ q ∈ P, 0 < partialV D r q) :
    UniqueDiffOn ℝ (P \ centerLine) ∧
    IsDoubleNullSolution k Λ (P \ centerLine) Ω2 r φ ∧
    InjOn (chartMap (uB D r) r) (P \ centerLine) ∧
    DifferentiableOn ℝ (Function.invFunOn (chartMap (uB D r) r) (P \ centerLine))
      (chartMap (uB D r) r '' (P \ centerLine)) ∧
    (∀ p ∈ P \ centerLine, HasDerivWithinAt (uB D r) (bondiC D r p)
      {s : ℝ | (s, s) ∈ P} p.1 ∧ 0 < bondiC D r p) ∧
    (∀ p ∈ P \ centerLine, DifferentiableWithinAt ℝ (bondiC D r) (P \ centerLine) p ∧
      partialV (P \ centerLine) (bondiC D r) p = 0) ∧
    (∀ p ∈ P \ centerLine, partialV (P \ centerLine) r p = partialV D r p ∧
      partialU (P \ centerLine) r p = partialU D r p ∧ 0 < partialV (P \ centerLine) r p) := by
  have hSD : P \ centerLine ⊆ D := fun q hq => hDp hq.1
  have hsD := h.2.2.2.2.2.1
  have hs := Model2.isDoubleNullSolution_mono hsD hSD hSU0
  obtain ⟨hcd, hbij, hsm, hinv⟩ := BondiGauge160.mgBondiGaugeOnPositivePastSet hΛ h hDp hpast hv
  have hk : (k : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (show k ≠ 0 by have := hsD.1; omega)
  have hc0d := (BondiGauge160.uB_integrand_contDiffOn h
    (I := {s : ℝ | (s, s) ∈ P}) (fun s hs => hDp hs)).differentiableOn hk
  have hmaps : MapsTo Prod.fst (P \ centerLine) {s : ℝ | (s, s) ∈ P} :=
    fun q hq => diagonal_mem h hDp hpast hq.1
  have hdr : ∀ p ∈ P \ centerLine, DifferentiableWithinAt ℝ r D p := fun p hp =>
    dn_dr hsD (hSD hp)
  refine ⟨hSU0, hs, hbij.injOn, hinv.differentiableOn (by exact_mod_cast
    (show k + 1 ≠ 0 by omega)), ?_, ?_, ?_⟩
  · intro p hp
    have hu := hcd p.1 (hmaps hp)
    exact ⟨hu.1, hu.2.1⟩
  · intro p hp
    have hd : DifferentiableWithinAt ℝ (bondiC D r) (P \ centerLine) p :=
      (hc0d p.1 (hmaps hp)).comp p differentiableWithinAt_fst hmaps
    exact ⟨hd, (DoubleNull.partialU_comp_fst (hSU0 p hp) hmaps
      (hc0d p.1 (hmaps hp)).hasDerivWithinAt).2⟩
  · intro p hp
    have e := Model2.partialV_subset hSD hSU0 hp (hdr p hp)
    exact ⟨e, Model2.partialU_subset hSD hSU0 hp (hdr p hp), by rw [e]; exact hv p hp.1⟩

end Context

end CriticalCollapse.BondiS210

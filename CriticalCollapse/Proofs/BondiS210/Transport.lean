module

public import CriticalCollapse.Proofs.BondiS210.Context

@[expose] public section

namespace CriticalCollapse.BondiS210

open Set Mg155 Cont180

section Transport

variable {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D P : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
variable (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ) (hSU0 : UniqueDiffOn ℝ (P \ centerLine)) (hDp : P ⊆ D)
  (hpast : ∀ p ∈ P, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ P)
  (hv : ∀ q ∈ P, 0 < partialV D r q)
include hΛ h hSU0 hDp hpast hv

/-- Graph node MG-W3V#bondi-forms (MASS-GAP L1107–1126): general-domain pullback helper. -/
lemma pull_at {G : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : p ∈ P \ centerLine)
    (hG : DifferentiableWithinAt ℝ G (P \ centerLine) p) :
    partialV (bondiImage D r (P \ centerLine)) (bondiPullback D r (P \ centerLine) G) (chartMap (uB D r) r p) =
      partialV (P \ centerLine) G p / partialV (P \ centerLine) r p ∧
    partialU (bondiImage D r (P \ centerLine)) (bondiPullback D r (P \ centerLine) G) (chartMap (uB D r) r p) =
      (partialU (P \ centerLine) G p - partialU (P \ centerLine) r p / partialV (P \ centerLine) r p *
        partialV (P \ centerLine) G p) / bondiC D r p := by
  obtain ⟨hSU, hs, hinj, hΨ, hcd, hcv, hAS⟩ := bondi_ctx hΛ h hSU0 hDp hpast hv
  exact pull_partials hSU hinj hΨ hp (fun q hq => diagonal_mem h hDp hpast hq.1) (hcd p hp).1 (dn_dr hs hp) hG
    (hAS p hp).2.2.ne' (hcd p hp).2.ne'

/-- Graph node MG-W3V#bondi-forms (MASS-GAP L1107–1126): general-domain pullback helper. -/
lemma left_inv {p : ℝ × ℝ} (hp : p ∈ P \ centerLine) :
    Function.invFunOn (chartMap (uB D r) r) (P \ centerLine) (chartMap (uB D r) r p) = p := by
  obtain ⟨-, -, hinj, -⟩ := bondi_ctx hΛ h hSU0 hDp hpast hv
  exact hinj.leftInvOn_invFunOn hp

/-- Graph node MG-W3V#bondi-forms (MASS-GAP L1107–1126): general-domain pullback helper. -/
lemma val_gam {p : ℝ × ℝ} (hp : p ∈ P \ centerLine) :
    bondiGam D Ω2 r (P \ centerLine) (chartMap (uB D r) r p) =
      Ω2 p / (bondiC D r p * partialV (P \ centerLine) r p) := by
  obtain ⟨-, -, -, -, -, -, hAS⟩ := bondi_ctx hΛ h hSU0 hDp hpast hv
  simp only [bondiGam, bondiPullback, left_inv hΛ h hSU0 hDp hpast hv hp, bondiGammaB, bondiC,
    (hAS p hp).1]

/-- Graph node MG-W3V#bondi-forms (MASS-GAP L1107–1126): general-domain pullback helper. -/
lemma val_gb {p : ℝ × ℝ} (hp : p ∈ P \ centerLine) :
    bondiGamBar D r (P \ centerLine) (chartMap (uB D r) r p) =
      -2 * partialU (P \ centerLine) r p / bondiC D r p := by
  obtain ⟨-, -, -, -, -, -, hAS⟩ := bondi_ctx hΛ h hSU0 hDp hpast hv
  simp only [bondiGamBar, bondiPullback, left_inv hΛ h hSU0 hDp hpast hv hp, bondiGammabarB, bondiC,
    (hAS p hp).2.1]

/-- Graph node MG-W3V#bondi-forms (MASS-GAP L1107–1126): general-domain pullback helper. -/
lemma gamD {p : ℝ × ℝ} (hp : p ∈ P \ centerLine) :
    bondiGammaB D Ω2 r p = Ω2 p / (bondiC D r p * partialV (P \ centerLine) r p) := by
  obtain ⟨-, -, -, -, -, -, hAS⟩ := bondi_ctx hΛ h hSU0 hDp hpast hv
  simp only [bondiGammaB, bondiC, (hAS p hp).1]

/-- Graph node MG-W3V#bondi-forms (MASS-GAP L1107–1126): general-domain pullback helper. -/
lemma gbD {p : ℝ × ℝ} (hp : p ∈ P \ centerLine) :
    bondiGammabarB D r p = -2 * partialU (P \ centerLine) r p / bondiC D r p := by
  obtain ⟨-, -, -, -, -, -, hAS⟩ := bondi_ctx hΛ h hSU0 hDp hpast hv
  simp only [bondiGammabarB, bondiC, (hAS p hp).2.1]

/-- Graph node MG-W3V#bondi-forms (MASS-GAP L1107–1126): general-domain pullback helper. -/
lemma val_X {p : ℝ × ℝ} (hp : p ∈ P \ centerLine) :
    bondiX D r φ (P \ centerLine) (chartMap (uB D r) r p) =
      partialV (P \ centerLine) φ p / partialV (P \ centerLine) r p := by
  obtain ⟨-, hs, -⟩ := bondi_ctx hΛ h hSU0 hDp hpast hv
  exact (pull_at hΛ h hSU0 hDp hpast hv hp (dn_dφ hs hp)).1

/-- Graph node MG-W3V#bondi-forms (MASS-GAP L1107–1126): general-domain pullback helper. -/
lemma val_W {p : ℝ × ℝ} (hp : p ∈ P \ centerLine) :
    bondiW D r φ (P \ centerLine) (chartMap (uB D r) r p) =
      (partialU (P \ centerLine) φ p - partialU (P \ centerLine) r p / partialV (P \ centerLine) r p *
        partialV (P \ centerLine) φ p) / bondiC D r p := by
  obtain ⟨-, hs, -⟩ := bondi_ctx hΛ h hSU0 hDp hpast hv
  exact (pull_at hΛ h hSU0 hDp hpast hv hp (dn_dφ hs hp)).2

/-- Graph node MG-W3V#bondi-forms (MASS-GAP L1107–1126): general-domain pullback helper. -/
lemma val_Y {p : ℝ × ℝ} (hp : p ∈ P \ centerLine) :
    bondiY D r φ (P \ centerLine) (chartMap (uB D r) r p) =
      partialU (P \ centerLine) φ p / bondiC D r p := by
  obtain ⟨-, hs, hinj, hΨ, hcd, hcv, hAS⟩ := bondi_ctx hΛ h hSU0 hDp hpast hv
  have hA := (hAS p hp).2.2.ne'
  have hc := (hcd p hp).2.ne'
  unfold bondiY
  rw [val_W hΛ h hSU0 hDp hpast hv hp, val_gb hΛ h hSU0 hDp hpast hv hp, val_X hΛ h hSU0 hDp hpast hv hp]
  field_simp
  ring

end Transport

end CriticalCollapse.BondiS210

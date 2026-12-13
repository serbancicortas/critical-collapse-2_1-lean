module

public import CriticalCollapse.Proofs.Mgp282.Carriers

@[expose] public section
namespace CriticalCollapse.Mgp282
open Set Mg155 Cont180 BondiS210

/-- Graph node MG-PSI-REG#stepA (MASS-GAP L579): gamma and gamma-bar
are C² within the Bondi domain; this uses only C² geometry of the development. -/
theorem mgPsiRegStepA_geometry {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D P : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ) (hP : P ⊆ D)
    (hpast : ∀ p ∈ P, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ P)
    (hv : ∀ q ∈ P, 0 < partialV D r q) (hSU : UniqueDiffOn ℝ (P \ centerLine)) :
    ContDiffOn ℝ 2 (bondiGamBar D r (P \ centerLine)) (bondiImage D r (P \ centerLine)) ∧
    ContDiffOn ℝ 2 (bondiGam D Ω2 r (P \ centerLine)) (bondiImage D r (P \ centerLine)) := by
  refine ⟨Mgw281.mgW3vGammaBarC2 hΛ h hP hpast hv hSU, ?_⟩
  obtain ⟨_, _, _, _, hcd, _, _⟩ := bondi_ctx hΛ h hSU hP hpast hv
  have hs := h.2.2.2.2.2.1
  have hk2 : (2 : WithTop ℕ∞) ≤ k := by exact_mod_cast hs.1
  have hr3 : ContDiffOn ℝ 3 r D := hs.2.2.2.1.of_le
    (by exact_mod_cast (show 3 ≤ k + 1 by have := hs.1; omega))
  have hAD := (DoubleNull.contDiffOn_partialV (n := 2) hr3 hs.2.1).mono
    (show P \ centerLine ⊆ D from fun q hq => hP hq.1)
  have hΩ : ContDiffOn ℝ 2 Ω2 (P \ centerLine) :=
    (hs.2.2.1.of_le hk2).mono (fun q hq => hP hq.1)
  have hc2 : ContDiffOn ℝ 2 (bondiC D r) (P \ centerLine) :=
    (bondiC_contDiffOn h hP hpast).of_le hk2
  have hg : ContDiffOn ℝ 2 (bondiGammaB D Ω2 r) (P \ centerLine) :=
    hΩ.div (hc2.mul hAD) (fun q hq => mul_ne_zero (hcd q hq).2.ne' (hv q hq.1).ne')
  exact bondiPullback_contDiffOn (n := 2) hΛ h hP hpast hv
    (by have := hs.1; omega) hg

end CriticalCollapse.Mgp282

namespace CriticalCollapse.Mgp282
open Set Mg155 Cont180 BondiS210

/-- Graph node MG-PSI-REG#stepA (MASS-GAP L579–580): the source
geometric field gamma-bar is C² before pullback to Bondi coordinates. -/
lemma gammaBarSourceC2 {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D P : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ) (hP : P ⊆ D)
    (hpast : ∀ p ∈ P, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ P)
    (hv : ∀ q ∈ P, 0 < partialV D r q) (hSU : UniqueDiffOn ℝ (P \ centerLine)) :
    ContDiffOn ℝ 2 (bondiGammabarB D r) (P \ centerLine) := by
  obtain ⟨_, _, _, _, hcd, _, _⟩ := bondi_ctx hΛ h hSU hP hpast hv
  have hs := h.2.2.2.2.2.1
  have hk2 : (2 : WithTop ℕ∞) ≤ k := by exact_mod_cast hs.1
  have hr3 : ContDiffOn ℝ 3 r D := hs.2.2.2.1.of_le
    (by exact_mod_cast (show 3 ≤ k + 1 by have := hs.1; omega))
  have hUD := (DoubleNull.contDiffOn_partialU (n := 2) hr3 hs.2.1).mono
    (show P \ centerLine ⊆ D from fun q hq => hP hq.1)
  have hc2 : ContDiffOn ℝ 2 (bondiC D r) (P \ centerLine) :=
    (bondiC_contDiffOn h hP hpast).of_le hk2
  exact (contDiffOn_const.mul hUD).div hc2 (fun q hq => (hcd q hq).2.ne')

end CriticalCollapse.Mgp282

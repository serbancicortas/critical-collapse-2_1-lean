module

public import CriticalCollapse.Proofs.Mg155.Gauge

@[expose] public section

namespace CriticalCollapse.Mg155

open Set Filter Topology

/-- The differential of `(u,v) ↦ (u_B(u), r(u,v))`: `(du,dv) ↦ (c du, A du + B dv)`. -/
noncomputable def gaugeDiffEquiv (c A B : ℝ) (hc : c ≠ 0) (hB : B ≠ 0) :
    (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  ContinuousLinearEquiv.equivOfInverse
    ((c • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (A • ContinuousLinearMap.fst ℝ ℝ ℝ + B • ContinuousLinearMap.snd ℝ ℝ ℝ))
    ((c⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (B⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ - (A / (c * B)) • ContinuousLinearMap.fst ℝ ℝ ℝ))
    (by
      intro p
      apply Prod.ext
      · simp; field_simp
      · simp; field_simp; ring)
    (by
      intro p
      apply Prod.ext
      · simp; field_simp
      · simp; field_simp; ring)

section
variable {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}

/-- Continuity of the integrand of `u_B` on `[0,a)`, given `Δ_p ⊆ D`. -/
lemma uB_integrand_continuousOn (h : IsDevelopment k Λ R φd D Ω2 r φ) {a : ℝ}
    (hDp : deltaP a ⊆ D) :
    ContinuousOn (fun s => 2 * partialV D r (s, s)) (Ico 0 a) := by
  have hsol := h.2.2.2.2.2.1
  have hr2 : ContDiffOn ℝ 2 r D := hsol.2.2.2.1.of_le (by
    have hk := hsol.1; norm_cast; omega)
  have hdv : ContinuousOn (partialV D r) D :=
    (DoubleNull.contDiffOn_partialV (n := 1) hr2 hsol.2.1).continuousOn
  exact continuousOn_const.mul (hdv.comp (continuous_id.prodMk continuous_id).continuousOn
    (fun s hs => hDp (diag_mem_deltaP hs)))

lemma uB_integrand_contDiffOn (h : IsDevelopment k Λ R φd D Ω2 r φ) {a : ℝ}
    (hDp : deltaP a ⊆ D) :
    ContDiffOn ℝ k (fun s => 2 * partialV D r (s, s)) (Ico 0 a) := by
  have hsol := h.2.2.2.2.2.1
  have hr : ContDiffOn ℝ ((k : ℕ∞) + 1 : ℕ∞) r D := by
    have := hsol.2.2.2.1
    exact_mod_cast this
  have hdv : ContDiffOn ℝ (k : ℕ∞) (partialV D r) D :=
    DoubleNull.contDiffOn_partialV (n := (k : ℕ∞)) hr hsol.2.1
  have hdv' : ContDiffOn ℝ k (partialV D r) D := by exact_mod_cast hdv
  exact contDiffOn_const.mul (hdv'.comp (contDiffOn_id.prodMk contDiffOn_id)
    (fun s hs => hDp (diag_mem_deltaP hs)))

end

end CriticalCollapse.Mg155

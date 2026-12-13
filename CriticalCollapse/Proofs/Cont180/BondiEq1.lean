module

public import CriticalCollapse.Proofs.Cont180.BondiCtx

@[expose] public section

namespace CriticalCollapse.Cont180

open Set Mg155

section Ctx

variable {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ} {a : ℝ}

lemma deltaP_closure_interior (ha : 0 < a) {p : ℝ × ℝ} (hp : p ∈ deltaP a) :
    p ∈ closure (interior (deltaP a)) := by
  have hO : IsOpen {q : ℝ × ℝ | 0 < q.1 ∧ q.1 < q.2 ∧ q.2 < a} :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_snd).inter
        (isOpen_lt continuous_snd continuous_const))
  have hsub : {q : ℝ × ℝ | 0 < q.1 ∧ q.1 < q.2 ∧ q.2 < a} ⊆ deltaP a := by
    intro q hq
    rw [mem_deltaP_iff]
    exact ⟨hq.1.le, hq.2.1.le, hq.2.2.le, hq.2.1.trans hq.2.2⟩
  exact GT03.mem_closure_interior_of_convex (deltaP_convex a)
    ⟨(a / 3, 2 * a / 3), interior_maximal hsub hO ⟨by linarith, by linarith, by linarith⟩⟩ hp

/-- Shared facts about the Bondi chart on `Δ_p` used by every clause of MG-BONDI-EQ. -/
theorem bondi_ctx (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ) (ha : 0 < a)
    (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) :
    UniqueDiffOn ℝ (deltaP a) ∧
    IsDoubleNullSolution k Λ (deltaP a) Ω2 r φ ∧
    InjOn (chartMap (uB D r) r) (deltaP a) ∧
    DifferentiableOn ℝ (Function.invFunOn (chartMap (uB D r) r) (deltaP a))
      (chartMap (uB D r) r '' deltaP a) ∧
    (∀ p ∈ deltaP a, HasDerivWithinAt (uB D r) (bondiC D r p) (Ico 0 a) p.1 ∧
      0 < bondiC D r p) ∧
    (∀ p ∈ deltaP a, DifferentiableWithinAt ℝ (bondiC D r) (deltaP a) p ∧
      partialV (deltaP a) (bondiC D r) p = 0) ∧
    (∀ p ∈ deltaP a, partialV (deltaP a) r p = partialV D r p ∧
      partialU (deltaP a) r p = partialU D r p ∧ 0 < partialV (deltaP a) r p) := by
  have hSU := deltaP_uniqueDiffOn ha
  have hsolD := h.2.2.2.2.2.1
  have hs : IsDoubleNullSolution k Λ (deltaP a) Ω2 r φ :=
    Model2.isDoubleNullSolution_mono hsolD hDp hSU
  obtain ⟨hcd, hbij, hsm, hinv⟩ := mgBondiGauge hΛ h ha hDp hv
  have hk : (k : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (show k ≠ 0 by have := hsolD.1; omega)
  have hc0d : DifferentiableOn ℝ (fun s => 2 * partialV D r (s, s)) (Ico 0 a) :=
    (uB_integrand_contDiffOn h hDp).differentiableOn hk
  have hmaps : MapsTo Prod.fst (deltaP a) (Ico 0 a) := fun q hq => fst_mem_Ico hq
  have hdr : ∀ p ∈ deltaP a, DifferentiableWithinAt ℝ r D p := fun p hp =>
    DoubleNull.differentiableWithinAt_of_contDiffOn hsolD.2.2.2.1 (by exact_mod_cast
      (show k + 1 ≠ 0 by omega)) (hDp hp)
  refine ⟨hSU, hs, hbij.injOn, hinv.differentiableOn (by exact_mod_cast
    (show k + 1 ≠ 0 by omega)), ?_, ?_, ?_⟩
  · intro p hp
    have hu := hcd p.1 (fst_mem_Ico hp)
    exact ⟨hu.1, hu.2.1⟩
  · intro p hp
    have hd : DifferentiableWithinAt ℝ (bondiC D r) (deltaP a) p :=
      (hc0d p.1 (fst_mem_Ico hp)).comp p differentiableWithinAt_fst hmaps
    refine ⟨hd, ?_⟩
    exact (DoubleNull.partialU_comp_fst (hSU p hp) hmaps
      (hc0d p.1 (fst_mem_Ico hp)).hasDerivWithinAt).2
  · intro p hp
    have e := Model2.partialV_subset hDp hSU hp (hdr p hp)
    exact ⟨e, Model2.partialU_subset hDp hSU hp (hdr p hp), by rw [e]; exact hv p hp⟩

end Ctx

end CriticalCollapse.Cont180

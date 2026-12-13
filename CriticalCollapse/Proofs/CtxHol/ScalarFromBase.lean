module

public import CriticalCollapse.Proofs.CtxHol.BaseBridge
public import CriticalCollapse.Proofs.CtxHol.ScalarSup

@[expose] public section

namespace CriticalCollapse.CtxHol

open Set CentreExt ZClass

/-- Graph node CTX-HOL: the node's
low-order bounds imply membership of both actual scalar jets in the uniform jet box.
No null-coordinate size hypothesis is added to the source `(rho,t)` bounds. -/
theorem ctxHol_scalarJets_mem_of_base {Λ r₀ k u₀ u₁ v₀ v₁ : ℝ}
    (hu : u₀ < u₁) (hv : v₀ < v₁) {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 2 Λ (Icc u₀ u₁ ×ˢ Icc v₀ v₁) Ω2 r φ)
    (hb : BaseBounds Λ r₀ k (Icc u₀ u₁ ×ˢ Icc v₀ v₁) Ω2 r φ)
    {p : ℝ × ℝ} (hp : p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁) :
    scalarJetU (Icc u₀ u₁ ×ˢ Icc v₀ v₁) r φ p ∈ scalarJetBox r₀ k ∧
      scalarJetV (Icc u₀ u₁ ×ˢ Icc v₀ v₁) r φ p ∈ scalarJetBox r₀ k := by
  let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
  obtain ⟨hk, _, hrlo, hφb, _, hr1b, hr2b, hrb, _⟩ := hb
  have hk0 : 0 ≤ k := by linarith
  have hr2 : ContDiffOn ℝ 2 r Q := hsol.2.2.2.1.of_le (by norm_num)
  have hrf := ctxHol_null_first_le hsol.2.1 (hr2.differentiableOn (by norm_num)) hk0 hr1b hp
  have hφf := ctxHol_null_first_le hsol.2.1 (hsol.2.2.2.2.1.differentiableOn (by norm_num)) hk0 hφb hp
  have hrs := ctxHol_null_second_le hsol.2.1 (ctxHol_rectangle_closure_interior hu hv) hr2 hk0 hr2b hp
  have hrabs : |r p| ≤ k := by
    have hval : ENNReal.ofReal |r p| ≤ ENNReal.ofReal k := (le_iSup₂_of_le p hp le_rfl).trans hrb
    exact (ENNReal.ofReal_le_ofReal_iff hk0).mp hval
  constructor
  · refine ⟨?_, ?_⟩
    · rw [mem_closedBall_zero_iff]
      apply (pi_norm_le_iff_of_nonneg hk0).mpr
      intro i
      fin_cases i
      · simpa [scalarJetU,Real.norm_eq_abs] using hrabs
      · simpa [scalarJetU,Real.norm_eq_abs] using hrf.1
      · simpa [scalarJetU,Real.norm_eq_abs] using hrf.2
      · simpa [scalarJetU,Real.norm_eq_abs] using hφf.1
      · simpa [scalarJetU,Real.norm_eq_abs] using hφf.2
      · simpa [scalarJetU,Real.norm_eq_abs] using hrs.1
      · simpa [scalarJetU,Real.norm_eq_abs] using hrs.2.1
    · exact hrlo p hp
  · refine ⟨?_, ?_⟩
    · rw [mem_closedBall_zero_iff]
      apply (pi_norm_le_iff_of_nonneg hk0).mpr
      intro i
      fin_cases i
      · simpa [scalarJetV,Real.norm_eq_abs] using hrabs
      · simpa [scalarJetV,Real.norm_eq_abs] using hrf.2
      · simpa [scalarJetV,Real.norm_eq_abs] using hrf.1
      · simpa [scalarJetV,Real.norm_eq_abs] using hφf.2
      · simpa [scalarJetV,Real.norm_eq_abs] using hφf.1
      · simpa [scalarJetV,Real.norm_eq_abs] using hrs.2.2.2
      · simpa [scalarJetV,Real.norm_eq_abs] using hrs.2.2.1
    · exact hrlo p hp

/-- Graph node CTX-HOL: the pure second scalar sup
estimate under the node's actual low-order bounds. The constant depends only on
`(r0,k_Q)` and is chosen before Lambda, all rectangles, fields and edge data. -/
theorem ctxHol_scalar_second_pure_sup (r₀ k : ℝ) (hr₀ : 0 < r₀) :
    ∃ C : ℝ, 0 < C ∧
    ∀ Λ u₀ u₁ v₀ v₁ : ℝ, u₀ < u₁ → v₀ < v₁ → u₁-u₀ ≤ 1 → v₁-v₀ ≤ 1 →
    ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
    IsDoubleNullSolution 2 Λ Q Ω2 r φ → BaseBounds Λ r₀ k Q Ω2 r φ →
    ∀ S : ℝ, 0 ≤ S →
    (∀ u ∈ Icc u₀ u₁,
      |iteratedDerivWithin 2 (fun u => φ (u,v₀)) (Icc u₀ u₁) u| ≤ S) →
    (∀ v ∈ Icc v₀ v₁,
      |iteratedDerivWithin 2 (fun v => φ (u₀,v)) (Icc v₀ v₁) v| ≤ S) →
    ∀ p ∈ Q, |partialU Q (partialU Q φ) p| ≤ C * (1+S) ∧
      |partialV Q (partialV Q φ) p| ≤ C * (1+S) := by
  obtain ⟨Cu,hCu,hU⟩ := ctxHol_scalar_second_u_sup_of_lowJets r₀ k hr₀
  obtain ⟨Cv,hCv,hV⟩ := ctxHol_scalar_second_v_sup_of_lowJets r₀ k hr₀
  refine ⟨1 + max Cu Cv, by positivity, ?_⟩
  intro Λ u₀ u₁ v₀ v₁ hu hv huLen hvLen Ω2 r φ
  dsimp only
  intro hsol hb S hS hedgeU hedgeV p hp
  have hj := fun p hp => ctxHol_scalarJets_mem_of_base hu hv hsol hb (p := p) hp
  constructor
  · exact (hU Λ u₀ u₁ v₀ v₁ hu hv hvLen Ω2 r φ hsol (fun p hp => (hj p hp).1)
      S hS hedgeU p hp).trans (mul_le_mul_of_nonneg_right (by linarith [le_max_left Cu Cv]) (by linarith))
  · exact (hV Λ u₀ u₁ v₀ v₁ hu hv huLen Ω2 r φ hsol (fun p hp => (hj p hp).2)
      S hS hedgeV p hp).trans (mul_le_mul_of_nonneg_right (by linarith [le_max_right Cu Cv]) (by linarith))

end CriticalCollapse.CtxHol

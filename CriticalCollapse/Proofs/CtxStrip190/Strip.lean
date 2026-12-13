module

public import CriticalCollapse.Proofs.CtxGs187.Strip

@[expose] public section

namespace CriticalCollapse.CtxStrip190

open Set CentreExt CextO CextO2 CtxHol ZClass BdBondi CriticalCollapse.CtxGs187
open scoped ENNReal

/-- Graph node CTX-STRIP (as amended by):
far-band estimate in the model gauge. For `0 < ε ≤ a/3`, `3ε < τ < a`,
`B_far = [0,τ-3ε] × [τ-2ε,τ]`, `ℓ ∈ {1,2}`: `top_ℓ(B_far) ≤ C_S^{(ℓ)}(1 + M + 𝒯_ℓ(τ-ε))`, with
the constants depending on `(K,M,a,|Λ|,ε,α)` and fixed before `Λ, R, τ`, the data and the fields.
The `0 ≤ M` input of `CtxGs187.ctxStrip` is derived from `yNorm α R d ≤ M`. -/
theorem ctxStrip (K M a L ε α : ℝ)
    (hK : 0 < K) (ha : 0 < a) (hε : 0 < ε) (hεa : ε ≤ a/3)
    (hα0 : 1/2 < α) (hα1 : α < 1) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
    ∀ (Λ R τ : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ),
      |Λ| = L → a ≤ 2*R → 3*ε < τ → τ < a →
      IsDevelopment 2 Λ R d D Ω2 r φ →
      YClass.MemY α R d → YClass.yNorm α R d ≤ M →
      centreTriangle 0 a \ {(a,a)} ⊆ D →
      LowerBounds K (lowerRegion a D) D Ω2 r φ →
      modelTopOne α (farBand ε τ) Ω2 r φ ≤
        ENNReal.ofReal C₁ * (1 + ENNReal.ofReal M + truncatedTopOne α (τ-ε) Ω2 r φ) ∧
      modelTopTwo α (farBand ε τ) Ω2 r φ ≤
        ENNReal.ofReal C₂ * (1 + ENNReal.ofReal M + truncatedTopTwo α (τ-ε) Ω2 r φ) := by
  by_cases hex : ∃ (Λ R : ℝ) (d : ℝ → ℝ), |Λ| = L ∧ YClass.MemY α R d ∧ YClass.yNorm α R d ≤ M
  · obtain ⟨Λ, R, d, -, -, hN⟩ := hex
    exact CtxGs187.ctxStrip K M a L ε α hK (YClass.yNorm_nonneg.trans hN) ha hε hεa hα0 hα1
  · refine ⟨1, 1, one_pos, one_pos, ?_⟩
    intro Λ R τ d D Ω2 r φ hL _ _ _ _ hd hN
    exact absurd ⟨Λ, R, d, hL, hd, hN⟩ hex

end CriticalCollapse.CtxStrip190

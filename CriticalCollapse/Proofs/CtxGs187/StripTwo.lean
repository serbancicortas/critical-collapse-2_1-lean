module

public import CriticalCollapse.Proofs.CtxGs187.Carriers

@[expose] public section

namespace CriticalCollapse.CtxGs187

open Set CentreExt CextO CextO2 BdBondi
open scoped ENNReal

/-- Graph node CTX-STRIP, level `ℓ = 2`: in the §2.7 model-gauge setting
(development of `φ_d ∈ 𝒴_α([0,R])`, `‖φ_d‖_𝒴 ≤ M`, `0 < a ≤ 2R`, `Δ(0,a)∖{(a,a)} ⊆ D`, (K) on the
region), for `0 < ε ≤ a/3` and `3ε < τ < a`,
`top₂(B_far) ≤ C_S(ε,K)(1 + M + 𝒯₂(τ-ε))`, `B_far = [0,τ-3ε] × [τ-2ε,τ]`.
The constant is fixed by `(K,M,a,|Λ|,ε,α)` before `Λ, R, τ`, the data and the fields
(step 0 item 4, L.670: every `C(K)` may depend on `(K,K₁,M,a,α,|Λ|)`). No finiteness of
`𝒯₂(τ-ε)` is assumed: if it is infinite the bound is trivial. -/
theorem ctxStrip_levelTwo (K M a L ε α : ℝ)
    (hK : 0 < K) (hM : 0 ≤ M) (ha : 0 < a) (hε : 0 < ε) (_hεa : ε ≤ a/3)
    (hα0 : 1/2 < α) (hα1 : α < 1) :
    ∃ C_S : ℝ, 0 < C_S ∧
    ∀ (Λ R τ : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ),
      |Λ| = L → a ≤ 2*R → 3*ε < τ → τ < a →
      IsDevelopment 2 Λ R d D Ω2 r φ →
      YClass.MemY α R d → YClass.yNorm α R d ≤ M →
      centreTriangle 0 a \ {(a,a)} ⊆ D →
      LowerBounds K (lowerRegion a D) D Ω2 r φ →
      modelTopTwo α (farBand ε τ) Ω2 r φ ≤
        ENNReal.ofReal C_S * (1 + ENNReal.ofReal M + truncatedTopTwo α (τ-ε) Ω2 r φ) := by
  obtain ⟨C, hC, hfar⟩ := ctxStrip_farTopTwo_of_previous K M a L ε α hK hM ha hε hα0 hα1
  refine ⟨C + 1, by linarith, ?_⟩
  intro Λ R τ d D Ω2 r φ hL haR hτε hτa hdev hd hNorm hfill hb
  have hpos : ENNReal.ofReal (C+1) ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  by_cases hfin : truncatedTopTwo α (τ-ε) Ω2 r φ = ⊤
  · rw [hfin, add_top, ENNReal.mul_top hpos]
    exact le_top
  have h := hfar Λ R τ d D Ω2 r φ hL haR hτε hτa hdev hd hNorm hfill hb (lt_top_iff_ne_top.mpr hfin)
  refine h.trans ?_
  have h1 : ENNReal.ofReal C ≤ ENNReal.ofReal (C+1) := ENNReal.ofReal_le_ofReal (by linarith)
  have h2 : 1 + truncatedTopTwo α (τ-ε) Ω2 r φ ≤
      1 + ENNReal.ofReal M + truncatedTopTwo α (τ-ε) Ω2 r φ := by
    gcongr
    exact le_self_add
  exact mul_le_mul' h1 h2

end CriticalCollapse.CtxGs187

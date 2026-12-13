module

public import CriticalCollapse.Proofs.Near256.RootTwo
public import CriticalCollapse.Proofs.Near256.LevelOne

@[expose] public section
namespace CriticalCollapse.Near256
open Set CentreExt CextO CextO2 CtxGs187 Ctx202 CtxSmall3 CtxSmall Loc4 Loc4b DoubleNull
open ReadyD179 ZClass Znorm186 GtCt14 Loc4Tame157 BdBondi Cext206 Flat
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node CTX-NEAR, all source clauses:
the two cone-segment bounds, the level-one near estimate, and the
level-two near estimate. The level-one constants precede the persistence
cap C_P1; the level-two constants may depend on that cap. All conclusions
are stated directly in the source order. -/
theorem ctxNear (K M a L α : ℝ)
    (hK : 1 ≤ K) (hM : 0 ≤ M) (ha : 0 < a) (hα : 1/2 < α ∧ α < 1) :
    ∃ C₀ c₁ C_T1 : ℝ, 0 < C₀ ∧ 0 < c₁ ∧ 0 < C_T1 ∧
    (∀ (Λ R τ ε : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      Λ < 0 → |Λ| = L → a ≤ 2*R → 0 < ε → 3*ε < τ → τ < a →
      IsDevelopment 2 Λ R d D Ω r φ → YClass.MemY α R d → YClass.yNorm α R d ≤ M →
      centreTriangle 0 a \ {(a,a)} ⊆ D → LowerBounds K (lowerRegion a D) D Ω r φ →
      (coneYOneSize α (3*ε) (modelConeData φ (τ-3*ε)) +
        holderSemi1 (α-1/2) (Icc (τ-3*ε) τ)
          (iteratedDerivWithin 2 (fun v => r (τ-3*ε,v)) (Icc (τ-3*ε) τ)) ≤
        ENNReal.ofReal C₀*(1+truncatedTopOne α (τ-ε) Ω r φ+modelTopOne α (farBand ε τ) Ω r φ)) ∧
      (coneYSize α (3*ε) (modelConeData φ (τ-3*ε)) +
        supNorm1 (Icc (τ-3*ε) τ)
          (iteratedDerivWithin 3 (fun v => r (τ-3*ε,v)) (Icc (τ-3*ε) τ)) +
        holderSemi1 (α-1/2) (Icc (τ-3*ε) τ)
          (iteratedDerivWithin 3 (fun v => r (τ-3*ε,v)) (Icc (τ-3*ε) τ)) ≤
        ENNReal.ofReal C₀*(1+truncatedTopTwo α (τ-ε) Ω r φ+modelTopTwo α (farBand ε τ) Ω r φ)) ∧
      (3*ε ≤ c₁*deltaM1 α (kappaWitness K |geometryBound K a L| L) →
        modelTopOne α (nearTriangle ε τ) Ω r φ ≤ ENNReal.ofReal C_T1*
          (1+truncatedTopOne α (τ-ε) Ω r φ+modelTopOne α (farBand ε τ) Ω r φ))) ∧
    (∀ C_P1 : ℝ, 0 ≤ C_P1 →
    ∃ c C z₁ C_T : ℝ, 0 < c ∧ 0 < C ∧ 0 ≤ z₁ ∧ 0 < C_T ∧
    ∀ (Λ R τ ε : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      Λ < 0 → |Λ| = L → a ≤ 2*R → 0 < ε → 3*ε < τ → τ < a →
      IsDevelopment 2 Λ R d D Ω r φ → YClass.MemY α R d → YClass.yNorm α R d ≤ M →
      centreTriangle 0 a \ {(a,a)} ⊆ D → LowerBounds K (lowerRegion a D) D Ω r φ →
      modelTopTwo α (nearTriangle ε τ) Ω r φ < ⊤ →
      truncatedTopOne α τ Ω r φ ≤ ENNReal.ofReal C_P1 →
      3*ε ≤ c * mt2Delta (α-1/2) (cA α) (4+gtCtAb2Ca α+gtCtAb2CM α)
        (kappaWitness K |geometryBound K a L| L) z₁ →
      C * (3*ε)^(1-(α-1/2)) * (4*(1+cA α)*(4+gtCtAb2Ca α+gtCtAb2CM α)) ≤ 1/2 →
      modelTopTwo α (nearTriangle ε τ) Ω r φ ≤
        ENNReal.ofReal C_T * (1 + truncatedTopTwo α (τ-ε) Ω r φ +
          modelTopTwo α (farBand ε τ) Ω r φ)) := by
  obtain ⟨c,C_T,hc,hCT,hOne⟩ := ctxNear_levelOne K M a L α hK hM ha hα
  refine ⟨M+a*K+K+60,c,C_T,by positivity,hc,hCT,?_,?_⟩
  · intro Λ R τ ε d D Ω r φ hΛ hL haR hε hτ hτa hdev hd hNorm hfill hb
    refine ⟨ctxNear_segment_one hdev hb hd hNorm hfill hM (zero_le_one.trans hK) ha.le hα.1 hε hτ hτa,
      ctxNear_segment_two hdev hb hd hNorm hfill hM (zero_le_one.trans hK) ha.le hα.1 hε hτ hτa,?_⟩
    exact hOne Λ R τ ε d D Ω r φ hΛ hL haR hε hτ hτa hdev hd hNorm hfill hb
  · intro C_P1 hP
    exact ctxNear_levelTwo K M a L α C_P1 hK hM ha hα hP

end CriticalCollapse.Near256

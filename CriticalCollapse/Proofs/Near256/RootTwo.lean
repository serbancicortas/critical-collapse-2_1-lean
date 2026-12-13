module

public import CriticalCollapse.Proofs.Near256.LevelTwo
public import CriticalCollapse.Proofs.Near256.SegmentTwo
public import CriticalCollapse.Proofs.Near256.ModelMono
public import CriticalCollapse.Proofs.Near256.Thresholds

@[expose] public section
namespace CriticalCollapse.Near256
open Set CentreExt CextO CextO2 CtxGs187 Ctx202 CtxSmall3 CtxSmall Loc4 Loc4b DoubleNull
open ReadyD179 ZClass Znorm186 GtCt14 Loc4Tame157 BdBondi Cext206 Flat
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node CTX-NEAR: level two with
both explicit analytic width thresholds. The segment and barred-cone
proof obligations are discharged internally. -/
theorem ctxNear_levelTwo_small (K M a L α C_P1 : ℝ)
    (hK : 1 ≤ K) (hM : 0 ≤ M) (ha : 0 < a) (hα : 1/2 < α ∧ α < 1) (hP : 0 ≤ C_P1) :
    ∃ c C z₁ C_T : ℝ, 0 < c ∧ 0 < C ∧ 0 ≤ z₁ ∧ 0 < C_T ∧
    ∀ (Λ R τ ε : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      Λ < 0 → |Λ| = L → a ≤ 2*R → 0 < ε → 3*ε < τ → τ < a →
      IsDevelopment 2 Λ R d D Ω r φ → YClass.MemY α R d → YClass.yNorm α R d ≤ M →
      centreTriangle 0 a \ {(a,a)} ⊆ D → LowerBounds K (lowerRegion a D) D Ω r φ →
      modelTopTwo α (nearTriangle ε τ) Ω r φ < ⊤ →
      modelTopOne α (nearTriangle ε τ) Ω r φ ≤ ENNReal.ofReal C_P1 →
      3*ε ≤ c * deltaM1 α (kappaWitness K |geometryBound K a L| L) →
      3*ε ≤ c * mt2Delta (α-1/2) (cA α) (4+gtCtAb2Ca α+gtCtAb2CM α)
        (kappaWitness K |geometryBound K a L| L) z₁ →
      C * (3*ε)^(1-(α-1/2)) * (4*(1+cA α)*(4+gtCtAb2Ca α+gtCtAb2CM α)) ≤ 1/2 →
      modelTopTwo α (nearTriangle ε τ) Ω r φ ≤
        ENNReal.ofReal C_T * (1 + truncatedTopTwo α (τ-ε) Ω r φ +
          modelTopTwo α (farBand ε τ) Ω r φ) := by
  apply ctxNear_levelTwo_of_inputs K M a L α C_P1 hK hM ha hα hP
  · refine ⟨M+a*K+K+60, by positivity, ?_⟩
    intro Λ R τ ε d D Ω r φ _ _ _ hε hτ hτa hdev hd hNorm hfill hb
    exact ctxNear_segment_two hdev hb hd hNorm hfill hM (by linarith) ha.le hα.1 hε hτ hτa
  · refine ⟨1, by norm_num, ?_⟩
    intro Λ R d D Ω r φ u ℓ hΛ _ hdev _ hℓ _ hsub
    rw [ENNReal.ofReal_one,one_mul]
    exact (ctxNear_coneBar_third_holder hα.1.le hΛ hdev hℓ hsub).trans le_add_self

/-- Graph node CTX-NEAR: the
unconditional level-two near estimate under exactly the node's global
level-one cap, MT2 width threshold and absorption condition. The MT1
width is enforced by the fixed coefficient c, with no extra premise. -/
theorem ctxNear_levelTwo (K M a L α C_P1 : ℝ)
    (hK : 1 ≤ K) (hM : 0 ≤ M) (ha : 0 < a) (hα : 1/2 < α ∧ α < 1) (hP : 0 ≤ C_P1) :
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
          modelTopTwo α (farBand ε τ) Ω r φ) := by
  obtain ⟨c,C,z₁,C_T,hc,hC,hz,hCT,hsmall⟩ := ctxNear_levelTwo_small K M a L α C_P1 hK hM ha hα hP
  let k := kappaWitness K |geometryBound K a L| L
  have hk : 1 ≤ k := le_max_left _ _
  have hd₁ := ctxNear_deltaM1_pos hα hk
  have hd₁1 : deltaM1 α k ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hden : 0 < 1-α := by linarith only [hα.2]
  have hCA : 0 ≤ cA α := by unfold cA; positivity
  obtain ⟨hCa,hCM⟩ := Mt2Fix201.ab2_constants_nonneg hα.1
  have hd₂ := ctxMt2_threshold_pos hk hz hCA
    (show 0 < 4+gtCtAb2Ca α+gtCtAb2CM α by linarith)
    (show α-1/2 < 1 by linarith only [hα.2])
  have hd₂1 : mt2Delta (α-1/2) (cA α) (4+gtCtAb2Ca α+gtCtAb2CM α) k z₁ ≤ 1 := min_le_left _ _
  refine ⟨c*deltaM1 α k,C,z₁,C_T,mul_pos hc hd₁,hC,hz,hCT,?_⟩
  intro Λ R τ ε d D Ω r φ hΛ hL haR hε hτ hτa hdev hd hNorm hfill hb hfin hTop hw habs
  obtain ⟨hw₁,hw₂⟩ := ctxNear_width_refinement hc.le hd₁.le hd₁1 hd₂.le hd₂1 hw
  exact hsmall Λ R τ ε d D Ω r φ hΛ hL haR hε hτ hτa hdev hd hNorm hfill hb hfin
    ((ctxNear_near_topOne_le hdev hfill hε hτ hτa).trans hTop) hw₁ hw₂ habs

end CriticalCollapse.Near256

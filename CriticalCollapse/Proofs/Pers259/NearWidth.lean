module

public import CriticalCollapse.Proofs.Near256.RootTwo
public import CriticalCollapse.Proofs.Near256.OneUniform
public import CriticalCollapse.Proofs.Near256.AbsorptionWidth
public import CriticalCollapse.Proofs.CextO3.StepChoice

@[expose] public section
namespace CriticalCollapse.Pers259
open Set CentreExt CextO CextO2 CextO3 CtxGs187 Ctx202 CtxSmall3 BdBondi ZClass ReadyD179 Flat Near256
open scoped ENNReal

/-- Graph node GT-CT-CEXT-O: the exact
universal hnear callback consumed by Cext206's extension assembly, at
one positive fixed width and with all CTX-NEAR premises discharged.
The uniform level-one persistence cap and the absorption width are
chosen before the solution, fields and truncation time. -/
theorem gtCtPersL_near_width (K M a L α w : ℝ) (hw : 0 < w)
    (hK : 1 ≤ K) (hM : 0 ≤ M) (ha : 0 < a) (hα : 1/2 < α ∧ α < 1) :
    ∃ ε C_T : ℝ, 0 < ε ∧ 0 < C_T ∧ 3*ε ≤ w ∧ 3*ε ≤ a ∧
    ∀ (Λ R τ : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      Λ < 0 → |Λ| = L → a ≤ 2*R → 3*ε < τ → τ < a →
      IsDevelopment 2 Λ R d D Ω r φ → YClass.MemY α R d → YClass.yNorm α R d ≤ M →
      centreTriangle 0 a \ {(a,a)} ⊆ D → LowerBounds K (lowerRegion a D) D Ω r φ →
      truncatedTopTwo α τ Ω r φ < ⊤ →
      topTwo α (rhoTDomain (nearTriangle ε τ))
        (pullbackRhoT (fun p => Real.log (Ω p))) (pullbackRhoT r) (pullbackRhoT φ) ≤
        ENNReal.ofReal C_T*(1+truncatedTopTwo α (τ-ε) Ω r φ+
          topTwo α (rhoTDomain (farBand ε τ))
            (pullbackRhoT (fun p => Real.log (Ω p))) (pullbackRhoT r) (pullbackRhoT φ)) := by
  obtain ⟨P,hP,hcap⟩ := ctxPers_levelOne_uniform K M a L α hK hM ha hα
  obtain ⟨c,C,z₁,C_T,hc,hC,hz,hCT,hnear⟩ := ctxNear_levelTwo K M a L α P hK hM ha hα hP
  let k := kappaWitness K |geometryBound K a L| L
  have hk : 1 ≤ k := le_max_left _ _
  have hden : 0 < 1-α := by linarith only [hα.2]
  have hCA : 0 ≤ cA α := by unfold cA; positivity
  obtain ⟨hCa,hCM⟩ := Mt2Fix201.ab2_constants_nonneg hα.1
  have hA2 : 0 < 4+gtCtAb2Ca α+gtCtAb2CM α := by linarith only [hCa,hCM]
  have hδ := ctxMt2_threshold_pos hk hz hCA hA2 (show α-1/2 < 1 by linarith only [hα.2])
  have hfactor : 0 < 4*(1+cA α)*(4+gtCtAb2Ca α+gtCtAb2CM α) := by positivity
  have hp : 0 < 1-(α-1/2) := by linarith only [hα.2]
  obtain ⟨δabs,hδabs,habs⟩ := ctxNear_absorption_width hC hfactor hp
  obtain ⟨ε₀,hε₀,hε₀a,hε₀near,hε₀abs⟩ := gtCtPersL_fixedStepChoice ha (mul_pos hc hδ) hδabs
  let ε := min ε₀ (w/3)
  have hε : 0 < ε := lt_min hε₀ (div_pos hw (by norm_num))
  have hεle : ε ≤ ε₀ := min_le_left _ _
  have hεnear : 3*ε ≤ c*mt2Delta (α-1/2) (cA α) (4+gtCtAb2Ca α+gtCtAb2CM α) k z₁ :=
    (mul_le_mul_of_nonneg_left hεle (by norm_num)).trans hε₀near
  have hεabs : 3*ε ≤ δabs := (mul_le_mul_of_nonneg_left hεle (by norm_num)).trans hε₀abs
  refine ⟨ε,C_T,hε,hCT,?_,(mul_le_mul_of_nonneg_left hεle (by norm_num)).trans hε₀a,?_⟩
  · have hh : ε ≤ w/3 := min_le_right _ _
    linarith only [hh]
  intro Λ R τ d D Ω r φ hΛ hL haR hτ hτa hdev hd hNorm hfill hb hfin
  have hP1 := hcap Λ R d D Ω r φ hΛ hL haR hdev hd hNorm hfill hb τ
    ⟨by linarith only [hε,hτ],hτa⟩
  exact hnear Λ R τ ε d D Ω r φ hΛ hL haR hε hτ hτa hdev hd hNorm hfill hb
    ((ctxNear_near_topTwo_le hdev hfill hε hτ hτa).trans_lt hfin) hP1 hεnear
    (habs (3*ε) (by linarith only [hε]) hεabs)

end CriticalCollapse.Pers259

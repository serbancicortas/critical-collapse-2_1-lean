module

public import CriticalCollapse.Proofs.Mt2Fix201.Trace
public import CriticalCollapse.Proofs.Mt2Fix201.Norms

@[expose] public section
namespace CriticalCollapse.Mt2Fix201
open Set ZClass ReadyD179 CtxSmall3 CtxSmall CtxSmall2 Loc4 Loc4b Flat Abel GtCt14 SmallSet2
open Loc4Tame157 Znorm186 YClass _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node CTX-MT2 (458–459): finiteness of
the actual scalar correction follows from the proved smoothed and unsmoothed
source estimates, under only the node's size assumptions. -/
theorem correction_top_finite {Λ α t₀ δ k z₁ : ℝ} {F : ℝ → ℝ} {X : Triple}
    (hα : 1/2 < α) (hα1 : α < 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hX : X ∈ classUJ Λ F t₀ δ) (hZ2 : zTwo α (deltaJ t₀ δ) X ≠ ⊤)
    (hκ : LowerOrderSizeBound Λ k (deltaJ t₀ δ)
      (fun p => Real.exp (X.2.1 p)) X.1 X.2.2 (loc4R t₀ δ X.1))
    (hz : (levelOneSize α (deltaJ t₀ δ) X : EReal) ≤ (z₁ : EReal)) :
    zTop 2 α (deltaJ t₀ δ) (sideS (scalarSource t₀ δ X)) ≠ ⊤ := by
  obtain ⟨hz0,hz'⟩ := levelOne_bound hz
  have hz2 : levelTwoSize α (deltaJ t₀ δ) X ≤ ENNReal.ofReal (zTwo α (deltaJ t₀ δ) X).toReal := by
    rw [levelTwoSize_eq_zTwo,ENNReal.ofReal_toReal hZ2]
  have hN := (ctxRepr_scalarEquation hδ hX).1
  have hNbd := (ctxMt2_unsmoothed hδ hδ1 hα hα1 hX hκ).1
  have hNtbd := ctxMt2_scalarSource_first_zNorm hδ hδ1 hα hα1 hz0 ENNReal.toReal_nonneg hX hκ hz' hz2 false
  have hNfin := lt_of_le_of_lt hNbd ENNReal.ofReal_lt_top
  have hNtfin := lt_of_le_of_lt hNtbd ENNReal.ofReal_lt_top
  have hS := scalar_second_semi hδ hδ1 hα hα1 hN hNfin hNtfin
  apply ne_top_of_le_ne_top _ hS
  exact (ENNReal.mul_lt_top (by norm_num)
    (ENNReal.add_lt_top.mpr ⟨hNfin,ENNReal.mul_lt_top ENNReal.ofReal_lt_top hNtfin⟩)).ne

/-- Graph node CTX-MT2: discharge both trace
inputs of Znorm195's absorption theorem for the actual f and K. The cone
classes, AB2 estimate and INV′ estimate are conclusions, never premises. -/
theorem ctxMt2_traceInputs {Λ α t₀ δ k z₁ : ℝ} {F : ℝ → ℝ} {X : Triple}
    (hα : 1/2 < α) (hα1 : α < 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀+δ)))
    (hX : X ∈ classUJ Λ F t₀ δ) (hZ2 : zTwo α (deltaJ t₀ δ) X ≠ ⊤)
    (hκ : LowerOrderSizeBound Λ k (deltaJ t₀ δ)
      (fun p => Real.exp (X.2.1 p)) X.1 X.2.2 (loc4R t₀ δ X.1))
    (hz : (levelOneSize α (deltaJ t₀ δ) X : EReal) ≤ (z₁ : EReal)) :
    MemY α δ (outgoingTraceData X.2.2 t₀) ∧
    MemY α δ (outgoingTraceData (sideS (scalarSource t₀ δ X)) t₀) ∧
    (fC2Norm t₀ δ F + etaJ t₀ δ α 2 F ≤
      (4+gtCtAb2Ca α+gtCtAb2CM α)*
        (yNorm α δ (outgoingTraceData X.2.2 t₀) +
          yNorm α δ (outgoingTraceData (sideS (scalarSource t₀ δ X)) t₀))) ∧
    (yNorm α δ (outgoingTraceData (sideS (scalarSource t₀ δ X)) t₀) ≤
      4*(fieldCkNorm 2 (deltaJ t₀ δ) (sideS (scalarSource t₀ δ X))+
        fieldCombinedSemi 2 (α-1/2) α (deltaJ t₀ δ) (sideS (scalarSource t₀ δ X)))) := by
  have hφfin : zTop 2 α (deltaJ t₀ δ) X.2.2 ≠ ⊤ :=
    ne_top_of_le_ne_top hZ2 le_add_self
  obtain ⟨hf,_⟩ := trace_mem_bound hα hδ hX.2.2.1 hφfin
  have hN := (ctxRepr_scalarEquation hδ hX).1
  have hS := SideS3.gtCtS0_C2 hδ hN
  obtain ⟨hK,hINV⟩ := trace_mem_bound hα hδ hS
    (correction_top_finite hα hα1 hδ hδ1 hX hZ2 hκ hz)
  obtain ⟨hg,hsub⟩ := y_sub_input hδ hf hK
  have he : EqOn (flatCone 0 (fun x => F (t₀+x)))
      (outgoingTraceData X.2.2 t₀ - outgoingTraceData (sideS (scalarSource t₀ δ X)) t₀)
      (Icc 0 δ) := by
    intro x hx
    have ht := ctxMt2_trace_identity hδ hX x hx
    dsimp only [Pi.sub_apply]
    linarith
  have hAB := abel_data_bound ⟨hα,hα1⟩ hδ hδ1 hF hg he
  have hc : 0 ≤ 4+gtCtAb2Ca α+gtCtAb2CM α := by
    have := Znorm195.ctxMt2_cA2_one_le hα
    linarith
  exact ⟨hf,hK,hAB.trans (mul_le_mul_of_nonneg_left hsub hc),hINV⟩

end CriticalCollapse.Mt2Fix201

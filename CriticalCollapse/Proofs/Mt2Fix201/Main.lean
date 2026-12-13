module

public import CriticalCollapse.Proofs.Mt2Fix201.Inputs

@[expose] public section
namespace CriticalCollapse.Mt2Fix201
open Set ZClass ReadyD179 CtxSmall3 CtxSmall CtxSmall2 Loc4 Loc4b Flat Abel GtCt14 SmallSet2
open Loc4Tame157 Znorm186 YClass _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node CTX-MT2(a) (proof L.456–464):
the absorbed data plus level-two bound for the actual vertex-cone trace.
All AB2 and INV′ inputs are proved from the node's hypotheses. -/
theorem ctxMt2_a {Λ α t₀ δ k z₁ : ℝ} {F : ℝ → ℝ}
    (hΛ : Λ < 0) (hα : 1/2 < α) (hα1 : α < 1) (hδ : 0 < δ)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀+δ)))
    (hFH : holderSemi1 (α-1/2) (Icc t₀ (t₀+δ)) (iteratedDerivWithin 2 F (Icc t₀ (t₀+δ))) < ⊤)
    {X : Triple} (hX : X ∈ classUJ Λ F t₀ δ)
    (hZ2 : zTwo α (deltaJ t₀ δ) X ≠ ⊤)
    (hκ : LowerOrderSizeBound Λ k (deltaJ t₀ δ)
      (fun p => Real.exp (X.2.1 p)) X.1 X.2.2 (loc4R t₀ δ X.1))
    (hz : (levelOneSize α (deltaJ t₀ δ) X : EReal) ≤ (z₁ : EReal))
    (hw : δ ≤ mt2Delta (α-1/2) (cA α) (4+gtCtAb2Ca α+gtCtAb2CM α) k z₁) :
    (fC2Norm t₀ δ F + etaJ t₀ δ α 2 F) + (zTwo α (deltaJ t₀ δ) X).toReal ≤
      2*(1+cA α)*(4+gtCtAb2Ca α+gtCtAb2CM α)*
        yNorm α δ (outgoingTraceData X.2.2 t₀) + 1 := by
  obtain ⟨hz0,hz'⟩ := levelOne_bound hz
  have hδ1 : δ ≤ 1 := hw.trans (min_le_left _ _)
  obtain ⟨_,_,hAB,hINV⟩ := ctxMt2_traceInputs hα hα1 hδ hδ1 hF hX hZ2 hκ hz
  exact Znorm195.ctxMt2_a_of_traceInputs hΛ hα hα1 hδ hz0 hF hFH hX hZ2 hκ hz' hw hAB hINV

/-- Graph node CTX-MT2: the three source
conclusions (a), (b), (c), in their stated order, under exactly the node's
regularity, lower-order bounds and explicit width threshold. The norm of f
is that of the actual outgoing cone trace, translated to [0,delta]. -/
theorem ctxMt2 {Λ α t₀ δ k z₁ : ℝ} {F : ℝ → ℝ}
    (hΛ : Λ < 0) (hα : 1/2 < α) (hα1 : α < 1) (hδ : 0 < δ)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀+δ)))
    (hFH : holderSemi1 (α-1/2) (Icc t₀ (t₀+δ)) (iteratedDerivWithin 2 F (Icc t₀ (t₀+δ))) < ⊤)
    {X : Triple} (hX : X ∈ classUJ Λ F t₀ δ)
    (hZ2 : zTwo α (deltaJ t₀ δ) X ≠ ⊤)
    (hκ : LowerOrderSizeBound Λ k (deltaJ t₀ δ)
      (fun p => Real.exp (X.2.1 p)) X.1 X.2.2 (loc4R t₀ δ X.1))
    (hz : (levelOneSize α (deltaJ t₀ δ) X : EReal) ≤ (z₁ : EReal))
    (hw : δ ≤ mt2Delta (α-1/2) (cA α) (4+gtCtAb2Ca α+gtCtAb2CM α) k z₁) :
    ((fC2Norm t₀ δ F + etaJ t₀ δ α 2 F) + (zTwo α (deltaJ t₀ δ) X).toReal ≤
      2*(1+cA α)*(4+gtCtAb2Ca α+gtCtAb2CM α)*
        yNorm α δ (outgoingTraceData X.2.2 t₀) + 1) ∧
    (topTripleNorm 2 (deltaJ t₀ δ) X ≤
      2*((fC2Norm t₀ δ F + etaJ t₀ δ α 2 F) + (zTwo α (deltaJ t₀ δ) X).toReal) + 30*k^5) ∧
    (fieldCkNorm 2 (deltaJ t₀ δ) (sideS (scalarSource t₀ δ X))+
      fieldCombinedSemi 2 (α-1/2) α (deltaJ t₀ δ) (sideS (scalarSource t₀ δ X)) ≤
      δ^(1-(α-1/2))*(110*mt2Ell k z₁^3+
        180*mt2Ell k z₁^2*topTripleNorm 2 (deltaJ t₀ δ) X+
        432*mt2Ell k z₁^2*(zTwo α (deltaJ t₀ δ) X).toReal)) := by
  obtain ⟨hz0,hz'⟩ := levelOne_bound hz
  have hz2 : levelTwoSize α (deltaJ t₀ δ) X ≤ ENNReal.ofReal (zTwo α (deltaJ t₀ δ) X).toReal := by
    rw [levelTwoSize_eq_zTwo,ENNReal.ofReal_toReal hZ2]
  exact ⟨ctxMt2_a hΛ hα hα1 hδ hF hFH hX hZ2 hκ hz hw,
    Znorm195.ctxMt2_b hΛ hα hα1 hδ hF hFH hX hZ2 hκ hz' hw,
    Znorm186.ctxMt2_sourceNorm hδ (hw.trans (min_le_left _ _)) hα hα1 hz0
      ENNReal.toReal_nonneg hX hκ hz' hz2⟩

end CriticalCollapse.Mt2Fix201

module

public import CriticalCollapse.Proofs.Cext206.Normalized
public import CriticalCollapse.Proofs.Cext206.Width
public import CriticalCollapse.Proofs.Cext206.TraceHolder

@[expose] public section
namespace CriticalCollapse.Cext206
open Set CentreExt CextO2 CtxGs187 Ctx202 CtxSmall3 CtxSmall Loc4 Loc4b DoubleNull
open ReadyD179 ZClass Znorm186 GtCt14 Loc4Tame157 Abel Flat
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node CTX-NEAR, actual local MT2 application: from the source development, normalized Z₂ finiteness and
its level-one bound, the three exact CTX-MT2 conclusions hold. Every
regularity, U_J, κ and centre Hölder premise is discharged. The model
width enforces the normalized threshold uniformly in fields and vertex. -/
theorem ctxNear_levelTwo {Λ R a K c ℓ α z₁ : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (ha : 0 ≤ a) (hα : 1/2 < α ∧ α < 1)
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hb : BdBondi.LowerBounds K (BdBondi.lowerRegion a D) D Ω r φ)
    (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1)
    (hsub : centreTriangle c (c+ℓ) ⊆ BdBondi.lowerRegion a D)
    (hZ2 : zTwo α (deltaJ c (cnConeLength r c ℓ)) (cnTriple Ω r φ c ℓ) ≠ ⊤)
    (hz : (levelOneSize α (deltaJ c (cnConeLength r c ℓ)) (cnTriple Ω r φ c ℓ) : EReal) ≤ (z₁ : EReal))
    (hw : 2*K*ℓ ≤ mt2Delta (α-1/2) (cA α) (4+gtCtAb2Ca α+gtCtAb2CM α)
      (kappaWitness K |BdBondi.geometryBound K a (|Λ|)| |Λ|) z₁) :
    let δ := cnConeLength r c ℓ
    let X := cnTriple Ω r φ c ℓ
    let F := fun t => cnField r c ℓ φ (t,t)
    let k := kappaWitness K |BdBondi.geometryBound K a (|Λ|)| |Λ|
    ((fC2Norm c δ F+etaJ c δ α 2 F)+(zTwo α (deltaJ c δ) X).toReal ≤
      2*(1+cA α)*(4+gtCtAb2Ca α+gtCtAb2CM α)*
        YClass.yNorm α δ (outgoingTraceData X.2.2 c)+1) ∧
    (topTripleNorm 2 (deltaJ c δ) X ≤
      2*((fC2Norm c δ F+etaJ c δ α 2 F)+(zTwo α (deltaJ c δ) X).toReal)+30*k^5) ∧
    (fieldCkNorm 2 (deltaJ c δ) (Abel.sideS (SmallSet2.scalarSource c δ X))+
      fieldCombinedSemi 2 (α-1/2) α (deltaJ c δ) (Abel.sideS (SmallSet2.scalarSource c δ X)) ≤
      δ^(1-(α-1/2))*(110*mt2Ell k z₁^3+
        180*mt2Ell k z₁^2*topTripleNorm 2 (deltaJ c δ) X+
        432*mt2Ell k z₁^2*(zTwo α (deltaJ c δ) X).toReal)) := by
  obtain ⟨hδ,hF,hX,hκ⟩ := ctxNear_normalized_inputs hΛ ha hdev hb hℓ hℓ1 hsub
  exact Mt2Fix201.ctxMt2 hΛ hα.1 hα.2 hδ hF
    (ctxNear_centreTrace_holder_finite hδ hX hZ2) hX hZ2 hκ hz
    (ctxNear_normalizedWidth_small hdev hb hℓ hsub hw)

end CriticalCollapse.Cext206

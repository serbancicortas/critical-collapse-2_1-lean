module

public import CriticalCollapse.Proofs.Cext206.NearTwo
public import CriticalCollapse.Proofs.Cext206.NormalizedTwo

@[expose] public section
namespace CriticalCollapse.Cext206
open Set CentreExt CextO2 CtxGs187 Ctx202 CtxSmall3 CtxSmall Loc4 Loc4b DoubleNull
open ReadyD179 ZClass Znorm186 GtCt14 Loc4Tame157 Abel Flat
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node CTX-NEAR: all three
actual normalized MT2 conclusions follow from source model top₂
finiteness, the level-one bound and the model width threshold. The
normalized Z₂ and centre Holder premises are produced internally. -/
theorem ctxNear_levelTwo_of_model {Λ R a K c ℓ α z₁ : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (ha : 0 ≤ a) (hα : 1/2 < α ∧ α < 1)
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hb : BdBondi.LowerBounds K (BdBondi.lowerRegion a D) D Ω r φ)
    (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1)
    (hsub : centreTriangle c (c+ℓ) ⊆ BdBondi.lowerRegion a D)
    (hfin : CextO.topTwo α (rhoTDomain (centreTriangle c (c+ℓ)))
      (pullbackRhoT (fun p => Real.log (Ω p))) (pullbackRhoT r) (pullbackRhoT φ) < ⊤)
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
  have hwδ := ctxNear_normalizedWidth_small hdev hb hℓ hsub hw
  have hδ1 : cnConeLength r c ℓ ≤ 1 := hwδ.trans (min_le_left _ _)
  have hZ2 := (ctxNear_normalizedTwo_finite hΛ ha hα hdev hb hℓ hℓ1 hsub hfin hδ1).1.ne
  exact ctxNear_levelTwo hΛ ha hα hdev hb hℓ hℓ1 hsub hZ2 hz hw

end CriticalCollapse.Cext206

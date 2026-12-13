module

public import CriticalCollapse.Proofs.Cext206.Normalized
public import CriticalCollapse.Proofs.Cext206.Width
public import CriticalCollapse.Proofs.Ctx202.MainOne

@[expose] public section
namespace CriticalCollapse.Cext206
open Set CentreExt CextO2 CtxGs187 Ctx202 CtxSmall3 CtxSmall Loc4 Loc4b DoubleNull
open ReadyD179 ZClass Znorm186 GtCt14 YClass GAb1
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node CTX-NEAR, actual local MT1 application: the normalized centre-data C^{1,β} norm and Z₁ bounds follow
from the actual development and a model-width threshold fixed by K.
U_J membership, centre trace C² and the uniform κ input are discharged. -/
theorem ctxNear_levelOne {Λ R a K c ℓ α : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (ha : 0 ≤ a) (hα : 1/2 < α ∧ α < 1)
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hb : BdBondi.LowerBounds K (BdBondi.lowerRegion a D) D Ω r φ)
    (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1)
    (hsub : centreTriangle c (c+ℓ) ⊆ BdBondi.lowerRegion a D)
    (hw : 2*K*ℓ ≤ deltaM1 α (kappaWitness K |BdBondi.geometryBound K a (|Λ|)| |Λ|)) :
    let δ := cnConeLength r c ℓ
    let X := cnTriple Ω r φ c ℓ
    let F := fun t => cnField r c ℓ φ (t,t)
    sourceC1HolderNorm (α-1/2) δ (fun x => F (c+x)) ≤
      2*GAb1.ctxAb1CA α*sourceY1Norm α δ (outgoingTraceData X.2.2 c)+1 ∧
    levelOneSize α (deltaJ c δ) X ≤
      ENNReal.ofReal (2*cA α*sourceC1HolderNorm (α-1/2) δ (fun x => F (c+x))+1) := by
  obtain ⟨hδ,hF,hX,hκ⟩ := ctxNear_normalized_inputs hΛ ha hdev hb hℓ hℓ1 hsub
  exact ctxMt1 hΛ hα.1 hα.2 hδ hF hX hκ
    (ctxNear_normalizedWidth_small hdev hb hℓ hsub hw)

/-- Graph node CTX-NEAR, actual local CTX-L1 application
: the normalized Z₁ bound is obtained directly
on the actual image triangle. The coefficient and width threshold use
only K,a,|Λ|,α; no chosen solution or trace enters them. -/
theorem ctxNear_l1 {Λ R a K c ℓ α : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (ha : 0 ≤ a) (hα : 1/2 < α ∧ α < 1)
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hb : BdBondi.LowerBounds K (BdBondi.lowerRegion a D) D Ω r φ)
    (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1)
    (hsub : centreTriangle c (c+ℓ) ⊆ BdBondi.lowerRegion a D)
    (hw : 2*K*ℓ ≤ min 1 ((1500*(kappaWitness K |BdBondi.geometryBound K a (|Λ|)| |Λ|)^5)^(-(1/(1-(α-1/2)))))) :
    let δ := cnConeLength r c ℓ
    let X := cnTriple Ω r φ c ℓ
    let F := fun t => cnField r c ℓ φ (t,t)
    levelOneSize α (deltaJ c δ) X ≤
      ENNReal.ofReal (2*cA α)*holderSemi1 (α-1/2) (Icc c (c+δ))
        (iteratedDerivWithin 1 F (Icc c (c+δ)))+1 := by
  obtain ⟨hδ,hF,hX,hκ⟩ := ctxNear_normalized_inputs hΛ ha hdev hb hℓ hℓ1 hsub
  exact ctxL1_levelOne hΛ hδ hα.1 hα.2 hF hX hκ
    (ctxNear_normalizedWidth_small hdev hb hℓ hsub hw)

end CriticalCollapse.Cext206

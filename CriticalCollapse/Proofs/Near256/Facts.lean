module

public import CriticalCollapse.Proofs.Cext206.UniformTwo
public import CriticalCollapse.Proofs.Cext206.ConeTwo
public import CriticalCollapse.Proofs.Gc226.ConeBarThird
public import CriticalCollapse.Proofs.Gc226.GcD

@[expose] public section
namespace CriticalCollapse.Near256
open Set CentreExt CextO CextO2 CtxGs187 Ctx202 CtxSmall3 CtxSmall Loc4 Loc4b DoubleNull
open ReadyD179 ZClass Znorm186 GtCt14 Loc4Tame157 BdBondi Cext206 Flat
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node CTX-NEAR, fact collection:
the actual normalized MT2(a,b), finite Z₂, cone Y membership, and barred
third-radius sup bound, in the exact carriers used by GC. -/
theorem ctxNear_levelTwo_facts {Λ R a K u₁ ℓ α z₁ : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (ha : 0 ≤ a) (hα : 1/2 < α ∧ α < 1)
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1)
    (hsub : centreTriangle u₁ (u₁+ℓ) ⊆ lowerRegion a D)
    (hfin : modelTopTwo α (centreTriangle u₁ (u₁+ℓ)) Ω r φ < ⊤)
    (hz : (levelOneSize α (deltaJ u₁ (cnConeLength r u₁ ℓ)) (cnTriple Ω r φ u₁ ℓ) : EReal) ≤ (z₁ : EReal))
    (hw : 2*K*ℓ ≤ mt2Delta (α-1/2) (cA α) (4+gtCtAb2Ca α+gtCtAb2CM α)
      (kappaWitness K |geometryBound K a (|Λ|)| |Λ|) z₁) :
    let δ := cnConeLength r u₁ ℓ
    let F := fun t => cnField r u₁ ℓ φ (t,t)
    let Scn := (fC2Norm u₁ δ F + etaJ u₁ δ α 2 F) + (zTwoCn α Ω r φ u₁ ℓ).toReal
    (Scn ≤ 2*(1+cA α)*(4+gtCtAb2Ca α+gtCtAb2CM α)*
      YClass.yNorm α δ (cnConeData r φ u₁ ℓ)+1) ∧
    (topCn Ω r φ u₁ ℓ ≤ 2*Scn+30*(kappaWitness K |geometryBound K a (|Λ|)| |Λ|)^5) ∧
    zTwoCn α Ω r φ u₁ ℓ ≠ ⊤ ∧
    YClass.MemY α δ (cnConeData r φ u₁ ℓ) ∧
    supNorm1 (Icc u₁ (u₁+δ))
      (iteratedDerivWithin 3 (fun vb => cnField r u₁ ℓ r (u₁,vb)) (Icc u₁ (u₁+δ))) ≤
      ENNReal.ofReal (topCn Ω r φ u₁ ℓ) := by
  dsimp only
  obtain ⟨hMa,hMb,-⟩ := ctxNear_levelTwo_of_model hΛ ha hα hdev hb hℓ hℓ1 hsub hfin hz hw
  obtain ⟨hlen,htri,-,-⟩ := ctxGc_normalizedClass hΛ hdev hℓ hsub
  have hE : rhoTDomain (cnNullDomain r u₁ ℓ) = deltaJ u₁ (cnConeLength r u₁ ℓ) := by
    rw [htri]; exact C3Gauge.loc4Gauge_deltaJ _ _
  have hzeq : zTwoCn α Ω r φ u₁ ℓ =
      zTwo α (deltaJ u₁ (cnConeLength r u₁ ℓ)) (cnTriple Ω r φ u₁ ℓ) := by
    unfold zTwoCn CtxSmall.levelTwoSize zTwo
    rw [weightedSize_eq_zTop, weightedSize_eq_zTop, weightedSize_eq_zTop, hE]
  have hTeq : topCn Ω r φ u₁ ℓ =
      topTripleNorm 2 (deltaJ u₁ (cnConeLength r u₁ ℓ)) (cnTriple Ω r φ u₁ ℓ) :=
    congrArg (fun S => topTripleNorm 2 S (cnTriple Ω r φ u₁ ℓ)) hE
  have hδ1 := (ctxNear_normalizedWidth_small hdev hb hℓ hsub hw).trans (min_le_left _ _)
  have hZ := (ctxNear_normalizedTwo_finite hΛ ha hα hdev hb hℓ hℓ1 hsub hfin hδ1).1
  obtain ⟨hmemY,-,-⟩ := ctxGc_normalizedCone_memY_of_topTwo hΛ hα hdev hℓ hsub hfin
  have htrace := ctxNear_coneTrace_eq hdev hℓ (fun p hp => (hsub hp).2.2.2)
  refine ⟨?_, ?_, ?_, hmemY, ?_⟩
  · rw [hzeq, ← htrace]; exact hMa
  · rw [hTeq, hzeq]; exact hMb
  · rw [hzeq]; exact hZ.ne
  · apply iSup₂_le
    intro w hw
    exact ENNReal.ofReal_le_ofReal (Gc226.coneBar_third_le_topCn hΛ hdev hℓ hsub w hw)

/-- Graph node CTX-NEAR, actual normalized
MT1 and cone-class facts in exactly the GC carriers. -/
theorem ctxNear_levelOne_facts {Λ R a K u₁ ℓ α : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (ha : 0 ≤ a) (hα : 1/2 < α ∧ α < 1)
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1)
    (hsub : centreTriangle u₁ (u₁+ℓ) ⊆ lowerRegion a D)
    (hw : 2*K*ℓ ≤ deltaM1 α (kappaWitness K |geometryBound K a (|Λ|)| |Λ|)) :
    let δ := cnConeLength r u₁ ℓ
    let F := fun t => cnField r u₁ ℓ φ (t,t)
    (0 < δ) ∧
    YClass.MemY1 α ℓ (modelConeData φ u₁) ∧
    YClass.MemY1 α δ (cnConeData r φ u₁ ℓ) ∧
    (GAb1.sourceC1HolderNorm (α-1/2) δ (fun x => F (u₁+x)) ≤
      2*GAb1.ctxAb1CA α*GAb1.sourceY1Norm α δ (cnConeData r φ u₁ ℓ)+1) ∧
    zOneCn α Ω r φ u₁ ℓ ≤ ENNReal.ofReal
      (2*cA α*GAb1.sourceC1HolderNorm (α-1/2) δ (fun x => F (u₁+x))+1) := by
  dsimp only
  have hMT := Cext206.ctxNear_levelOne hΛ ha hα hdev hb hℓ hℓ1 hsub hw
  obtain ⟨hlen,htri,-,-⟩ := ctxGc_normalizedClass hΛ hdev hℓ hsub
  obtain ⟨hmodel,hbar,-,-⟩ := ctxGc_cone_data_levelOne_class hΛ hα.1 hα.2 hdev hℓ hsub
  have hE : rhoTDomain (cnNullDomain r u₁ ℓ) = deltaJ u₁ (cnConeLength r u₁ ℓ) := by
    rw [htri]; exact C3Gauge.loc4Gauge_deltaJ _ _
  have htrace := ctxNear_coneTrace_eq hdev hℓ (fun p hp => (hsub hp).2.2.2)
  refine ⟨hlen,hmodel,hbar,?_,?_⟩
  · rw [← htrace]; exact hMT.1
  · unfold zOneCn
    rw [hE]; exact hMT.2

end CriticalCollapse.Near256

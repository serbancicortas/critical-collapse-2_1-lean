module

public import CriticalCollapse.Proofs.Cext206.UniformOne
public import CriticalCollapse.Proofs.Cext206.NearModel

@[expose] public section
namespace CriticalCollapse.Cext206
open Set CentreExt CextO2 CtxGs187 Ctx202 CtxSmall3 CtxSmall Loc4 Loc4b DoubleNull
open ReadyD179 ZClass Znorm186 GtCt14 Loc4Tame157 Abel Flat GAb1 BdBondi
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node CTX-NEAR, uniform normalized level-two analytic estimate
: the model top₁ cap P fixes z₁ and a positive
model width before every development, vertex and field. On all such
triangles, actual model top₂ finiteness suffices for all three MT2
clauses. The entire level-one, gauge/trace and qualitative-finiteness
input chain is discharged; the final model top₂ conversion remains separate. -/
theorem ctxNear_uniform_normalized_levelTwo (K M a α L P : ℝ)
    (hK : 1 ≤ K) (hM : 0 ≤ M) (ha : 0 ≤ a) (hP : 0 ≤ P)
    (hα : 1/2 < α ∧ α < 1) :
    ∃ ℓ₀ z₁ : ℝ, 0 < ℓ₀ ∧ ℓ₀ ≤ 1 ∧ 0 ≤ z₁ ∧
      ∀ (Λ R : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ))
        (Ω r φ : ℝ × ℝ → ℝ) (c ℓ : ℝ),
        Λ < 0 → |Λ| = L → IsDevelopment 2 Λ R d D Ω r φ →
        LowerBounds K (lowerRegion a D) D Ω r φ →
        YClass.MemY α R d → YClass.yNorm α R d ≤ M →
        0 < ℓ → ℓ ≤ ℓ₀ → centreTriangle c (c+ℓ) ⊆ lowerRegion a D →
        topOne α (rhoTDomain (centreTriangle c (c+ℓ)))
          (pullbackRhoT (fun p => Real.log (Ω p))) (pullbackRhoT r) (pullbackRhoT φ) ≤ ENNReal.ofReal P →
        CextO.topTwo α (rhoTDomain (centreTriangle c (c+ℓ)))
          (pullbackRhoT (fun p => Real.log (Ω p))) (pullbackRhoT r) (pullbackRhoT φ) < ⊤ →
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
  obtain ⟨z₁,hz,hOne⟩ := ctxNear_uniform_levelOne K M a α L P hK hM ha hP hα
  let k := kappaWitness K |geometryBound K a L| L
  let w₁ := deltaM1 α k
  let w₂ := mt2Delta (α-1/2) (cA α) (4+gtCtAb2Ca α+gtCtAb2CM α) k z₁
  let w := min 1 (min w₁ w₂)
  let ℓ₀ := w/(2*K)
  have hk1 : 1 ≤ k := le_max_left _ _
  have hk : 0 < k := by linarith
  have hK0 : 0 < K := by linarith
  have hA1 : 0 < ctxAb1CA α := (ctxAb1_constants_nonneg hα).2.2
  have hden : 0 < 1-α := by linarith [hα.2]
  have hCA : 0 < cA α := by unfold cA; positivity
  have hw₁ : 0 < w₁ := by dsimp [w₁,deltaM1]; positivity
  obtain ⟨ha2,hm2⟩ := Mt2Fix201.ab2_constants_nonneg hα.1
  have hA2 : 0 < 4+gtCtAb2Ca α+gtCtAb2CM α := by linarith
  have hw₂ : 0 < w₂ := ctxMt2_threshold_pos hk1 hz hCA.le hA2 (by linarith [hα.2])
  have hw : 0 < w := lt_min (by norm_num) (lt_min hw₁ hw₂)
  have hℓ₀ : 0 < ℓ₀ := div_pos hw (by positivity)
  have hℓ₀1 : ℓ₀ ≤ 1 := (div_le_one (by positivity : 0 < 2*K)).mpr
    ((min_le_left _ _).trans (by linarith : (1:ℝ) ≤ 2*K))
  refine ⟨ℓ₀,z₁,hℓ₀,hℓ₀1,hz,?_⟩
  intro Λ R d D Ω r φ c ℓ hΛ hL hdev hb hd hNorm hℓ hwidth hsub hTop hfin
  have hℓ1 : ℓ ≤ 1 := hwidth.trans hℓ₀1
  have hmodelWidth : 2*K*ℓ ≤ w := by
    have hh := (le_div_iff₀ (by positivity : 0 < 2*K)).mp hwidth
    nlinarith
  have hw1 : 2*K*ℓ ≤ min 1 (deltaM1 α (kappaWitness K |geometryBound K a L| L)) :=
    le_min (hmodelWidth.trans (min_le_left _ _))
      (hmodelWidth.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hOneBound := hOne Λ R d D Ω r φ c ℓ hΛ hL hdev hb hd hNorm hℓ hℓ1 hsub hTop hw1
  have hw2 : 2*K*ℓ ≤ mt2Delta (α-1/2) (cA α) (4+gtCtAb2Ca α+gtCtAb2CM α)
      (kappaWitness K |geometryBound K a (|Λ|)| |Λ|) z₁ := by
    rw [hL]
    exact hmodelWidth.trans ((min_le_right _ _).trans (min_le_right _ _))
  exact ctxNear_levelTwo_of_model hΛ ha hα hdev hb hℓ hℓ1 hsub hfin hOneBound hw2

end CriticalCollapse.Cext206

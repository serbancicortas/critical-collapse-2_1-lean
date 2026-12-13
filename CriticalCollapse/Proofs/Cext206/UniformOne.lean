module

public import CriticalCollapse.Proofs.Cext206.ConeOneUniform
public import CriticalCollapse.Proofs.Cext206.ModelOneData
public import CriticalCollapse.Proofs.Cext206.OneBound

@[expose] public section
namespace CriticalCollapse.Cext206
open Set CentreExt CextO2 CtxGs187 Ctx202 CtxSmall CtxSmall3 Loc4 Loc4b BdBondi
open ReadyD179 ZClass GAb1
open scoped ENNReal

/-- Graph node CTX-NEAR, the uniform Z₁ producer for MT2
: a model top₁ cap P gives a single normalized
Z₁ cap z₁ fixed from (K,M,a,α,|Λ|), before every development, field,
vertex and triangle. The full first-order cone conversion and actual
MT1 application are discharged. The source model top₁ cap is the
level-one persistence output, and contains no second-order information. -/
theorem ctxNear_uniform_levelOne (K M a α L P : ℝ)
    (hK : 1 ≤ K) (hM : 0 ≤ M) (ha : 0 ≤ a) (hP : 0 ≤ P)
    (hα : 1/2 < α ∧ α < 1) :
    ∃ z₁ : ℝ, 0 ≤ z₁ ∧
      ∀ (Λ R : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ))
        (Ω r φ : ℝ × ℝ → ℝ) (c ℓ : ℝ),
        Λ < 0 → |Λ| = L → IsDevelopment 2 Λ R d D Ω r φ →
        LowerBounds K (lowerRegion a D) D Ω r φ →
        YClass.MemY α R d → YClass.yNorm α R d ≤ M →
        0 < ℓ → ℓ ≤ 1 → centreTriangle c (c+ℓ) ⊆ lowerRegion a D →
        topOne α (rhoTDomain (centreTriangle c (c+ℓ)))
          (pullbackRhoT (fun p => Real.log (Ω p))) (pullbackRhoT r) (pullbackRhoT φ) ≤ ENNReal.ofReal P →
        2*K*ℓ ≤ min 1 (deltaM1 α (kappaWitness K |geometryBound K a L| L)) →
        (levelOneSize α (deltaJ c (cnConeLength r c ℓ)) (cnTriple Ω r φ c ℓ) : EReal) ≤ (z₁ : EReal) := by
  obtain ⟨C,hC,hconv⟩ := ctxGc_coneYOne_uniform K a L α hK ha hα
  let H := C*(2*(M+a*K+2*K+P))
  let z₁ := 2*cA α*(2*ctxAb1CA α*H+1)+1
  have hK0 : 0 ≤ K := by linarith
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hA : 0 ≤ ctxAb1CA α := (ctxAb1_constants_nonneg hα).2.2.le
  have hden : 0 < 1-α := by linarith [hα.2]
  have hCA : 0 ≤ cA α := by unfold cA; positivity
  have hz : 0 ≤ z₁ := by dsimp [z₁]; positivity
  refine ⟨z₁,hz,?_⟩
  intro Λ R d D Ω r φ c ℓ hΛ hL hdev hb hd hNorm hℓ hℓ1 hsub hTop hw
  have hmodel := ctxNear_modelCone_one_bound hα.1 hM hP ha hdev hb hd hNorm hℓ hsub hTop
  have hcone := (hconv Λ R d D Ω r φ c ℓ hΛ hL hdev hb hℓ hℓ1 hsub
    (hw.trans (min_le_left _ _))).trans (mul_le_mul_of_nonneg_left hmodel hC.le)
  have hw1 : 2*K*ℓ ≤ deltaM1 α (kappaWitness K |geometryBound K a (|Λ|)| |Λ|) := by
    simpa only [hL] using hw.trans (min_le_right _ _)
  exact ctxNear_levelOne_bound_of_cone hΛ ha hα hdev hb hℓ hℓ1 hsub hcone hw1

end CriticalCollapse.Cext206

module

public import CriticalCollapse.Proofs.Cext206.NearOne
public import CriticalCollapse.Proofs.Cext206.ConeTrace

@[expose] public section
namespace CriticalCollapse.Cext206
open Set CentreExt CextO2 CtxGs187 Ctx202 CtxSmall3 CtxSmall Loc4 Loc4b
open ReadyD179 ZClass GtCt14 YClass GAb1
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node CTX-NEAR, the source level-one-to-level-two bridge
: a bound H for the actual normalized Y¹ cone
norm gives the explicit real Z₁ bound used by MT2. Its coefficient uses
only α and H; no second-order norm or solution-dependent width enters.
The cone comparison needed to bound H by model data is a separate producer. -/
theorem ctxNear_levelOne_bound_of_cone {Λ R a K c ℓ α H : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (ha : 0 ≤ a) (hα : 1/2 < α ∧ α < 1)
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hb : BdBondi.LowerBounds K (BdBondi.lowerRegion a D) D Ω r φ)
    (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1)
    (hsub : centreTriangle c (c+ℓ) ⊆ BdBondi.lowerRegion a D)
    (hcone : sourceY1Norm α (cnConeLength r c ℓ) (cnConeData r φ c ℓ) ≤ H)
    (hw : 2*K*ℓ ≤ deltaM1 α (kappaWitness K |BdBondi.geometryBound K a (|Λ|)| |Λ|)) :
    (levelOneSize α (deltaJ c (cnConeLength r c ℓ)) (cnTriple Ω r φ c ℓ) : EReal) ≤
      ((2*cA α*(2*ctxAb1CA α*H+1)+1 : ℝ) : EReal) := by
  have hQD : centreTriangle c (c+ℓ) ⊆ D := fun p hp => (hsub hp).2.2.2
  rw [← ctxNear_coneTrace_eq hdev hℓ hQD] at hcone
  have hH : 0 ≤ H := (add_nonneg (add_nonneg YClass.supNorm_nonneg YClass.supNorm_nonneg)
    YClass.wSemi_nonneg).trans hcone
  have hA : 0 ≤ ctxAb1CA α := (ctxAb1_constants_nonneg hα).2.2.le
  have hden : 0 < 1-α := by linarith [hα.2]
  have hCA : 0 ≤ cA α := by unfold cA; positivity
  have hs := ctxNear_levelOne hΛ ha hα hdev hb hℓ hℓ1 hsub hw
  have hF := hs.1.trans (add_le_add (mul_le_mul_of_nonneg_left hcone (by positivity : 0 ≤ 2*ctxAb1CA α)) le_rfl)
  have hz := hs.2.trans (ENNReal.ofReal_le_ofReal (add_le_add
    (mul_le_mul_of_nonneg_left hF (by positivity : 0 ≤ 2*cA α)) le_rfl))
  have hz0 : 0 ≤ 2*cA α*(2*ctxAb1CA α*H+1)+1 := by positivity
  have he := EReal.coe_ennreal_le_coe_ennreal_iff.mpr hz
  simpa only [EReal.coe_ennreal_ofReal,max_eq_left (by exact_mod_cast hz0)] using he

end CriticalCollapse.Cext206

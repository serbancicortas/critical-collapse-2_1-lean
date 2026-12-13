module

public import CriticalCollapse.Proofs.Near256.LevelOne

@[expose] public section
namespace CriticalCollapse.Near256
open Set CentreExt CextO CextO2 CtxGs187 Ctx202 CtxSmall3 CtxSmall Loc4 Loc4b DoubleNull
open ReadyD179 ZClass Znorm186 GtCt14 Loc4Tame157 BdBondi Cext206 Flat GAb1
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node CTX-NEAR / CTX-PERS:
the general MT1/GC triangle bound from the actual model cone datum and
radius second-derivative seminorm. It includes the initial-cone base case. -/
theorem ctxNear_triangle_one (K a L α : ℝ)
    (hK : 1 ≤ K) (ha : 0 ≤ a) (hα : 1/2 < α ∧ α < 1) :
    ∃ C_T : ℝ, 0 < C_T ∧
    ∀ (Λ R u ℓ H : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      Λ < 0 → |Λ| = L → IsDevelopment 2 Λ R d D Ω r φ →
      LowerBounds K (lowerRegion a D) D Ω r φ →
      0 < ℓ → ℓ ≤ 1 → 0 ≤ H → centreTriangle u (u+ℓ) ⊆ lowerRegion a D →
      2*K*ℓ ≤ deltaM1 α (kappaWitness K |geometryBound K a L| L) →
      coneYOneSize α ℓ (modelConeData φ u) ≤ ENNReal.ofReal H →
      holderSemi1 (α-1/2) (Icc u (u+ℓ))
        (iteratedDerivWithin 2 (fun v => r (u,v)) (Icc u (u+ℓ))) ≤ ENNReal.ofReal H →
      modelTopOne α (centreTriangle u (u+ℓ)) Ω r φ ≤ ENNReal.ofReal C_T*(1+ENNReal.ofReal H) := by
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hAB : 0 ≤ ctxAb1CA α := (ctxAb1_constants_nonneg hα).2.2.le
  have hCA : 0 ≤ cA α := by
    unfold cA; exact add_nonneg (by norm_num) (div_nonneg (by norm_num) (by linarith only [hα.2]))
  obtain ⟨c,C,-,hC,hGC⟩ := Gc229.ctxGc_gaugeConversion K a L α hKpos ha hα.1 hα.2
  let C_T := C*(1+(2*cA α*(2*ctxAb1CA α*C*(1+0+54)+1)+1)+
      C*(1+(0+54)+(2*cA α*(2*ctxAb1CA α*C*(1+0+54)+1)+1)))
  refine ⟨C_T,ctxNear_levelOne_constant_pos hC hCA hAB (by norm_num : (0:ℝ) ≤ 0),?_⟩
  intro Λ R u ℓ H d D Ω r φ hΛ hL hdev hb hℓ hℓ1 hH hsub hw hY hR
  have hw' : 2*K*ℓ ≤ deltaM1 α (kappaWitness K |geometryBound K a (|Λ|)| |Λ|) := by
    rw [hL]; exact hw
  obtain ⟨hlen,hmodel,hbar,hMt,hZ⟩ := ctxNear_levelOne_facts hΛ ha hα hdev hb hℓ hℓ1 hsub hw'
  obtain ⟨⟨-,-,hΨ,-⟩,⟨hT,-⟩,⟨hc,-⟩,-⟩ := hGC Λ R d D Ω r φ u ℓ hΛ hL hdev hb hℓ hℓ1 hsub
  have hHb := ctxNear_coneBar_second_holder hα.1.le hΛ hdev hℓ hsub
  let y := sourceY1Norm α ℓ (modelConeData φ u)
  let yc := sourceY1Norm α (cnConeLength r u ℓ) (cnConeData r φ u ℓ)
  have hy0 : 0 ≤ y := add_nonneg (add_nonneg YClass.supNorm_nonneg YClass.supNorm_nonneg) YClass.wSemi_nonneg
  have heY : coneYOneSize α ℓ (modelConeData φ u) = ENNReal.ofReal y := coneYOneSize_eq hℓ hmodel
  have heYc : coneYOneSize α (cnConeLength r u ℓ) (cnConeData r φ u ℓ) = ENNReal.ofReal yc := coneYOneSize_eq hlen hbar
  have hyH : y ≤ H := by rw [heY] at hY; exact (ENNReal.ofReal_le_ofReal_iff hH).mp hY
  have hy : y ≤ 0+54*H := hyH.trans (by linarith only [hH])
  have hR' : holderSemi1 (α-1/2) (Icc u (u+ℓ))
      (iteratedDerivWithin 2 (fun v => r (u,v)) (Icc u (u+ℓ))) ≤ ENNReal.ofReal (0+54*H) :=
    hR.trans (ENNReal.ofReal_le_ofReal (by linarith only [hH]))
  have hcR : yc ≤ C*(1+y) := by
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC.le (add_nonneg zero_le_one hy0))).mp
    rw [ENNReal.ofReal_mul hC.le,ENNReal.ofReal_add zero_le_one hy0,ENNReal.ofReal_one,← heY,← heYc]
    exact hc
  exact ctxNear_levelOne_conversion hC hCA hAB (by norm_num : (0:ℝ) ≤ 0) hH hy hcR hMt hZ hR' hHb hΨ hT

end CriticalCollapse.Near256

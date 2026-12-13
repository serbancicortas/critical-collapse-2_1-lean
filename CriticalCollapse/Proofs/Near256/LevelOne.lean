module

public import CriticalCollapse.Proofs.Gc229.Root
public import CriticalCollapse.Proofs.Near256.Facts
public import CriticalCollapse.Proofs.Near256.ConeHolder
public import CriticalCollapse.Proofs.Near256.SegmentOne
public import CriticalCollapse.Proofs.Near256.OneConversion

@[expose] public section
namespace CriticalCollapse.Near256
open Set CentreExt CextO CextO2 CtxGs187 Ctx202 CtxSmall3 CtxSmall Loc4 Loc4b DoubleNull
open ReadyD179 ZClass Znorm186 GtCt14 Loc4Tame157 BdBondi Cext206 Flat GAb1
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node CTX-NEAR: the
unconditional level-one near-triangle estimate, with constants fixed
before the development, fields and triangle. No top₂ finiteness enters. -/
theorem ctxNear_levelOne (K M a L α : ℝ)
    (hK : 1 ≤ K) (hM : 0 ≤ M) (ha : 0 < a) (hα : 1/2 < α ∧ α < 1) :
    ∃ c C_T : ℝ, 0 < c ∧ 0 < C_T ∧
    ∀ (Λ R τ ε : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      Λ < 0 → |Λ| = L → a ≤ 2*R → 0 < ε → 3*ε < τ → τ < a →
      IsDevelopment 2 Λ R d D Ω r φ → YClass.MemY α R d → YClass.yNorm α R d ≤ M →
      centreTriangle 0 a \ {(a,a)} ⊆ D → LowerBounds K (lowerRegion a D) D Ω r φ →
      3*ε ≤ c*deltaM1 α (kappaWitness K |geometryBound K a L| L) →
      modelTopOne α (nearTriangle ε τ) Ω r φ ≤ ENNReal.ofReal C_T *
        (1+truncatedTopOne α (τ-ε) Ω r φ+modelTopOne α (farBand ε τ) Ω r φ) := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hlow : 0 ≤ M+a*K+K := add_nonneg (add_nonneg hM (mul_nonneg ha.le hK0)) hK0
  have hAB : 0 ≤ ctxAb1CA α := (ctxAb1_constants_nonneg hα).2.2.le
  have hCA : 0 ≤ cA α := by unfold cA; exact add_nonneg (by norm_num) (div_nonneg (by norm_num) (by linarith only [hα.2]))
  obtain ⟨c,C,-,hC,hGC⟩ := Gc229.ctxGc_gaugeConversion K a L α hKpos ha.le hα.1 hα.2
  obtain ⟨C_T,hCTdef⟩ : ∃ C_T : ℝ, C_T = C*(1+(2*cA α*(2*ctxAb1CA α*C*(1+(M+a*K+K)+54)+1)+1)+
      C*(1+((M+a*K+K)+54)+(2*cA α*(2*ctxAb1CA α*C*(1+(M+a*K+K)+54)+1)+1))) := ⟨_,rfl⟩
  have hCT : 0 < C_T := by
    rw [hCTdef]; exact ctxNear_levelOne_constant_pos hC hCA hAB hlow
  refine ⟨1/(2*K),C_T,div_pos (by norm_num) (mul_pos (by norm_num) hKpos),hCT,?_⟩
  intro Λ R τ ε d D Ω r φ hΛ hL _ hε hτ hτa hdev hd hNorm hfill hb hw
  obtain ⟨u,hu⟩ : ∃ u : ℝ, u = τ-3*ε := ⟨_,rfl⟩
  obtain ⟨ℓ,hℓdef⟩ : ∃ ℓ : ℝ, ℓ = 3*ε := ⟨_,rfl⟩
  have hℓ : 0 < ℓ := by rw [hℓdef]; linarith only [hε]
  have hsum : u+ℓ = τ := by rw [hu,hℓdef]; ring
  have h2K : 2*K*(1/(2*K)) = 1 := mul_one_div_cancel (mul_ne_zero (by norm_num) hKpos.ne')
  have hwidth : 2*K*ℓ ≤ deltaM1 α (kappaWitness K |geometryBound K a L| L) := by
    have hh := mul_le_mul_of_nonneg_left hw (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hK0)
    rw [← mul_assoc (2*K) (1/(2*K)),h2K,one_mul,← hℓdef] at hh
    exact hh
  have hδ1 : deltaM1 α (kappaWitness K |geometryBound K a L| L) ≤ 1 :=
    (min_le_left _ _).trans (min_le_left _ _)
  have hℓ1 : ℓ ≤ 1 := by
    nlinarith only [hwidth.trans hδ1,mul_nonneg (sub_nonneg.mpr hK) hℓ.le]
  have hsub : centreTriangle u (u+ℓ) ⊆ lowerRegion a D := by
    intro p hp
    apply truncatedTriangle_subset_lowerRegion hdev hfill hτa
    exact ⟨by rw [hu] at hp; linarith only [hp.1,hτ],hp.2.1,by rw [← hsum]; exact hp.2.2⟩
  have hwidth' : 2*K*ℓ ≤ deltaM1 α (kappaWitness K |geometryBound K a (|Λ|)| |Λ|) := by
    rw [hL]; exact hwidth
  obtain ⟨hlen,hmodel,hbar,hMt,hZ⟩ := ctxNear_levelOne_facts hΛ ha.le hα hdev hb hℓ hℓ1 hsub hwidth'
  obtain ⟨⟨-,-,hΨ,-⟩,⟨hT,-⟩,⟨hc,-⟩,-⟩ := hGC Λ R d D Ω r φ u ℓ hΛ hL hdev hb hℓ hℓ1 hsub
  have hHb := ctxNear_coneBar_second_holder hα.1.le hΛ hdev hℓ hsub
  rw [hsum] at hΨ hT
  have hnear : nearTriangle ε τ = centreTriangle u τ := by rw [hu]; rfl
  rw [hnear]
  by_cases hW : truncatedTopOne α (τ-ε) Ω r φ+modelTopOne α (farBand ε τ) Ω r φ = ⊤
  · rw [add_assoc,hW,add_top,ENNReal.mul_top (ENNReal.ofReal_pos.mpr hCT).ne']
    exact le_top
  obtain ⟨P,hPdef⟩ : ∃ P : ℝ, P =
      (truncatedTopOne α (τ-ε) Ω r φ+modelTopOne α (farBand ε τ) Ω r φ).toReal := ⟨_,rfl⟩
  have hP : 0 ≤ P := by rw [hPdef]; exact ENNReal.toReal_nonneg
  have heP : ENNReal.ofReal P = truncatedTopOne α (τ-ε) Ω r φ+modelTopOne α (farBand ε τ) Ω r φ := by
    rw [hPdef]; exact ENNReal.ofReal_toReal hW
  have hseg := ctxNear_segment_one_of_bounds hdev hb hd hNorm hfill hM hK0 ha.le hP hα.1 hε hτ hτa
    (show modelTopOne α (centreTriangle 0 (τ-ε)) Ω r φ ≤ ENNReal.ofReal P by rw [heP]; exact le_self_add)
    (show modelTopOne α (farBand ε τ) Ω r φ ≤ ENNReal.ofReal P by rw [heP]; exact le_add_self)
  rw [← hu,← hℓdef] at hseg
  obtain ⟨y,hydef⟩ : ∃ y : ℝ, y = sourceY1Norm α ℓ (modelConeData φ u) := ⟨_,rfl⟩
  obtain ⟨yc,hycdef⟩ : ∃ yc : ℝ, yc = sourceY1Norm α (cnConeLength r u ℓ) (cnConeData r φ u ℓ) := ⟨_,rfl⟩
  have hy0 : 0 ≤ y := by
    rw [hydef]; exact add_nonneg (add_nonneg YClass.supNorm_nonneg YClass.supNorm_nonneg) YClass.wSemi_nonneg
  have heY : coneYOneSize α ℓ (modelConeData φ u) = ENNReal.ofReal y := by
    rw [hydef]; exact coneYOneSize_eq hℓ hmodel
  have heYc : coneYOneSize α (cnConeLength r u ℓ) (cnConeData r φ u ℓ) = ENNReal.ofReal yc := by
    rw [hycdef]; exact coneYOneSize_eq hlen hbar
  have hy : y ≤ (M+a*K+K)+54*P := by
    apply (ENNReal.ofReal_le_ofReal_iff (add_nonneg hlow (mul_nonneg (by norm_num) hP))).mp
    rw [← heY]; exact le_self_add.trans hseg
  have hH : holderSemi1 (α-1/2) (Icc u τ)
      (iteratedDerivWithin 2 (fun v => r (u,v)) (Icc u τ)) ≤ ENNReal.ofReal ((M+a*K+K)+54*P) :=
    le_add_self.trans hseg
  have hcR : yc ≤ C*(1+y) := by
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC.le (add_nonneg zero_le_one hy0))).mp
    rw [ENNReal.ofReal_mul hC.le,ENNReal.ofReal_add zero_le_one hy0,ENNReal.ofReal_one,← heY,← heYc]
    exact hc
  obtain ⟨f,hfdef⟩ : ∃ f : ℝ, f = sourceC1HolderNorm (α-1/2) (cnConeLength r u ℓ)
      (fun x => cnField r u ℓ φ (u+x,u+x)) := ⟨_,rfl⟩
  have hMtR : f ≤ 2*ctxAb1CA α*yc+1 := by rw [hfdef,hycdef]; exact hMt
  have hZR : zOneCn α Ω r φ u ℓ ≤ ENNReal.ofReal (2*cA α*f+1) := by rw [hfdef]; exact hZ
  have hfinal := ctxNear_levelOne_conversion hC hCA hAB hlow hP hy hcR hMtR hZR hH hHb hΨ hT
  rw [← hCTdef] at hfinal
  apply hfinal.trans_eq
  rw [heP,← add_assoc]

end CriticalCollapse.Near256

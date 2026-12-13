module

public import CriticalCollapse.Proofs.CtxHol2.RadiusThirdHolder

@[expose] public section

namespace CriticalCollapse.CtxHol

open Set CentreExt Loc4b ZClass

/-- Graph node CTX-HOL: the
complete radius contribution to the level-two source Holder size, including
pure and mixed words in (rho,t), is affine in the actual S_2 and E_2, with its
constant fixed before all exponents, rectangles and fields. -/
theorem ctxHol_radius_levelTwo (r₀ k : ℝ) (hr₀ : 0 < r₀) :
    ∃ C : ℝ, 0 < C ∧
    ∀ Λ α u₀ u₁ v₀ v₁ : ℝ, u₀ < u₁ → v₀ < v₁ → u₁-u₀ ≤ 1 → v₁-v₀ ≤ 1 →
    1/2 < α → α < 1 → ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
    IsDoubleNullSolution 2 Λ Q Ω2 r φ → BaseBounds Λ r₀ k Q Ω2 r φ →
      c3xHolderDerivativeSize 3 (α-1/2) (rhoTDomain Q) (pullbackRhoT r) ≤
        ENNReal.ofReal C*(1+edgeTwoSup u₀ u₁ v₀ v₁ Ω2 r φ+edgeTwo α u₀ u₁ v₀ v₁ Ω2 r φ) := by
  obtain ⟨Cu,hCu,hU⟩ := ctxHol_radius_third_u_holder r₀ k hr₀
  obtain ⟨Cv,hCv,hV⟩ := ctxHol_radius_third_v_holder r₀ k hr₀
  obtain ⟨Cm,hCm,hM⟩ := ctxHol_radius_mixed_third_inputs r₀ k hr₀
  let B := Cu+Cv+Cm
  have hB : 0 < B := by dsimp [B]; positivity
  have hCuB : Cu ≤ B := by dsimp [B]; linarith
  have hCvB : Cv ≤ B := by dsimp [B]; linarith
  have hCmB : Cm ≤ B := by dsimp [B]; linarith
  refine ⟨16*B,by positivity,?_⟩
  intro Λ α u₀ u₁ v₀ v₁ hu hv huLen hvLen hα0 hα1 Ω2 r φ
  dsimp only
  intro hsol hb
  let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
  let S := edgeTwoSup u₀ u₁ v₀ v₁ Ω2 r φ
  let E := edgeTwo α u₀ u₁ v₀ v₁ Ω2 r φ
  have hSfin : S ≠ ⊤ := (ctxHol_edgeTwoSup_finite hu hv hsol).ne
  have hS0 : 0 ≤ S.toReal := ENNReal.toReal_nonneg
  by_cases hfin : E=⊤
  · change _ ≤ ENNReal.ofReal (16*B)*(1+S+E)
    have hc : ENNReal.ofReal (16*B) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity : 0 < 16*B)).ne'
    simp only [hfin,add_top,ENNReal.mul_top hc,le_top]
  · have hE0 : 0 ≤ E.toReal := ENNReal.toReal_nonneg
    let γ := α-1/2
    let T := 1+S.toReal+E.toReal
    have hT : 0 ≤ T := by dsimp [T]; positivity
    have hγ0 : 0 ≤ γ := by dsimp [γ]; linarith
    have hγ1 : γ ≤ 1 := by dsimp [γ]; linarith
    have he (A : ℝ) (hA : 0 ≤ A) : ENNReal.ofReal (A*T)=ENNReal.ofReal A*(1+S+E) := by
      rw [ENNReal.ofReal_mul hA]
      congr 1
      dsimp [T]
      rw [ENNReal.ofReal_add (by positivity) hE0,ENNReal.ofReal_add (by norm_num) hS0,
        ENNReal.ofReal_one,ENNReal.ofReal_toReal hSfin,ENNReal.ofReal_toReal hfin]
    have hu0 := hU Λ α u₀ u₁ v₀ v₁ hu hv huLen hvLen hα0 hα1 Ω2 r φ hsol hb
    have hv0 := hV Λ α u₀ u₁ v₀ v₁ hu hv huLen hvLen hα0 hα1 Ω2 r φ hsol hb
    change holderSemi γ Q (partialU Q (partialU Q (partialU Q r))) ≤ ENNReal.ofReal Cu*(1+S+E) at hu0
    change holderSemi γ Q (partialV Q (partialV Q (partialV Q r))) ≤ ENNReal.ofReal Cv*(1+S+E) at hv0
    rw [← he Cu hCu.le] at hu0
    rw [← he Cv hCv.le] at hv0
    have hup := ctxHol_pair_of_holder_bound (mul_nonneg hB.le hT)
      (hu0.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCuB hT)))
    have hvp := ctxHol_pair_of_holder_bound (mul_nonneg hB.le hT)
      (hv0.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCvB hT)))
    have hmix := hM Λ γ u₀ u₁ v₀ v₁ hu hv huLen hvLen hγ0 hγ1 Ω2 r φ hsol hb
    have hsmall : Cm*(1+S.toReal) ≤ B*T := mul_le_mul hCmB (by dsimp [T]; linarith) (by positivity) hB.le
    have hrpos : ∀ p ∈ Q, 0 < r p := fun p hp => hr₀.trans_le (hb.2.2.1 p hp)
    have heq := (ctxHol_mixed_equations hsol hrpos).2.2
    have hint := ctxHol_rectangle_closure_interior hu hv
    have hr2 : ContDiffOn ℝ 2 r Q := hsol.2.2.2.1.of_le (by norm_num)
    have hru2 := Calc.contDiffOn_partialU hsol.2.1 (n := 2) hsol.2.2.2.1
    have hrv2 := Calc.contDiffOn_partialV hsol.2.1 (n := 2) hsol.2.2.2.1
    have hrev : EqOn (partialV Q (partialU Q r)) (radiusForcing Λ Ω2 r) Q := by
      intro p hp; rw [Calc.partialV_partialU_comm hsol.2.1 hint hr2 hp,heq hp]
    have hwords : ∀ d : Fin 3 → Bool, ∀ p ∈ Q, ∀ q ∈ Q,
        |((List.ofFn d).foldr (fun b g => pd Q b g) r) p-
          ((List.ofFn d).foldr (fun b g => pd Q b g) r) q| ≤ B*T*zDist p q^γ := by
      intro d p hp q hq
      have huuu := hup p hp q hq
      have hvvv := hvp p hp q hq
      have hUF := ((hmix p hp q hq).1).trans (mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg (zDist_nonneg _ _) _))
      have hVF := ((hmix p hp q hq).2).trans (mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg (zDist_nonneg _ _) _))
      have huuv : |partialU Q (partialU Q (partialV Q r)) p-partialU Q (partialU Q (partialV Q r)) q| ≤ B*T*zDist p q^γ := by
        rw [DoubleNull.partialU_congr heq hp,DoubleNull.partialU_congr heq hq]; exact hUF
      have huvu : |partialU Q (partialV Q (partialU Q r)) p-partialU Q (partialV Q (partialU Q r)) q| ≤ B*T*zDist p q^γ := by
        rw [DoubleNull.partialU_congr hrev hp,DoubleNull.partialU_congr hrev hq]; exact hUF
      have hvuv : |partialV Q (partialU Q (partialV Q r)) p-partialV Q (partialU Q (partialV Q r)) q| ≤ B*T*zDist p q^γ := by
        rw [DoubleNull.partialV_congr heq hp,DoubleNull.partialV_congr heq hq]; exact hVF
      have hvvu : |partialV Q (partialV Q (partialU Q r)) p-partialV Q (partialV Q (partialU Q r)) q| ≤ B*T*zDist p q^γ := by
        rw [DoubleNull.partialV_congr hrev hp,DoubleNull.partialV_congr hrev hq]; exact hVF
      have hvuu : |partialV Q (partialU Q (partialU Q r)) p-partialV Q (partialU Q (partialU Q r)) q| ≤ B*T*zDist p q^γ := by
        rw [Calc.partialV_partialU_comm hsol.2.1 hint hru2 hp,Calc.partialV_partialU_comm hsol.2.1 hint hru2 hq]; exact huvu
      have huvv : |partialU Q (partialV Q (partialV Q r)) p-partialU Q (partialV Q (partialV Q r)) q| ≤ B*T*zDist p q^γ := by
        rw [← Calc.partialV_partialU_comm hsol.2.1 hint hrv2 hp,← Calc.partialV_partialU_comm hsol.2.1 hint hrv2 hq]; exact hvuv
      cases h0 : d 0 <;> cases h1 : d 1 <;> cases h2 : d 2 <;> first
        | simpa [Q,List.ofFn_succ,pd,h0,h1,h2] using huuu
        | simpa [Q,List.ofFn_succ,pd,h0,h1,h2] using hvvv
        | simpa [Q,List.ofFn_succ,pd,h0,h1,h2] using huuv
        | simpa [Q,List.ofFn_succ,pd,h0,h1,h2] using huvu
        | simpa [Q,List.ofFn_succ,pd,h0,h1,h2] using hvuv
        | simpa [Q,List.ofFn_succ,pd,h0,h1,h2] using hvvu
        | simpa [Q,List.ofFn_succ,pd,h0,h1,h2] using hvuu
        | simpa [Q,List.ofFn_succ,pd,h0,h1,h2] using huvv
    have hs := ctxHol_holderSize_of_null_pairs hsol.2.1 3 hsol.2.2.2.1 (mul_nonneg hB.le hT) hγ0 hγ1 hwords
    have hs' : c3xHolderDerivativeSize 3 γ (rhoTDomain Q) (pullbackRhoT r) ≤ ENNReal.ofReal (16*(B*T)) := by
      simpa only [show (2:ℝ)^(3+1)=16 by norm_num] using hs
    rw [← mul_assoc,he (16*B) (by positivity)] at hs'
    exact hs'

end CriticalCollapse.CtxHol

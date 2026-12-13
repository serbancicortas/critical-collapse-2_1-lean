module

public import CriticalCollapse.Proofs.CtxHol2.ScalarSecondHolder
public import CriticalCollapse.Proofs.CtxHol2.ScalarMixedHolder
public import CriticalCollapse.Proofs.CtxHol2.EdgeHolder
public import CriticalCollapse.Proofs.CtxHol2.HolderWords

@[expose] public section

namespace CriticalCollapse.CtxHol

open Set CentreExt Loc4b ZClass

/-- Graph node CTX-HOL: the complete
scalar level-two Holder size, including both pure and mixed words in the source
(rho,t) coordinates, is affine in the actual S_2 and E_2. The estimate holds at
every exponent below the edge exponent with the same uniform constant. -/
theorem ctxHol_scalar_levelTwo (r₀ k : ℝ) (hr₀ : 0 < r₀) :
    ∃ C : ℝ, 0 < C ∧
    ∀ Λ α γ u₀ u₁ v₀ v₁ : ℝ, u₀ < u₁ → v₀ < v₁ → u₁-u₀ ≤ 1 → v₁-v₀ ≤ 1 →
    0 ≤ γ → γ ≤ α → α ≤ 1 → ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
    IsDoubleNullSolution 2 Λ Q Ω2 r φ → BaseBounds Λ r₀ k Q Ω2 r φ →
      c3xHolderDerivativeSize 2 γ (rhoTDomain Q) (pullbackRhoT φ) ≤ ENNReal.ofReal C*
        (1+edgeTwoSup u₀ u₁ v₀ v₁ Ω2 r φ+edgeTwo α u₀ u₁ v₀ v₁ Ω2 r φ) := by
  obtain ⟨Cu,hCu,hU⟩ := ctxHol_scalar_second_u_holder r₀ k hr₀
  obtain ⟨Cv,hCv,hV⟩ := ctxHol_scalar_second_v_holder r₀ k hr₀
  obtain ⟨Cm,hCm,hM⟩ := ctxHol_scalar_mixed_second_pairs r₀ k hr₀
  let B := Cu+Cv+Cm
  have hB : 0 < B := by dsimp [B]; positivity
  have hCuB : Cu ≤ B := by dsimp [B]; linarith
  have hCvB : Cv ≤ B := by dsimp [B]; linarith
  have hCmB : Cm ≤ B := by dsimp [B]; linarith
  refine ⟨8*B,by positivity,?_⟩
  intro Λ α γ u₀ u₁ v₀ v₁ hu hv huLen hvLen hγ0 hγα hα1 Ω2 r φ
  dsimp only
  intro hsol hb
  let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
  let S := edgeTwoSup u₀ u₁ v₀ v₁ Ω2 r φ
  let E := edgeTwo α u₀ u₁ v₀ v₁ Ω2 r φ
  have hSfin : S ≠ ⊤ := (ctxHol_edgeTwoSup_finite hu hv hsol).ne
  have hS0 : 0 ≤ S.toReal := ENNReal.toReal_nonneg
  by_cases hfin : E=⊤
  · change _ ≤ ENNReal.ofReal (8*B)*(1+S+E)
    have hc : ENNReal.ofReal (8*B) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity : 0 < 8*B)).ne'
    simp only [hfin,add_top,ENNReal.mul_top hc,le_top]
  · have hE0 : 0 ≤ E.toReal := ENNReal.toReal_nonneg
    have hγ1 : γ ≤ 1 := hγα.trans hα1
    have heU : holderSemi1 α (Icc u₀ u₁) (iteratedDerivWithin 2 (fun u => φ (u,v₀)) (Icc u₀ u₁)) ≤ E :=
      le_self_add.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add)))
    have heV : holderSemi1 α (Icc v₀ v₁) (iteratedDerivWithin 2 (fun v => φ (u₀,v)) (Icc v₀ v₁)) ≤ E :=
      le_add_self.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add)))
    have hedge := ctxHol_edge_holder_pairs hu hv 2 hsol.2.2.2.2.1 hfin heU heV
    simp only [Function.iterate_succ_apply,Function.iterate_zero_apply] at hedge
    have heUlower : ∀ u ∈ Icc u₀ u₁, ∀ u' ∈ Icc u₀ u₁,
        |partialU Q (partialU Q φ) (u,v₀)-partialU Q (partialU Q φ) (u',v₀)| ≤ E.toReal* |u-u'| ^γ := by
      intro u hu u' hu'
      by_cases heq : u=u'
      · subst u'; simp only [sub_self,abs_zero]; positivity
      · have hw : |u-u'| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1,hu.2,hu'.1,hu'.2],by linarith [hu.1,hu.2,hu'.1,hu'.2]⟩
        exact (hedge.1 u hu u' hu').trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr (sub_ne_zero.mpr heq)) hw hγα) hE0)
    have heVlower : ∀ v ∈ Icc v₀ v₁, ∀ v' ∈ Icc v₀ v₁,
        |partialV Q (partialV Q φ) (u₀,v)-partialV Q (partialV Q φ) (u₀,v')| ≤ E.toReal* |v-v'| ^γ := by
      intro v hv v' hv'
      by_cases heq : v=v'
      · subst v'; simp only [sub_self,abs_zero]; positivity
      · have hw : |v-v'| ≤ 1 := abs_le.mpr ⟨by linarith [hv.1,hv.2,hv'.1,hv'.2],by linarith [hv.1,hv.2,hv'.1,hv'.2]⟩
        exact (hedge.2 v hv v' hv').trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr (sub_ne_zero.mpr heq)) hw hγα) hE0)
    let T := 1+S.toReal+E.toReal
    have hT : 0 ≤ T := by dsimp [T]; positivity
    have hu0 := hU Λ γ u₀ u₁ v₀ v₁ hu hv huLen hvLen hγ0 hγ1 Ω2 r φ hsol hb E.toReal hE0 heUlower
    have hv0 := hV Λ γ u₀ u₁ v₀ v₁ hu hv huLen hvLen hγ0 hγ1 Ω2 r φ hsol hb E.toReal hE0 heVlower
    have hup := ctxHol_pair_of_holder_bound (mul_nonneg hB.le hT)
      (hu0.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCuB hT)))
    have hvp := ctxHol_pair_of_holder_bound (mul_nonneg hB.le hT)
      (hv0.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCvB hT)))
    have hmix := hM Λ γ u₀ u₁ v₀ v₁ hu hv huLen hvLen hγ0 hγ1 Ω2 r φ hsol hb
    have hsmall : Cm*(1+S.toReal) ≤ B*T := mul_le_mul hCmB (by dsimp [T]; linarith) (by positivity) hB.le
    have hwords : ∀ d : Fin 2 → Bool, ∀ p ∈ Q, ∀ q ∈ Q,
        |((List.ofFn d).foldr (fun b g => pd Q b g) φ) p-
          ((List.ofFn d).foldr (fun b g => pd Q b g) φ) q| ≤ B*T*zDist p q^γ := by
      intro d p hp q hq
      have huu := hup p hp q hq
      have hvv := hvp p hp q hq
      have huv := ((hmix p hp q hq).1).trans (mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg (zDist_nonneg _ _) _))
      have hvu := ((hmix p hp q hq).2).trans (mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg (zDist_nonneg _ _) _))
      cases h0 : d 0 <;> cases h1 : d 1 <;> first
        | simpa [Q,List.ofFn_succ,pd,h0,h1] using huu
        | simpa [Q,List.ofFn_succ,pd,h0,h1] using hvv
        | simpa [Q,List.ofFn_succ,pd,h0,h1] using huv
        | simpa [Q,List.ofFn_succ,pd,h0,h1] using hvu
    have hs := ctxHol_holderSize_of_null_pairs hsol.2.1 2 hsol.2.2.2.2.1 (mul_nonneg hB.le hT) hγ0 hγ1 hwords
    have he : ENNReal.ofReal (8*(B*T)) = ENNReal.ofReal (8*B)*(1+S+E) := by
      rw [← mul_assoc,ENNReal.ofReal_mul (by positivity)]
      congr 1
      dsimp [T]
      rw [ENNReal.ofReal_add (by positivity) hE0,ENNReal.ofReal_add (by norm_num) hS0,
        ENNReal.ofReal_one,ENNReal.ofReal_toReal hSfin,ENNReal.ofReal_toReal hfin]
    have hs' : c3xHolderDerivativeSize 2 γ (rhoTDomain Q) (pullbackRhoT φ) ≤ ENNReal.ofReal (8*(B*T)) := by
      simpa only [show (2:ℝ)^(2+1)=8 by norm_num] using hs
    rwa [he] at hs'

/-- Graph node CTX-HOL: both pure
second scalar seminorms are affine in the actual S_2 and E_2 at every exponent
below the edge exponent. This supplies the geometric level-two transport inputs. -/
theorem ctxHol_scalar_second_lower_exponent (r₀ k : ℝ) (hr₀ : 0 < r₀) :
    ∃ C : ℝ, 0 < C ∧
    ∀ Λ α γ u₀ u₁ v₀ v₁ : ℝ, u₀ < u₁ → v₀ < v₁ → u₁-u₀ ≤ 1 → v₁-v₀ ≤ 1 →
    0 ≤ γ → γ ≤ α → α ≤ 1 → ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
    IsDoubleNullSolution 2 Λ Q Ω2 r φ → BaseBounds Λ r₀ k Q Ω2 r φ →
      holderSemi γ Q (partialU Q (partialU Q φ)) ≤ ENNReal.ofReal C*
        (1+edgeTwoSup u₀ u₁ v₀ v₁ Ω2 r φ+edgeTwo α u₀ u₁ v₀ v₁ Ω2 r φ) ∧
      holderSemi γ Q (partialV Q (partialV Q φ)) ≤ ENNReal.ofReal C*
        (1+edgeTwoSup u₀ u₁ v₀ v₁ Ω2 r φ+edgeTwo α u₀ u₁ v₀ v₁ Ω2 r φ) := by
  obtain ⟨Cu,hCu,hU⟩ := ctxHol_scalar_second_u_holder r₀ k hr₀
  obtain ⟨Cv,hCv,hV⟩ := ctxHol_scalar_second_v_holder r₀ k hr₀
  let B := Cu+Cv
  have hB : 0 < B := by dsimp [B]; positivity
  have hCuB : Cu ≤ B := by dsimp [B]; linarith
  have hCvB : Cv ≤ B := by dsimp [B]; linarith
  refine ⟨B,hB,?_⟩
  intro Λ α γ u₀ u₁ v₀ v₁ hu hv huLen hvLen hγ0 hγα hα1 Ω2 r φ
  dsimp only
  intro hsol hb
  let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
  let S := edgeTwoSup u₀ u₁ v₀ v₁ Ω2 r φ
  let E := edgeTwo α u₀ u₁ v₀ v₁ Ω2 r φ
  have hSfin : S ≠ ⊤ := (ctxHol_edgeTwoSup_finite hu hv hsol).ne
  have hS0 : 0 ≤ S.toReal := ENNReal.toReal_nonneg
  by_cases hfin : E=⊤
  · have hc : ENNReal.ofReal B ≠ 0 := (ENNReal.ofReal_pos.mpr hB).ne'
    constructor <;> change _ ≤ ENNReal.ofReal B*(1+S+E)
    all_goals simp only [hfin,add_top,ENNReal.mul_top hc,le_top]
  · have hE0 : 0 ≤ E.toReal := ENNReal.toReal_nonneg
    have hγ1 : γ ≤ 1 := hγα.trans hα1
    have heU : holderSemi1 α (Icc u₀ u₁) (iteratedDerivWithin 2 (fun u => φ (u,v₀)) (Icc u₀ u₁)) ≤ E :=
      le_self_add.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add)))
    have heV : holderSemi1 α (Icc v₀ v₁) (iteratedDerivWithin 2 (fun v => φ (u₀,v)) (Icc v₀ v₁)) ≤ E :=
      le_add_self.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add)))
    have hedge := ctxHol_edge_holder_pairs hu hv 2 hsol.2.2.2.2.1 hfin heU heV
    simp only [Function.iterate_succ_apply,Function.iterate_zero_apply] at hedge
    have heUlower : ∀ u ∈ Icc u₀ u₁, ∀ u' ∈ Icc u₀ u₁,
        |partialU Q (partialU Q φ) (u,v₀)-partialU Q (partialU Q φ) (u',v₀)| ≤ E.toReal* |u-u'| ^γ := by
      intro u hu u' hu'
      by_cases heq : u=u'
      · subst u'; simp only [sub_self,abs_zero]; positivity
      · have hw : |u-u'| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1,hu.2,hu'.1,hu'.2],by linarith [hu.1,hu.2,hu'.1,hu'.2]⟩
        exact (hedge.1 u hu u' hu').trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr (sub_ne_zero.mpr heq)) hw hγα) hE0)
    have heVlower : ∀ v ∈ Icc v₀ v₁, ∀ v' ∈ Icc v₀ v₁,
        |partialV Q (partialV Q φ) (u₀,v)-partialV Q (partialV Q φ) (u₀,v')| ≤ E.toReal* |v-v'| ^γ := by
      intro v hv v' hv'
      by_cases heq : v=v'
      · subst v'; simp only [sub_self,abs_zero]; positivity
      · have hw : |v-v'| ≤ 1 := abs_le.mpr ⟨by linarith [hv.1,hv.2,hv'.1,hv'.2],by linarith [hv.1,hv.2,hv'.1,hv'.2]⟩
        exact (hedge.2 v hv v' hv').trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr (sub_ne_zero.mpr heq)) hw hγα) hE0)
    let T := 1+S.toReal+E.toReal
    have hT : 0 ≤ T := by dsimp [T]; positivity
    have hu0 := hU Λ γ u₀ u₁ v₀ v₁ hu hv huLen hvLen hγ0 hγ1 Ω2 r φ hsol hb E.toReal hE0 heUlower
    have hv0 := hV Λ γ u₀ u₁ v₀ v₁ hu hv huLen hvLen hγ0 hγ1 Ω2 r φ hsol hb E.toReal hE0 heVlower
    have he : ENNReal.ofReal (B*T) = ENNReal.ofReal B*(1+S+E) := by
      rw [ENNReal.ofReal_mul hB.le]
      congr 1
      dsimp [T]
      rw [ENNReal.ofReal_add (by positivity) hE0,ENNReal.ofReal_add (by norm_num) hS0,
        ENNReal.ofReal_one,ENNReal.ofReal_toReal hSfin,ENNReal.ofReal_toReal hfin]
    rw [← he]
    exact ⟨hu0.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCuB hT)),
      hv0.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCvB hT))⟩

end CriticalCollapse.CtxHol

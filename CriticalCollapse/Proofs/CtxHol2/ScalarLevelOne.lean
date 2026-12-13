module

public import CriticalCollapse.Proofs.CtxHol2.ScalarHolder
public import CriticalCollapse.Proofs.CtxHol2.ScalarFirstV
public import CriticalCollapse.Proofs.CtxHol2.EdgeHolder
public import CriticalCollapse.Proofs.CtxHol2.LowHolder
public import CriticalCollapse.Proofs.CtxHol2.HolderWords

@[expose] public section

namespace CriticalCollapse.CtxHol

open Set CentreExt Loc4b ZClass

/-- Graph node CTX-HOL: the
complete scalar part of the level-one source size, in (rho,t) coordinates, is
bounded linearly by the actual E_1. Constants precede the exponent, Lambda,
rectangle, solution, and edge data. Infinite edge seminorms are handled explicitly. -/
theorem ctxHol_scalar_levelOne (r₀ k : ℝ) (hr₀ : 0 < r₀) :
    ∃ C : ℝ, 0 < C ∧
    ∀ Λ α u₀ u₁ v₀ v₁ : ℝ, u₀ < u₁ → v₀ < v₁ → u₁-u₀ ≤ 1 → v₁-v₀ ≤ 1 →
    0 ≤ α → α ≤ 1 → ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
    IsDoubleNullSolution 2 Λ Q Ω2 r φ → BaseBounds Λ r₀ k Q Ω2 r φ →
      c3xHolderDerivativeSize 1 α (rhoTDomain Q) (pullbackRhoT φ) ≤
        ENNReal.ofReal C*(1+edgeOne α u₀ u₁ v₀ v₁ Ω2 r φ) := by
  obtain ⟨Mu,Du,hMu,hDu,hU⟩ := ctxHol_scalar_first_u_holder r₀ k hr₀
  obtain ⟨Mv,Dv,hMv,hDv,hV⟩ := ctxHol_scalar_first_v_holder r₀ k hr₀
  let Cu := (1+Mu*Du* |k|+Mu*Du)*Real.exp Mu+(Mu* |k|+Mu)+1
  let Cv := (1+Mv*Dv* |k|+Mv*Dv)*Real.exp Mv+(Mv* |k|+Mv)+1
  let B := Cu+Cv
  have hCu : 0 < Cu := by dsimp [Cu]; positivity
  have hCv : 0 < Cv := by dsimp [Cv]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨4*B,by positivity,?_⟩
  intro Λ α u₀ u₁ v₀ v₁ hu hv huLen hvLen hα0 hα1 Ω2 r φ
  dsimp only
  intro hsol hb
  let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
  let E := edgeOne α u₀ u₁ v₀ v₁ Ω2 r φ
  by_cases hfin : E = ⊤
  · change _ ≤ ENNReal.ofReal (4*B)*(1+E)
    have hc : ENNReal.ofReal (4*B) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity : 0 < 4*B)).ne'
    simp only [hfin,add_top,ENNReal.mul_top hc,le_top]
  · have hE0 : 0 ≤ E.toReal := ENNReal.toReal_nonneg
    have heU : holderSemi1 α (Icc u₀ u₁) (iteratedDerivWithin 1 (fun u => φ (u,v₀)) (Icc u₀ u₁)) ≤ E :=
      le_self_add.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add)))
    have heV : holderSemi1 α (Icc v₀ v₁) (iteratedDerivWithin 1 (fun v => φ (u₀,v)) (Icc v₀ v₁)) ≤ E :=
      le_add_self.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add)))
    have hedge := ctxHol_edge_holder_pairs hu hv 1 (hsol.2.2.2.2.1.of_le (by norm_num)) hfin heU heV
    simp only [Function.iterate_succ_apply,Function.iterate_zero_apply] at hedge
    have hu0 := hU Λ α u₀ u₁ v₀ v₁ hu hv huLen hvLen hα0 hα1 Ω2 r φ hsol hb
      E.toReal hE0 hedge.1
    have hv0 := hV Λ α u₀ u₁ v₀ v₁ hu hv huLen hvLen hα0 hα1 Ω2 r φ hsol hb
      E.toReal hE0 hedge.2
    have hcu : (E.toReal+Mu*Du* |k|+Mu*Du)*Real.exp Mu+(Mu* |k|+Mu) ≤ Cu*(1+E.toReal) := by
      have hh : 0 ≤ E.toReal*((Mu*Du* |k|+Mu*Du)*Real.exp Mu+(Mu* |k|+Mu)+1) := by positivity
      dsimp [Cu]
      nlinarith only [hh,Real.exp_pos Mu]
    have hcv : (E.toReal+Mv*Dv* |k|+Mv*Dv)*Real.exp Mv+(Mv* |k|+Mv) ≤ Cv*(1+E.toReal) := by
      have hh : 0 ≤ E.toReal*((Mv*Dv* |k|+Mv*Dv)*Real.exp Mv+(Mv* |k|+Mv)+1) := by positivity
      dsimp [Cv]
      nlinarith only [hh,Real.exp_pos Mv]
    have hcuB : Cu*(1+E.toReal) ≤ B*(1+E.toReal) :=
      mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (by positivity)
    have hcvB : Cv*(1+E.toReal) ≤ B*(1+E.toReal) :=
      mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (by positivity)
    have hup := ctxHol_pair_of_holder_bound (by positivity : 0 ≤ B*(1+E.toReal))
      (hu0.trans (ENNReal.ofReal_le_ofReal (hcu.trans hcuB)))
    have hvp := ctxHol_pair_of_holder_bound (by positivity : 0 ≤ B*(1+E.toReal))
      (hv0.trans (ENNReal.ofReal_le_ofReal (hcv.trans hcvB)))
    have hwords : ∀ d : Fin 1 → Bool, ∀ p ∈ Q, ∀ q ∈ Q,
        |((List.ofFn d).foldr (fun b g => pd Q b g) φ) p-
          ((List.ofFn d).foldr (fun b g => pd Q b g) φ) q| ≤ B*(1+E.toReal)*zDist p q^α := by
      intro d p hp q hq
      cases hd : d 0
      · simpa [Q,List.ofFn_succ,pd,hd] using hvp p hp q hq
      · simpa [Q,List.ofFn_succ,pd,hd] using hup p hp q hq
    have hpairs := ctxHol_pullback_word_pair_bound hsol.2.1 1
      (hsol.2.2.2.2.1.of_le (by norm_num)) (by positivity : 0 ≤ B*(1+E.toReal)) hα0 hα1 hwords
    have hsource : c3xHolderDerivativeSize 1 α (rhoTDomain Q) (pullbackRhoT φ) ≤
        ENNReal.ofReal (4*B*(1+E.toReal)) := by
      apply iSup_le
      intro d
      apply holderSemi_le_ofReal
      intro p hp q hq _
      simpa only [show (2:ℝ)^(1+1)=4 by norm_num,mul_assoc] using hpairs d p hp q hq
    have he : ENNReal.ofReal (4*B*(1+E.toReal)) = ENNReal.ofReal (4*B)*(1+E) := by
      rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_add (by norm_num) hE0,
        ENNReal.ofReal_one,ENNReal.ofReal_toReal hfin]
    rwa [he] at hsource

/-- Graph node CTX-HOL: the two null
first scalar derivatives have uniform bounds at every exponent below the edge
exponent, using exactly the actual E_1. This supplies beta=alpha-1/2 to the
geometric forcing estimates with no alpha-dependent constant. -/
theorem ctxHol_scalar_first_lower_exponent (r₀ k : ℝ) (hr₀ : 0 < r₀) :
    ∃ C : ℝ, 0 < C ∧
    ∀ Λ α γ u₀ u₁ v₀ v₁ : ℝ, u₀ < u₁ → v₀ < v₁ → u₁-u₀ ≤ 1 → v₁-v₀ ≤ 1 →
    0 ≤ γ → γ ≤ α → α ≤ 1 → ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
    IsDoubleNullSolution 2 Λ Q Ω2 r φ → BaseBounds Λ r₀ k Q Ω2 r φ →
      holderSemi γ Q (partialU Q φ) ≤ ENNReal.ofReal C*(1+edgeOne α u₀ u₁ v₀ v₁ Ω2 r φ) ∧
      holderSemi γ Q (partialV Q φ) ≤ ENNReal.ofReal C*(1+edgeOne α u₀ u₁ v₀ v₁ Ω2 r φ) := by
  obtain ⟨Mu,Du,hMu,hDu,hU⟩ := ctxHol_scalar_first_u_holder r₀ k hr₀
  obtain ⟨Mv,Dv,hMv,hDv,hV⟩ := ctxHol_scalar_first_v_holder r₀ k hr₀
  let Cu := (1+Mu*Du* |k|+Mu*Du)*Real.exp Mu+(Mu* |k|+Mu)+1
  let Cv := (1+Mv*Dv* |k|+Mv*Dv)*Real.exp Mv+(Mv* |k|+Mv)+1
  let B := Cu+Cv
  have hCu : 0 < Cu := by dsimp [Cu]; positivity
  have hCv : 0 < Cv := by dsimp [Cv]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B,hB,?_⟩
  intro Λ α γ u₀ u₁ v₀ v₁ hu hv huLen hvLen hγ0 hγα hα1 Ω2 r φ
  dsimp only
  intro hsol hb
  let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
  let E := edgeOne α u₀ u₁ v₀ v₁ Ω2 r φ
  by_cases hfin : E = ⊤
  · have hc : ENNReal.ofReal B ≠ 0 := (ENNReal.ofReal_pos.mpr hB).ne'
    constructor <;> change _ ≤ ENNReal.ofReal B*(1+E)
    all_goals simp only [hfin,add_top,ENNReal.mul_top hc,le_top]
  · have hE0 : 0 ≤ E.toReal := ENNReal.toReal_nonneg
    have heU : holderSemi1 α (Icc u₀ u₁) (iteratedDerivWithin 1 (fun u => φ (u,v₀)) (Icc u₀ u₁)) ≤ E :=
      le_self_add.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add)))
    have heV : holderSemi1 α (Icc v₀ v₁) (iteratedDerivWithin 1 (fun v => φ (u₀,v)) (Icc v₀ v₁)) ≤ E :=
      le_add_self.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add)))
    have hedge := ctxHol_edge_holder_pairs hu hv 1 (hsol.2.2.2.2.1.of_le (by norm_num)) hfin heU heV
    simp only [Function.iterate_succ_apply,Function.iterate_zero_apply] at hedge
    have hγ1 : γ ≤ 1 := hγα.trans hα1
    have heUlower : ∀ u ∈ Icc u₀ u₁, ∀ u' ∈ Icc u₀ u₁,
        |partialU Q φ (u,v₀)-partialU Q φ (u',v₀)| ≤ E.toReal*|u-u'|^γ := by
      intro u hu u' hu'
      by_cases heq : u=u'
      · subst u'; simp only [sub_self,abs_zero]; positivity
      · have hw : |u-u'| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1,hu.2,hu'.1,hu'.2],by linarith [hu.1,hu.2,hu'.1,hu'.2]⟩
        exact (hedge.1 u hu u' hu').trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr (sub_ne_zero.mpr heq)) hw hγα) hE0)
    have heVlower : ∀ v ∈ Icc v₀ v₁, ∀ v' ∈ Icc v₀ v₁,
        |partialV Q φ (u₀,v)-partialV Q φ (u₀,v')| ≤ E.toReal*|v-v'|^γ := by
      intro v hv v' hv'
      by_cases heq : v=v'
      · subst v'; simp only [sub_self,abs_zero]; positivity
      · have hw : |v-v'| ≤ 1 := abs_le.mpr ⟨by linarith [hv.1,hv.2,hv'.1,hv'.2],by linarith [hv.1,hv.2,hv'.1,hv'.2]⟩
        exact (hedge.2 v hv v' hv').trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr (sub_ne_zero.mpr heq)) hw hγα) hE0)
    have hu0 := hU Λ γ u₀ u₁ v₀ v₁ hu hv huLen hvLen hγ0 hγ1 Ω2 r φ hsol hb
      E.toReal hE0 heUlower
    have hv0 := hV Λ γ u₀ u₁ v₀ v₁ hu hv huLen hvLen hγ0 hγ1 Ω2 r φ hsol hb
      E.toReal hE0 heVlower
    have hcu : (E.toReal+Mu*Du* |k|+Mu*Du)*Real.exp Mu+(Mu* |k|+Mu) ≤ Cu*(1+E.toReal) := by
      have hh : 0 ≤ E.toReal*((Mu*Du* |k|+Mu*Du)*Real.exp Mu+(Mu* |k|+Mu)+1) := by positivity
      dsimp [Cu]
      nlinarith only [hh,Real.exp_pos Mu]
    have hcv : (E.toReal+Mv*Dv* |k|+Mv*Dv)*Real.exp Mv+(Mv* |k|+Mv) ≤ Cv*(1+E.toReal) := by
      have hh : 0 ≤ E.toReal*((Mv*Dv* |k|+Mv*Dv)*Real.exp Mv+(Mv* |k|+Mv)+1) := by positivity
      dsimp [Cv]
      nlinarith only [hh,Real.exp_pos Mv]
    have hcuB : Cu*(1+E.toReal) ≤ B*(1+E.toReal) :=
      mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (by positivity)
    have hcvB : Cv*(1+E.toReal) ≤ B*(1+E.toReal) :=
      mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (by positivity)
    have he : ENNReal.ofReal (B*(1+E.toReal)) = ENNReal.ofReal B*(1+E) := by
      rw [ENNReal.ofReal_mul hB.le,ENNReal.ofReal_add (by norm_num) hE0,
        ENNReal.ofReal_one,ENNReal.ofReal_toReal hfin]
    rw [← he]
    exact ⟨hu0.trans (ENNReal.ofReal_le_ofReal (hcu.trans hcuB)),
      hv0.trans (ENNReal.ofReal_le_ofReal (hcv.trans hcvB))⟩

end CriticalCollapse.CtxHol

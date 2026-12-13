module

public import CriticalCollapse.Proofs.Ctx202.OneData
public import CriticalCollapse.Proofs.Ctx202.DifferenceFactors

@[expose] public section
namespace CriticalCollapse.Ctx202
open Set ZClass ReadyD179 Znorm186 Loc4 Loc4b Flat Abel GtCt14 SmallSet2
open CtxSmall CtxSmall2 CtxSmall3 GtMisc YClass GAb1 Ab3Full
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node CTX-X1 (286): C2 centre data
have a finite first-derivative beta seminorm, without a finiteness premise. -/
theorem first_holder_of_c2 {α t₀ δ : ℝ} {F : ℝ → ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hα : 1/2 < α) (hα1 : α < 1)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀+δ))) :
    BddAbove (holderSet (α-1/2) δ (derivWithin (fun x => F (t₀+x)) (Icc 0 δ))) ∧
    holderSemi1 (α-1/2) (Icc t₀ (t₀+δ)) (iteratedDerivWithin 1 F (Icc t₀ (t₀+δ))) < ⊤ := by
  have hm : MapsTo (fun x : ℝ => t₀+x) (Icc 0 δ) (Icc t₀ (t₀+δ)) := by
    intro x hx
    constructor <;> linarith [hx.1,hx.2]
  have hf := hF.comp (contDiff_const.add contDiff_id).contDiffOn hm
  have hb : ∀ x ∈ Icc (0:ℝ) δ, ∀ y ∈ Icc (0:ℝ) δ,
      |derivWithin (fun x => F (t₀+x)) (Icc 0 δ) x-
        derivWithin (fun x => F (t₀+x)) (Icc 0 δ) y| ≤
      ckNorm 2 δ (fun x => F (t₀+x))*|x-y|^(α-1/2) := by
    intro x hx y hy
    have hh := abs_sub_iter_le hf hδ (j := 1) (by norm_num)
      (fun s hs => abs_le_ckNorm hf le_rfl hs) hx hy
    simp only [iteratedDerivWithin_one] at hh
    have hd : |x-y| ≤ 1 := (abs_le.mpr ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩).trans hδ1
    have hp : |x-y| ≤ |x-y|^(α-1/2) := by
      by_cases he : x=y
      · subst y
        simp only [sub_self,abs_zero]
        positivity
      · have hh := Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr (sub_ne_zero.mpr he)) hd
          (show α-1/2 ≤ 1 by linarith)
        simpa only [Real.rpow_one] using hh
    exact hh.trans (mul_le_mul_of_nonneg_left hp ckNorm_nonneg)
  have hHolder := (holder_semi_le (by exact ckNorm_nonneg) hb).1
  exact ⟨hHolder,lt_of_le_of_lt (shifted_holder_le hHolder) ENNReal.ofReal_lt_top⟩

/-- Graph node CTX-X1: the derivative sup norm
and first Holder seminorm are both bounded by the source C1,beta sum norm. -/
theorem ctxX1_data_norms {α t₀ δ : ℝ} {F : ℝ → ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hα : 1/2 < α) (hα1 : α < 1)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀+δ))) :
    0 ≤ sourceC1HolderNorm (α-1/2) δ (fun x => F (t₀+x)) ∧
    traceDerivativeSize t₀ δ F ≤ sourceC1HolderNorm (α-1/2) δ (fun x => F (t₀+x)) ∧
    (holderSemi1 (α-1/2) (Icc t₀ (t₀+δ))
      (iteratedDerivWithin 1 F (Icc t₀ (t₀+δ)))).toReal ≤
        sourceC1HolderNorm (α-1/2) δ (fun x => F (t₀+x)) := by
  have hh := first_holder_of_c2 hδ hδ1 hα hα1 hF
  have hH0 : 0 ≤ YClass.holderSemi (α-1/2) δ
      (derivWithin (fun x => F (t₀+x)) (Icc 0 δ)) := by
    apply Real.sSup_nonneg
    rintro r ⟨x,hx,y,hy,hxy,rfl⟩
    positivity
  have hN0 : 0 ≤ sourceC1HolderNorm (α-1/2) δ (fun x => F (t₀+x)) := by
    unfold sourceC1HolderNorm sourceC1Norm
    linarith [YClass.supNorm_nonneg (ℓ := δ) (F := fun x => F (t₀+x)),
      YClass.supNorm_nonneg (ℓ := δ) (F := derivWithin (fun x => F (t₀+x)) (Icc 0 δ))]
  have hm : MapsTo (fun x : ℝ => t₀+x) (Icc 0 δ) (Icc t₀ (t₀+δ)) := by
    intro x hx
    constructor <;> linarith [hx.1,hx.2]
  have hf := hF.comp (contDiff_const.add contDiff_id).contDiffOn hm
  refine ⟨hN0,?_,?_⟩
  · apply max_le hN0
    apply Real.sSup_le _ hN0
    rintro r ⟨x,hx,rfl⟩
    have hx' : x-t₀ ∈ Icc (0:ℝ) δ := ⟨by linarith [hx.1],by linarith [hx.2]⟩
    have hd := congrFun (Mt2Fix201.shifted_derivative 1 t₀ δ F) (x-t₀)
    simp only [iteratedDerivWithin_one] at hd
    rw [show t₀+(x-t₀)=x by ring] at hd
    have hsup := abs_le_supNorm (j := 1) hf (by norm_num) hx'
    simp only [iteratedDerivWithin_one] at hsup
    change |derivWithin (fun s => F (t₀+s)) (Icc 0 δ) (x-t₀)| ≤ _ at hsup
    rw [hd] at hsup
    change |derivWithin F (Icc t₀ (t₀+δ)) x| ≤
      YClass.supNorm δ (derivWithin (fun s => F (t₀+s)) (Icc 0 δ)) at hsup
    dsimp only
    refine hsup.trans ?_
    unfold sourceC1HolderNorm sourceC1Norm
    linarith [YClass.supNorm_nonneg (ℓ := δ) (F := fun x => F (t₀+x))]
  · have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top (shifted_holder_le hh.1)
    simpa only [ENNReal.toReal_ofReal hN0] using hb

end CriticalCollapse.Ctx202

module

public import CriticalCollapse.Proofs.Ctx202.GaugeCarriers
public import CriticalCollapse.Proofs.YClass.Basic
public import CriticalCollapse.Proofs.GAb1.Main

@[expose] public section
namespace CriticalCollapse.Ctx202
open Set YClass
open scoped ENNReal

/-- Graph node CTX-GC: on the source cone
class, the extended weighted carrier equals the landed real seminorm.
Outside that class it continues to retain infinity. -/
theorem coneWeightedSize_eq {n : ℕ} {α ℓ : ℝ} {d : ℝ → ℝ}
    (hb : BddAbove (wSet n α ℓ d)) :
    coneWeightedSize n α ℓ d = ENNReal.ofReal (wSemi n α ℓ d) := by
  have hbound : coneWeightedSize n α ℓ d ≤ ENNReal.ofReal (wSemi n α ℓ d) := by
    apply iSup_le
    intro x
    apply iSup_le
    intro hx
    apply iSup_le
    intro y
    apply iSup_le
    intro hy
    apply iSup_le
    intro hd
    apply ENNReal.ofReal_le_ofReal
    exact le_csSup hb ⟨x,y,hx.1,hx.2,hy.1,hy.2,hd.1,hd.2,rfl⟩
  apply le_antisymm hbound
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound
  apply (ENNReal.ofReal_le_iff_le_toReal hfin).2
  apply Real.sSup_le _ ENNReal.toReal_nonneg
  rintro z ⟨x,y,hx,hxl,hy,hyl,hd,hnear,rfl⟩
  apply (ENNReal.ofReal_le_iff_le_toReal hfin).1
  exact le_iSup₂_of_le x ⟨hx,hxl⟩
    (le_iSup₂_of_le y ⟨hy,hyl⟩ (le_iSup_of_le ⟨hd,hnear⟩ le_rfl))

/-- Graph node CTX-GC: the extended C2 maximum
used in the cone Y carrier equals the source C2 norm on its classical
within-interval class. -/
theorem coneC2Size_eq {ℓ : ℝ} {d : ℝ → ℝ}
    (hd : ContDiffOn ℝ 2 d (Icc 0 ℓ)) :
    (⨆ j : Fin 3, ZClass.supNorm1 (Icc 0 ℓ) (iteratedDerivWithin j d (Icc 0 ℓ))) =
      ENNReal.ofReal (ckNorm 2 ℓ d) := by
  let B := ⨆ j : Fin 3, ZClass.supNorm1 (Icc 0 ℓ) (iteratedDerivWithin j d (Icc 0 ℓ))
  have hbound : B ≤ ENNReal.ofReal (ckNorm 2 ℓ d) := by
    apply iSup_le
    intro j
    apply iSup_le
    intro x
    apply iSup_le
    intro hx
    exact ENNReal.ofReal_le_ofReal (abs_le_ckNorm hd (by omega) hx)
  apply le_antisymm hbound
  have hfin : B ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound
  apply (ENNReal.ofReal_le_iff_le_toReal hfin).2
  apply Real.sSup_le _ ENNReal.toReal_nonneg
  rintro z ⟨j,hj,x,hx,rfl⟩
  apply (ENNReal.ofReal_le_iff_le_toReal hfin).1
  exact le_iSup_of_le (⟨j,by omega⟩ : Fin 3) (le_iSup₂_of_le x hx le_rfl)

/-- Graph node CTX-GC: the no-branch extended
cone Y size agrees exactly with the landed source norm whenever the
datum belongs to Y. In particular this applies to d-cn once its Y
membership, still part of GC(c), is proved. -/
theorem coneYSize_eq {α ℓ : ℝ} {d : ℝ → ℝ} (hd : MemY α ℓ d) :
    coneYSize α ℓ d = ENNReal.ofReal (yNorm α ℓ d) := by
  unfold coneYSize yNorm ySemi
  rw [coneC2Size_eq hd.1,coneWeightedSize_eq hd.2,
    ENNReal.ofReal_add ckNorm_nonneg wSemi_nonneg]

/-- Graph node CTX-GC: the extended one-dimensional
value supremum equals the landed real value norm on bounded data. -/
theorem coneSup_eq {ℓ : ℝ} {d : ℝ → ℝ}
    (hb : BddAbove ((fun x => |d x|) '' Icc 0 ℓ)) :
    ZClass.supNorm1 (Icc 0 ℓ) d = ENNReal.ofReal (YClass.supNorm ℓ d) := by
  have hbound : ZClass.supNorm1 (Icc 0 ℓ) d ≤ ENNReal.ofReal (YClass.supNorm ℓ d) := by
    apply iSup_le
    intro x
    apply iSup_le
    intro hx
    exact ENNReal.ofReal_le_ofReal (le_csSup hb ⟨x,hx,rfl⟩)
  apply le_antisymm hbound
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound
  apply (ENNReal.ofReal_le_iff_le_toReal hfin).2
  apply Real.sSup_le _ ENNReal.toReal_nonneg
  rintro r ⟨x,hx,rfl⟩
  dsimp only
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).1 (le_iSup₂_of_le x hx le_rfl)

/-- Graph node CTX-GC: the no-branch extended
Y1 cone size agrees with the audited source sum norm on the source class. -/
theorem coneYOneSize_eq {α ℓ : ℝ} {d : ℝ → ℝ} (hℓ : 0 < ℓ) (hd : MemY1 α ℓ d) :
    coneYOneSize α ℓ d = ENNReal.ofReal (GAb1.sourceY1Norm α ℓ d) := by
  have h0 := (isCompact_Icc.image_of_continuousOn hd.1.continuousOn.abs).bddAbove
  have h1 := (isCompact_Icc.image_of_continuousOn
    (hd.1.continuousOn_derivWithin (uniqueDiffOn_Icc hℓ) le_rfl).abs).bddAbove
  unfold coneYOneSize GAb1.sourceY1Norm GAb1.sourceC1Norm y1Semi
  rw [coneSup_eq h0,coneSup_eq h1,coneWeightedSize_eq hd.2,
    ENNReal.ofReal_add (add_nonneg YClass.supNorm_nonneg YClass.supNorm_nonneg) wSemi_nonneg,
    ENNReal.ofReal_add YClass.supNorm_nonneg YClass.supNorm_nonneg]

end CriticalCollapse.Ctx202

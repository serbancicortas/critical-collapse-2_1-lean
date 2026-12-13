module

public import CriticalCollapse.Proofs.Ctx202.Trace
public import CriticalCollapse.Proofs.Inv1.CTXInv1
public import CriticalCollapse.Proofs.GAb1.Main

@[expose] public section
namespace CriticalCollapse.Ctx202
open Set ZClass ReadyD179 Znorm186 Loc4 Loc4b Flat Abel GtCt14 SmallSet2
open CtxSmall CtxSmall2 CtxSmall3 YClass GAb1 Ab3Full
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node CTX-MT1: a C2 cone datum belongs
to Y1, with no assumed finiteness of a seminorm. -/
theorem trace_mem_one {α t₀ δ : ℝ} {g : ℝ × ℝ → ℝ}
    (hα : 1/2 < α) (hα1 : α < 1) (hδ : 0 < δ)
    (hg : ContDiffOn ℝ 2 g (deltaJ t₀ δ)) :
    MemY1 α δ (outgoingTraceData g t₀) := by
  have hf : c3xWeightedDerivativeSize 1 α (deltaJ t₀ δ) g < ⊤ := ctxL1_derivativeSize_finite (uniqueDiffOn_deltaJ t₀ hδ)
    (convex_deltaJ t₀ δ) (isCompact_deltaJ t₀ δ) hα1.le 1 hg
  have hreg : ContDiffOn ℝ 1 g (deltaJ t₀ δ) := hg.of_le (by norm_num)
  rw [weightedSize_eq_zTop] at hf
  have hz : zTop 1 α (deltaJ t₀ δ) g ≠ ⊤ := hf.ne
  have hs := fieldSemis_le_zTop (uniqueDiffOn_deltaJ t₀ hδ) hreg
    ENNReal.toReal_nonneg (le_of_eq (ENNReal.ofReal_toReal hz).symm)
  have ht := trace_bounds hα hδ hreg
    (Loc4Tame157.bddAbove_fieldCkSet (isCompact_deltaJ t₀ δ)
      (uniqueDiffOn_deltaJ t₀ hδ) hreg) hs.1 hs.2.1 le_rfl (by linarith : t₀ < t₀+δ)
  have hc := outgoingTraceData_contDiffOn hreg le_rfl (by linarith : t₀ < t₀+δ)
  rw [show t₀+δ-t₀=δ by ring] at ht hc
  exact ⟨hc,ht.2.1⟩

/-- Graph node CTX-MT1: along the affine outgoing
ray, the order-j sup norm has coefficient one. -/
theorem trace_order_sup_le {t₀ δ : ℝ} {j : ℕ} {g : ℝ × ℝ → ℝ}
    (hδ : 0 < δ) (hg : ContDiffOn ℝ j g (deltaJ t₀ δ)) :
    YClass.supNorm δ (iteratedDerivWithin j (outgoingTraceData g t₀) (Icc 0 δ)) ≤
      fieldOrderNorm j (deltaJ t₀ δ) g := by
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  have hb : BddAbove (fieldOrderSet j (deltaJ t₀ δ) g) :=
    (Loc4Tame157.bddAbove_fieldCkSet (isCompact_deltaJ t₀ δ) hu hg).mono (by
      rintro z ⟨d,p,hp,rfl⟩
      exact ⟨j,le_rfl,d,p,hp,rfl⟩)
  apply Real.sSup_le _ (fieldOrderNorm_nonneg _ _ _)
  rintro z ⟨x,hx,rfl⟩
  have hm : MapsTo (traceLine t₀) (Icc 0 δ) (deltaJ t₀ δ) := by
    intro x hx
    exact ⟨by dsimp [traceLine]; linarith [hx.1],
      by dsimp [traceLine]; linarith [hx.2],
      by dsimp [traceLine]; linarith,by dsimp [traceLine]; linarith [hx.2]⟩
  have hc := iteratedDerivWithin_comp_affine hu hg (hasDerivAt_traceLine t₀) hδ hm j le_rfl x hx
  rw [outgoingTraceData_eq]
  dsimp only
  rw [hc,multilinear_halfDiag]
  apply abs_half_pow_sum_le
  intro d
  exact le_csSup hb ⟨d,traceLine t₀ x,hm hx,rfl⟩

/-- Graph node CTX-MT1: the source sum Y1 norm
of the actual trace is at most twice the source sum X1 norm. -/
theorem trace_one_bound {α t₀ δ B : ℝ} {g : ℝ × ℝ → ℝ}
    (hα : 1/2 < α) (hδ : 0 < δ) (hB : 0 ≤ B)
    (hg : ContDiffOn ℝ 1 g (deltaJ t₀ δ))
    (hb : ZClass.supNorm (deltaJ t₀ δ) g + c1Semi (deltaJ t₀ δ) g +
      zTop 1 α (deltaJ t₀ δ) g ≤ ENNReal.ofReal B) :
    sourceY1Norm α δ (outgoingTraceData g t₀) ≤ 2*B := by
  let D := deltaJ t₀ δ
  let a := (ZClass.supNorm D g).toReal
  let b := (c1Semi D g).toReal
  let c := (zTop 1 α D g).toReal
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb
  have ha := ENNReal.add_ne_top.mp (ENNReal.add_ne_top.mp hfin).1
  have hc := (ENNReal.add_ne_top.mp hfin).2
  have hsum : a+b+c ≤ B := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
    simpa only [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ha) hc,
      ENNReal.toReal_add ha.1 ha.2,ENNReal.toReal_ofReal hB] using hh
  have h0 : fieldOrderNorm 0 D g ≤ a := by
    apply Loc4D2.fieldOrderNorm_le_of_pointwise _ _ _ _ ENNReal.toReal_nonneg
    intro d p hp
    simp only [fieldPartial,iteratedFDerivWithin_zero_apply]
    exact (ENNReal.ofReal_le_iff_le_toReal ha.1).mp (le_iSup₂_of_le p hp le_rfl)
  have h1 : fieldOrderNorm 1 D g ≤ b := by
    apply Loc4D2.fieldOrderNorm_le_of_pointwise _ _ _ _ ENNReal.toReal_nonneg
    intro d p hp
    rw [C3Ab3Full.fieldPartial_eq_word (uniqueDiffOn_deltaJ t₀ hδ) hg 1 le_rfl d p hp]
    have hw : ∃ i : Bool, C3Ab3Full.fieldWord d = [i] := by
      exact List.length_eq_one_iff.mp (by simp [C3Ab3Full.fieldWord])
    obtain ⟨i,hi⟩ := hw
    rw [hi]
    have he : ENNReal.ofReal |pd D i g p| ≤ c1Semi D g := by
      apply le_iSup₂_of_le p hp
      cases i <;> apply ENNReal.ofReal_le_ofReal
      · exact le_max_right _ _
      · exact le_max_left _ _
    have hh := (ENNReal.ofReal_le_iff_le_toReal ha.2).mp he
    cases i <;> exact hh
  have hs := fieldSemis_le_zTop (uniqueDiffOn_deltaJ t₀ hδ) hg ENNReal.toReal_nonneg
    (le_of_eq (ENNReal.ofReal_toReal hc).symm)
  have ht := trace_bounds hα hδ hg
    (Loc4Tame157.bddAbove_fieldCkSet (isCompact_deltaJ t₀ δ) (uniqueDiffOn_deltaJ t₀ hδ) hg)
    hs.1 hs.2.1 le_rfl (by linarith : t₀ < t₀+δ)
  rw [show t₀+δ-t₀=δ by ring] at ht
  have ht0 := (trace_order_sup_le hδ (hg.of_le (by norm_num))).trans h0
  have ht1 := (trace_order_sup_le hδ hg).trans h1
  simp only [iteratedDerivWithin_zero,iteratedDerivWithin_one] at ht0 ht1
  unfold sourceY1Norm sourceC1Norm
  have : y1Semi α δ (outgoingTraceData g t₀) ≤ (181/100)*c :=
    ht.2.2.trans (mul_le_mul_of_nonneg_left hs.2.2 (by norm_num))
  nlinarith [ENNReal.toReal_nonneg (a := ZClass.supNorm D g),
    ENNReal.toReal_nonneg (a := c1Semi D g),ENNReal.toReal_nonneg (a := zTop 1 α D g)]

end CriticalCollapse.Ctx202

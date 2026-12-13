module

public import CriticalCollapse.Proofs.Upg277.MainTensorBounds

@[expose] public section
namespace CriticalCollapse.Upg277
open Set GtCt14 Loc4 Loc4b ReadyD179 ZClass Znorm186 Loc4Tame157
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node C3-UPG(iv), actual MAIN high tensor inputs
(603–608,619–622): the source top triple
supremum plus Z3 controls every high tensor and every tracked size,
including the radius input to the actual inverse cone chart. -/
theorem c3Upg_centreMain_high_inputs {α δ P : ℝ} {X : Triple}
    (hδ : 0 < δ) (hr : ContDiffOn ℝ 4 X.1 (deltaJ 0 δ))
    (hw : ContDiffOn ℝ 3 X.2.1 (deltaJ 0 δ))
    (hp : ContDiffOn ℝ 3 X.2.2 (deltaJ 0 δ))
    (hz : zThree α (deltaJ 0 δ) X < ⊤)
    (hP : topTripleNorm 3 (deltaJ 0 δ) X+(zThree α (deltaJ 0 δ) X).toReal ≤ P) :
    0 ≤ P ∧
    (∀ z ∈ deltaJ 0 δ, ‖iteratedFDerivWithin ℝ 4 X.1 (deltaJ 0 δ) z‖ ≤ 16*P) ∧
    (∀ z ∈ deltaJ 0 δ, ‖iteratedFDerivWithin ℝ 3 X.2.1 (deltaJ 0 δ) z‖ ≤ 8*P) ∧
    (∀ z ∈ deltaJ 0 δ, ‖iteratedFDerivWithin ℝ 3 X.2.2 (deltaJ 0 δ) z‖ ≤ 8*P) ∧
    c3xHolderDerivativeSize 4 (α-1/2) (deltaJ 0 δ) X.1 ≤ ENNReal.ofReal P ∧
    c3xHolderDerivativeSize 3 (α-1/2) (deltaJ 0 δ) X.2.1 ≤ ENNReal.ofReal P ∧
    c3xWeightedDerivativeSize 3 α (deltaJ 0 δ) X.2.2 ≤ ENNReal.ofReal P ∧
    fieldOrderNorm 4 (deltaJ 0 δ) X.1+(zTop 4 α (deltaJ 0 δ) X.1).toReal ≤ P := by
  have h0 : 0 ≤ P := (add_nonneg (topTripleNorm_nonneg _ _ _) ENNReal.toReal_nonneg).trans hP
  have hR : fieldOrderNorm 4 (deltaJ 0 δ) X.1 ≤ topTripleNorm 3 (deltaJ 0 δ) X :=
    (le_add_of_nonneg_right (fieldOrderNorm_nonneg _ _ _)).trans (le_add_of_nonneg_right (fieldOrderNorm_nonneg _ _ _))
  have hW : fieldOrderNorm 3 (deltaJ 0 δ) X.2.1 ≤ topTripleNorm 3 (deltaJ 0 δ) X :=
    (le_add_of_nonneg_left (fieldOrderNorm_nonneg _ _ _)).trans (le_add_of_nonneg_right (fieldOrderNorm_nonneg _ _ _))
  have hF : fieldOrderNorm 3 (deltaJ 0 δ) X.2.2 ≤ topTripleNorm 3 (deltaJ 0 δ) X :=
    le_add_of_nonneg_left (add_nonneg (fieldOrderNorm_nonneg _ _ _) (fieldOrderNorm_nonneg _ _ _))
  have hTop : topTripleNorm 3 (deltaJ 0 δ) X ≤ P := (le_add_of_nonneg_right ENNReal.toReal_nonneg).trans hP
  have hZ : (zThree α (deltaJ 0 δ) X).toReal ≤ P :=
    (le_add_of_nonneg_left (topTripleNorm_nonneg _ _ _)).trans hP
  have hZP : zThree α (deltaJ 0 δ) X ≤ ENNReal.ofReal P := by
    rw [← ENNReal.ofReal_toReal hz.ne]
    exact ENNReal.ofReal_le_ofReal hZ
  have hRZ : zTop 4 α (deltaJ 0 δ) X.1 ≤ zThree α (deltaJ 0 δ) X := le_self_add.trans le_self_add
  have hWZ : zTop 3 α (deltaJ 0 δ) X.2.1 ≤ zThree α (deltaJ 0 δ) X := le_add_self.trans le_self_add
  have hFZ : zTop 3 α (deltaJ 0 δ) X.2.2 ≤ zThree α (deltaJ 0 δ) X := le_add_self
  have hholder (n : ℕ) (f : ℝ × ℝ → ℝ) :
      c3xHolderDerivativeSize n (α-1/2) (deltaJ 0 δ) f ≤ zTop n α (deltaJ 0 δ) f := by
    rw [← weightedSize_eq_zTop]
    exact iSup_mono fun _ => le_self_add
  have tensor {n : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ n f (deltaJ 0 δ))
      (hn : fieldOrderNorm n (deltaJ 0 δ) f ≤ P) {z : ℝ × ℝ} (hz : z ∈ deltaJ 0 δ) :
      ‖iteratedFDerivWithin ℝ n f (deltaJ 0 δ) z‖ ≤ (2:ℝ)^n*P :=
    (c3Upg_tensor_norm_le_orderNorm (isCompact_deltaJ 0 δ) (uniqueDiffOn_deltaJ 0 hδ) hf hz).trans
      (mul_le_mul_of_nonneg_left hn (by positivity))
  refine ⟨h0,?_,?_,?_,(hholder _ _).trans (hRZ.trans hZP),
    (hholder _ _).trans (hWZ.trans hZP),?_,?_⟩
  · intro z hz; simpa only [show (2:ℝ)^4=16 by norm_num] using tensor hr (hR.trans hTop) hz
  · intro z hz; simpa only [show (2:ℝ)^3=8 by norm_num] using tensor hw (hW.trans hTop) hz
  · intro z hz; simpa only [show (2:ℝ)^3=8 by norm_num] using tensor hp (hF.trans hTop) hz
  · rw [weightedSize_eq_zTop]; exact hFZ.trans hZP
  · exact (add_le_add hR (ENNReal.toReal_mono hz.ne hRZ)).trans hP

end CriticalCollapse.Upg277

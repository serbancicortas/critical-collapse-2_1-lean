module

public import CriticalCollapse.Proofs.MiscSmall.WeightedGlue
public import CriticalCollapse.Proofs.Gc217.HolderTools

@[expose] public section
namespace CriticalCollapse.Pers259
open Set YClass MiscSmall ZClass
open scoped ENNReal

/-- Graph node GT-CT-PERS-L#J-open, O1: a vertex datum in
𝒴 glues to a classical C² datum with an alpha-Hölder second derivative away from zero.
The overlap has positive length; all derivatives are within the displayed intervals. -/
theorem gtCtPersL_jOpen_memY_glue {α L b c : ℝ} {f : ℝ → ℝ}
    (hα : 0 ≤ α) (hc : 0 < c) (hcb : c < b) (hb : b ≤ L)
    (hnear : MemY α b f) (hfar : ContDiffOn ℝ 2 f (Icc c L))
    (hH : holderSemi1 α (Icc c L) (iteratedDerivWithin 2 f (Icc c L)) < ⊤) :
    MemY α L f := by
  have hf := sw2Yglue_regular hcb hc hb hnear.1 hfar
  have hL := hc.trans (hcb.trans_le hb)
  have hS1 : vertexSemiOn 2 α (Icc 0 b) f < ⊤ := by
    rw [sw2Yglue_yClass_agreement hnear.2]
    exact ENNReal.ofReal_lt_top
  have hS2 : vertexSemiOn 2 α (Icc c L) f < ⊤ := by
    apply lt_of_le_of_lt (b := ENNReal.ofReal (L^(1/2:ℝ)*
      (holderSemi1 α (Icc c L) (iteratedDerivWithin 2 f (Icc c L))).toReal))
    · unfold vertexSemiOn vertexQuotient
      refine iSup_le fun x => iSup_le fun y => iSup_le fun h => ?_
      apply ENNReal.ofReal_le_ofReal
      apply (div_le_iff₀ (Real.rpow_pos_of_pos h.2.2.2.1 _)).mpr
      have hd := Gc217.pair_of_holderSemi1 hH.ne h.1 h.2.1
      have hp := Real.rpow_le_rpow h.2.2.1.le h.1.2 (by norm_num : (0:ℝ) ≤ 1/2)
      calc x^(1/2:ℝ)*|iteratedDerivWithin 2 f (Icc c L) x-iteratedDerivWithin 2 f (Icc c L) y|
          ≤ L^(1/2:ℝ)*((holderSemi1 α (Icc c L) (iteratedDerivWithin 2 f (Icc c L))).toReal*|x-y|^α) :=
            mul_le_mul hp hd (abs_nonneg _) (Real.rpow_nonneg hL.le _)
        _ = _ := by ring
    · exact ENNReal.ofReal_lt_top
  have hS := (sw2Yglue_seminorm hcb hc hb hα hnear.1 hfar).trans_lt
    (ENNReal.add_lt_top.mpr ⟨max_lt hS1 hS2,ENNReal.ofReal_lt_top⟩)
  refine ⟨hf,⟨(vertexSemiOn 2 α (Icc 0 L) f).toReal,?_⟩⟩
  rintro q ⟨x,y,hx,hxL,hy,hyL,hxy,hsmall,rfl⟩
  apply (ENNReal.ofReal_le_iff_le_toReal hS.ne).mp
  exact le_iSup_of_le x (le_iSup_of_le y
    (le_iSup_of_le ⟨⟨hx.le,hxL⟩,⟨hy,hyL⟩,hx,hxy,hsmall⟩ le_rfl))

end CriticalCollapse.Pers259

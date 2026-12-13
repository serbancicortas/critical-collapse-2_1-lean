module

public import CriticalCollapse.Proofs.B03265.ThirdTrace
public import CriticalCollapse.Proofs.Znorm186.WordSizes
public import CriticalCollapse.Proofs.Cext206.HolderOne

@[expose] public section
namespace CriticalCollapse.Cxt273
open Set CentreExt YClass DoubleNull Loc4 Loc4b Loc4D3 ReadyD179 ZClass
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node C3-UPG#base, cone gauge top jet: the finite fourth-order core seminorm controls the beta
Holder fourth derivative of the actual cone map H=2r(0,·). -/
theorem cone_fourth_holder {α a : ℝ} {r : ℝ × ℝ → ℝ}
    (ha : 0 < a) (hα : 1/2 ≤ α) (hr : ContDiffOn ℝ 4 r (deltaJ 0 a))
    (hz : zTop 4 α (deltaJ 0 a) r < ⊤) :
    holderSemi1 (α-1/2) (Icc 0 a)
      (iteratedDerivWithin 4 (fun v => 2*r (v/2,v/2)) (Icc 0 a)) < ⊤ := by
  let S := deltaJ 0 a
  let γ : ℝ → ℝ × ℝ := fun v => (v/2,v/2)
  let C := (zTop 4 α S r).toReal
  have hC : 0 ≤ C := ENNReal.toReal_nonneg
  have hS := uniqueDiffOn_deltaJ 0 ha
  have hmap : MapsTo γ (Icc 0 a) S := fun _ hv => Inv216.cone_mem hv
  have hj (v : ℝ) (hv : v ∈ Icc 0 a) :
      iteratedDerivWithin 4 (fun v => 2*r (v/2,v/2)) (Icc 0 a) v =
        2*((1/2:ℝ)^4*∑ w : Fin 4 → Fin 2, fieldPartial 4 S r (γ v) w) := by
    rw [iteratedDerivWithin_const_mul_field]
    have hh := iteratedDerivWithin_comp_affine hS hr
      (fun v => ((hasDerivAt_id v).div_const 2).prodMk ((hasDerivAt_id v).div_const 2)) ha hmap
      4 le_rfl v hv
    change iteratedDerivWithin 4 (fun v => r (v/2,v/2)) (Icc 0 a) v = _ at hh
    rw [hh,multilinear_halfDiag]
    rfl
  apply lt_of_le_of_lt (b := ENNReal.ofReal (2*C)) _ ENNReal.ofReal_lt_top
  apply CextO2.holderSemi1_le_of_pair_bound
  intro x hx y hy _
  have hd : zDist (γ x) (γ y) ≤ |x-y| := by
    dsimp only [zDist,γ]
    apply (Real.sqrt_le_iff).2
    refine ⟨abs_nonneg _,?_⟩
    nlinarith [sq_abs (x-y)]
  have hw (w : Fin 4 → Fin 2) :
      |fieldPartial 4 S r (γ x) w-fieldPartial 4 S r (γ y) w| ≤ C*|x-y|^(α-1/2) := by
    have hs : ZClass.holderSemi (α-1/2) S (Flat.flatWordDerivative S (C3Ab3Full.fieldWord w) r) ≤
        zTop 4 α S r := by
      have hh := Znorm186.word_zSemi_le_zTop S α (C3Ab3Full.fieldWord w) r
      simp only [C3Ab3Full.fieldWord,List.length_reverse,List.length_ofFn] at hh
      exact le_self_add.trans hh
    have hsfin := hs.trans_lt hz
    have hcs : (ZClass.holderSemi (α-1/2) S (Flat.flatWordDerivative S (C3Ab3Full.fieldWord w) r)).toReal ≤ C :=
      ENNReal.toReal_mono hz.ne hs
    rw [C3Ab3Full.fieldPartial_eq_word hS hr 4 le_rfl w (γ x) (hmap hx),
      C3Ab3Full.fieldPartial_eq_word hS hr 4 le_rfl w (γ y) (hmap hy)]
    exact (ZClass.abs_sub_le_holderSemi hsfin.ne (hmap hx) (hmap hy)).trans
      (mul_le_mul hcs (Real.rpow_le_rpow (zDist_nonneg _ _) hd (by linarith))
        (Real.rpow_nonneg (zDist_nonneg _ _) _) hC)
  rw [hj x hx,hj y hy]
  have hh := abs_half_pow_sum_le hw
  rw [Finset.sum_sub_distrib] at hh
  calc |2*((1/2:ℝ)^4*∑ w : Fin 4 → Fin 2, fieldPartial 4 S r (γ x) w)-
        2*((1/2:ℝ)^4*∑ w : Fin 4 → Fin 2, fieldPartial 4 S r (γ y) w)| =
      2*|(1/2:ℝ)^4*(∑ w : Fin 4 → Fin 2, fieldPartial 4 S r (γ x) w-
        ∑ w : Fin 4 → Fin 2, fieldPartial 4 S r (γ y) w)| := by
        rw [← abs_of_pos (by norm_num : (0:ℝ) < 2),← abs_mul]
        congr 1
        ring
    _ ≤ 2*(C*|x-y|^(α-1/2)) := mul_le_mul_of_nonneg_left hh (by norm_num)
    _ = (2*C)*|x-y|^(α-1/2) := by ring

end CriticalCollapse.Cxt273

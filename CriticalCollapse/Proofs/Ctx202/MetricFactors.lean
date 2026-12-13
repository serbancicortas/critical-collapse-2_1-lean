module

public import CriticalCollapse.Proofs.Ctx202.DifferenceFactors

@[expose] public section
namespace CriticalCollapse.Ctx202
open Set ZClass ReadyD179 Znorm186 Znorm195 Loc4 Loc4b Flat Abel GtCt14 SmallSet2
open CtxSmall CtxSmall2 CtxSmall3 GtMisc DoubleNull Loc4Tame157
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node CTX-X1: every second coordinate
partial is bounded by the exact second-order sup norm, within the triangle. -/
theorem second_pd_le_orderNorm {t₀ δ : ℝ} {f : ℝ × ℝ → ℝ}
    (hδ : 0 < δ) (hf : ContDiffOn ℝ 2 f (deltaJ t₀ δ))
    (i j : Bool) {p : ℝ × ℝ} (hp : p ∈ deltaJ t₀ δ) :
    |pd (deltaJ t₀ δ) i (pd (deltaJ t₀ δ) j f) p| ≤ fieldOrderNorm 2 (deltaJ t₀ δ) f := by
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  have hc := isCompact_deltaJ t₀ δ
  cases i <;> cases j
  · simpa only [pd,ite_true,ite_false,Bool.false_eq_true,Function.iterate_succ_apply,Function.iterate_zero_apply,Nat.zero_add,Nat.reduceAdd] using
      mixed_le_orderNorm hc hu (a := 0) (b := 2) hf hp
  · have he := partialU_partialV_comm hf hu hp (subset_closure_interior_deltaJ t₀ hδ hp)
    change |partialV _ (partialU _ f) p| ≤ _
    rw [← he]
    simpa only [Function.iterate_succ_apply,Function.iterate_zero_apply] using
      mixed_le_orderNorm hc hu (a := 1) (b := 1) hf hp
  · simpa only [pd,ite_true,ite_false,Bool.false_eq_true,Function.iterate_succ_apply,Function.iterate_zero_apply,Nat.zero_add,Nat.reduceAdd] using
      mixed_le_orderNorm hc hu (a := 1) (b := 1) hf hp
  · simpa only [pd,ite_true,ite_false,Bool.false_eq_true,Function.iterate_succ_apply,Function.iterate_zero_apply,Nat.zero_add,Nat.reduceAdd] using
      mixed_le_orderNorm hc hu (a := 2) (b := 0) hf hp

/-- Graph node CTX-X1: the radius and its first
partial differences, and the lapse difference, have Z norm at most
4 Lambda_low. These are derived from the source centre conditions. -/
theorem ctxX1_metric_differences {Λ α t₀ δ : ℝ} {F G : ℝ → ℝ} {X Y : Triple}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hα : 1/2 < α) (hα1 : α < 1)
    (hX : X ∈ classUJ Λ F t₀ δ) (hY : Y ∈ classUJ Λ G t₀ δ) :
    let D := deltaJ t₀ δ
    let L := lambdaLow D (deltaTriple X Y).1 (deltaTriple X Y).2.1 (deltaTriple X Y).2.2
    zNorm α D (fun p => X.1 p-Y.1 p) ≤ ENNReal.ofReal (4*L) ∧
    zNorm α D (fun p => X.2.1 p-Y.2.1 p) ≤ ENNReal.ofReal (4*L) ∧
    (∀ j, zNorm α D (fun p => pd D j X.1 p-pd D j Y.1 p) ≤ ENNReal.ofReal (4*L)) := by
  dsimp only
  let D := deltaJ t₀ δ
  let dr := fun p => X.1 p-Y.1 p
  let dw := fun p => X.2.1 p-Y.2.1 p
  let L := lambdaLow D dr dw (fun p => X.2.2 p-Y.2.2 p)
  let R := fieldOrderNorm 2 D dr
  let W := fieldOrderNorm 1 D dw
  have hR0 : 0 ≤ R := fieldOrderNorm_nonneg _ _ _
  have hW0 : 0 ≤ W := fieldOrderNorm_nonneg _ _ _
  have hL0 := gtCt14L_nonneg D dr dw (fun p => X.2.2 p-Y.2.2 p)
  have hRL : R ≤ L := by dsimp [L,lambdaLow,R,W]; linarith [fieldOrderNorm_nonneg 1 D dw,fieldOrderNorm_nonneg 1 D (fun p => X.2.2 p-Y.2.2 p)]
  have hWL : W ≤ L := by dsimp [L,lambdaLow,R,W]; linarith [fieldOrderNorm_nonneg 2 D dr,fieldOrderNorm_nonneg 1 D (fun p => X.2.2 p-Y.2.2 p)]
  have hr : ContDiffOn ℝ 2 dr D := (hX.1.sub hY.1).of_le (by norm_num)
  have hw : ContDiffOn ℝ 1 dw D := (hX.2.1.sub hY.2.1).of_le (by norm_num)
  have hfirst : ∀ j : Bool, ∀ p ∈ D, |pd D j dr p| ≤ L := by
    intro j p hp
    have hb := gtCt14L_radiusDifferenceFirst hδ hX hY p hp
    have hρ : p.1 ≤ 1 := by linarith [hp.2.1]
    cases j
    · exact hb.2.trans ((mul_le_of_le_one_left hR0 hρ).trans hRL)
    · exact hb.1.trans ((mul_le_of_le_one_left hR0 hρ).trans hRL)
  have hwfirst := gtCt14L_firstJet hδ hw hWL
  refine ⟨ctxL1_zNorm_le_four hδ hδ1 hα hα1 hL0 (hr.of_le (by norm_num))
    (fun p hp => (gtCt14L_metricDifferenceBounds hδ hδ1 hX hY p hp).2.1 |>.trans hRL) hfirst,
    ctxL1_zNorm_le_four hδ hδ1 hα hα1 hL0 hw
    (fun p hp => (gtCt14L_metricDifferenceBounds hδ hδ1 hX hY p hp).2.2.2.1 |>.trans hWL)
    (fun j p hp => by cases j; exact (hwfirst p hp).2; exact (hwfirst p hp).1),?_⟩
  intro j
  have he := pd_sub_eq (uniqueDiffOn_deltaJ t₀ hδ) (hX.1.of_le (by norm_num))
    (hY.1.of_le (by norm_num)) j
  rw [← zNorm_congr he]
  apply ctxL1_zNorm_le_four hδ hδ1 hα hα1 hL0
    (GC3.pd_contDiffOn (uniqueDiffOn_deltaJ t₀ hδ) hr j) (hfirst j)
  intro i p hp
  exact (second_pd_le_orderNorm hδ hr i j hp).trans hRL

end CriticalCollapse.Ctx202

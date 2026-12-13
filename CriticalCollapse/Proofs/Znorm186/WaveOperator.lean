module

public import CriticalCollapse.Proofs.Znorm186.OperatorsL1
public import CriticalCollapse.Proofs.Znorm186.WordAlgebra

@[expose] public section
namespace CriticalCollapse.Znorm186
open Set ZClass ReadyD179 Loc4 Loc4b Flat Abel DsS3 GtCt14
open scoped ENNReal

/-- Graph node C3X-H2: the second-order
wave Z estimate, including all four ordered within-domain partials. -/
theorem wave_second_semi {t₀ δ α : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hα : 1/2 < α) (hα1 : α < 1) {H : ℝ × ℝ → ℝ}
    (hH : ContDiffOn ℝ 1 H (deltaJ t₀ δ))
    (hfin : zNorm α (deltaJ t₀ δ) (partialV (deltaJ t₀ δ) H) < ⊤) :
    zTop 2 α (deltaJ t₀ δ) (sideD H) ≤
      zSemi α (deltaJ t₀ δ) H+ENNReal.ofReal (9*δ^(1-(α-1/2)))*
        zNorm α (deltaJ t₀ δ) (partialV (deltaJ t₀ δ) H) := by
  let D := deltaJ t₀ δ
  have hD := uniqueDiffOn_deltaJ t₀ hδ
  have hDc : ContDiffOn ℝ 2 (sideD H) D := (loc4D_regularityAndWave hδ (m := 2) (by norm_num) hH).1
  have hbound := radius_second_semi hδ hδ1 hα hα1 hH hfin
  unfold zTop
  refine iSup_le fun w => ?_
  obtain ⟨i,j,hw⟩ := word_two w
  rw [hw]
  have hpiece (a b : Bool) : zSemi α D (pd D a (pd D b (sideD H))) ≤
      c3xWeightedDerivativeSize 2 α D (fun p => p.1+sideD H p) := by
    rw [← C3Ab3Full.zSemi_congr (shift_two hδ (hDc.of_le (by norm_num)) a b)]
    exact CtxSmall3.ctxL1_secondSemi_le_size a b
  cases i <;> cases j
  · exact (hpiece false false).trans hbound
  · exact (hpiece true false).trans hbound
  · exact (hpiece false true).trans hbound
  · exact (hpiece true true).trans hbound

end CriticalCollapse.Znorm186

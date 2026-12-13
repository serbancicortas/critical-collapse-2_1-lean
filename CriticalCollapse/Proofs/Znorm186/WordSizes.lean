module

public import CriticalCollapse.Proofs.Znorm186.JetNorm
public import CriticalCollapse.Proofs.Znorm186.JetBounds

@[expose] public section
namespace CriticalCollapse.Znorm186
open Set ZClass ReadyD179 Loc4 Loc4b Flat GtCt14 CtxSmall
open scoped ENNReal

/-- Graph nodes CTX-MT2 and C3X-H2/H3: a chosen foldr word is included in its source maximum. -/
theorem foldr_zSemi_le_size (D : Set (ℝ × ℝ)) (α : ℝ) (w : List Bool) (f : ℝ × ℝ → ℝ) :
    zSemi α D (w.foldr (fun b g => pd D b g) f) ≤ c3xWeightedDerivativeSize w.length α D f := by
  have hh := le_iSup (fun v : Fin w.length → Bool =>
    zSemi α D ((List.ofFn v).foldr (fun b g => pd D b g) f)) w.get
  simpa only [List.ofFn_get,c3xWeightedDerivativeSize] using hh

/-- Graph nodes CTX-MT2 and C3X-H2/H3: reversal identifies the two existing word conventions. -/
theorem flatWord_eq_foldr_reverse (D : Set (ℝ × ℝ)) (w : List Bool) (f : ℝ × ℝ → ℝ) :
    flatWordDerivative D w f = w.reverse.foldr (fun b g => pd D b g) f := by
  rw [flatWord_eq_wordPartial_reverse,foldr_pd_eq_wordPartial]

/-- Graph nodes CTX-MT2 and C3X-H2/H3: the two source top Z carriers agree at every order. -/
theorem weightedSize_eq_zTop (n : ℕ) (α : ℝ) (D : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) :
    c3xWeightedDerivativeSize n α D f = zTop n α D f := by
  apply le_antisymm
  · unfold c3xWeightedDerivativeSize
    refine iSup_le fun w => ?_
    have he := flatWord_eq_foldr_reverse D (List.ofFn w).reverse f
    rw [List.reverse_reverse] at he
    rw [← he]
    simpa only [List.length_reverse,List.length_ofFn] using word_zSemi_le_zTop D α (List.ofFn w).reverse f
  · unfold zTop
    refine iSup_le fun w => ?_
    rw [flatWord_eq_foldr_reverse]
    simpa only [List.length_reverse,List.length_ofFn] using foldr_zSemi_le_size D α (List.ofFn w).reverse f

/-- Graph nodes CTX-MT2 and C3X-H2:
the independently landed level-two carriers denote exactly the same Z2. -/
theorem levelTwoSize_eq_zTwo (α : ℝ) (D : Set (ℝ × ℝ)) (X : Triple) :
    levelTwoSize α D X = zTwo α D X := by
  simp only [levelTwoSize,zTwo,weightedSize_eq_zTop]

end CriticalCollapse.Znorm186

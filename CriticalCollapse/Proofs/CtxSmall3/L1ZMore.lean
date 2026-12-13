module

public import CriticalCollapse.Proofs.CtxSmall3.L1ZLevels

@[expose] public section

namespace CriticalCollapse.CtxSmall3

open Set CentreExt DoubleNull Loc4b Loc4 SmallSet2 CtxSmall CtxSmall2 ZClass
open scoped ENNReal

/-- Graph node CTX-L1: the actual averaged
radius R has the source bound `‖R‖_Z ≤ 4k` on the closed sideways
triangle, including its centre. The value and first-jet estimates come
from the radius equation's average, with no separate source hypothesis. -/
theorem ctxL1_avgRadius_zNorm {Λ t₀ δ α k : ℝ} {F : ℝ → ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hα : 1/2 < α) (hα1 : α < 1)
    {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hX : X ∈ classUJ Λ F t₀ δ)
    (hκ : LowerOrderSizeBound Λ k (deltaJ t₀ δ)
      (fun p => Real.exp (X.2.1 p)) X.1 X.2.2 (loc4R t₀ δ X.1)) :
    zNorm α (deltaJ t₀ δ) (loc4R t₀ δ X.1) ≤ ENNReal.ofReal (4*k) := by
  rcases hκ with ⟨hk,hΛ,hω0,hexp,hr1,hr2,hω1,hφ1,hQ0,hQ1⟩
  have hRreg : ContDiffOn ℝ 1 (loc4R t₀ δ X.1) (deltaJ t₀ δ) :=
    (loc4Prod_R t₀ hδ 1 (hX.1.of_le (by norm_num))).1
  have h0 : ∀ p ∈ deltaJ t₀ δ, |loc4R t₀ δ X.1 p| ≤ k := by
    apply ctxL1_avgRadius_value
    intro p hp
    have h := hr1 true p hp
    simpa [pd] using h
  have h1 := ctxL1_avgRadius_first hδ (hX.1.of_le (by norm_num)) hr2
  exact ctxL1_zNorm_le_four hδ hδ1 hα hα1 (by linarith) hRreg h0 h1

end CriticalCollapse.CtxSmall3

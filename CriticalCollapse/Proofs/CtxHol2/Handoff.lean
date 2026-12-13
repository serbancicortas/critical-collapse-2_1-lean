module

public import CriticalCollapse.Proofs.CtxHol2.LevelOne
public import CriticalCollapse.Proofs.CtxHol2.FullShort
public import CriticalCollapse.Proofs.CtxHol2.LevelTwoSupLength
public import CriticalCollapse.Proofs.CtxHol2.ScalarLevelTwo
public import CriticalCollapse.Proofs.CtxHol2.OmegaLevelTwo
public import CriticalCollapse.Proofs.CtxHol2.RadiusMixed
public import CriticalCollapse.Proofs.CtxHol2.ScalarSource

@[expose] public section

namespace CriticalCollapse.CtxHol

open Set

/-- Graph node CTX-HOL: assembly of the complete
first two source clauses with their constants quantified before all exponents,
rectangles, solutions and edge data. The full node also requires its separate
level-two Holder clause. -/
theorem ctxHol_firstTwoClauses (r₀ k : ℝ) (hr₀ : 0 < r₀) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
    ∀ Λ α u₀ v₀ a b : ℝ, 1/2 < α → α < 1 → 0 < a → a ≤ 1 → 0 < b → b ≤ 1 →
    ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    let Q := Icc u₀ (u₀+a) ×ˢ Icc v₀ (v₀+b)
    IsDoubleNullSolution 2 Λ Q Ω2 r φ → BaseBounds Λ r₀ k Q Ω2 r φ →
      interiorHolder 1 α Q Ω2 r φ ≤ ENNReal.ofReal C₁*(1+edgeOne α u₀ (u₀+a) v₀ (v₀+b) Ω2 r φ) ∧
      interiorTwoSup Q Ω2 r φ ≤ ENNReal.ofReal C₂*(1+edgeTwoSup u₀ (u₀+a) v₀ (v₀+b) Ω2 r φ) := by
  obtain ⟨C₁,hC₁,hOne⟩ := ctxHol_levelOne r₀ k hr₀
  obtain ⟨C₂,hC₂,hSup⟩ := ctxHol_levelTwoSup r₀ k hr₀
  refine ⟨C₁,C₂,hC₁.le,hC₂.le,?_⟩
  intro Λ α u₀ v₀ a b hα0 hα1 ha ha1 hb hb1 Ω2 r φ
  dsimp only
  intro hsol hbase
  exact ⟨hOne Λ α u₀ (u₀+a) v₀ (v₀+b) (by linarith) (by linarith) (by linarith) (by linarith)
      hα0 hα1 Ω2 r φ hsol hbase,
    hSup Λ u₀ (u₀+a) v₀ (v₀+b) (by linarith) (by linarith) (by linarith) (by linarith)
      Ω2 r φ hsol hbase⟩

/-- Graph node CTX-HOL: the full top-order sup
clause on long-side rectangles, with constants depending only on r0,k and a
prior bound ell on a+b, quantified before the actual side lengths and fields. -/
theorem ctxHol_longSideSup (r₀ k ell : ℝ) (hr₀ : 0 < r₀) (hell : 0 ≤ ell) :
    ∃ C : ℝ, 0 < C ∧
    ∀ Λ u₀ v₀ a b : ℝ, 0 < a → 0 < b → a+b ≤ ell →
    ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    let Q := Icc u₀ (u₀+a) ×ˢ Icc v₀ (v₀+b)
    IsDoubleNullSolution 2 Λ Q Ω2 r φ → BaseBounds Λ r₀ k Q Ω2 r φ →
      interiorTwoSup Q Ω2 r φ ≤ ENNReal.ofReal C*(1+edgeTwoSup u₀ (u₀+a) v₀ (v₀+b) Ω2 r φ) := by
  obtain ⟨C,hC,hSup⟩ := ctxHol_levelTwoSup_length r₀ k hr₀ ell hell
  refine ⟨C,hC,?_⟩
  intro Λ u₀ v₀ a b ha hb hab Ω2 r φ
  dsimp only
  intro hsol hbase
  exact hSup Λ u₀ (u₀+a) v₀ (v₀+b) (by linarith) (by linarith) (by linarith) (by linarith)
    Ω2 r φ hsol hbase

end CriticalCollapse.CtxHol

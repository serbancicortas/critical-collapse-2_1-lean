module

public import CriticalCollapse.Proofs.CtxSmall.Goursat

@[expose] public section

namespace CriticalCollapse.CtxGou2

open Set Goursat GGGou2

/-- Graph node CTX-GOU (GG-GOU extension): corrected export per. The source
hypotheses include the GT-10 edge data bound `r >= 2 r0` on `L ∪ B`
(`hrEdge`), recorded here as the source premise. The identified GT-10 C^1
fixed point with C^k edge data and C^(k+1) radius data has those orders on
the whole closed rectangle Q (any size, any quadrant, no shrinking). The
edge bound is a source hypothesis; the proof does not need it beyond
`r >= r0` on Q, so the conclusion is obtained from the earlier export. -/
theorem ctxGou_fixedPoint {Λ u₀ u₁ v₀ v₁ r₀ : ℝ}
    {X A B : ℝ × ℝ → ℝ × ℝ × ℝ}
    {XB XB' XL XL' : ℝ → ℝ × ℝ × ℝ}
    (hu : u₀ ≠ u₁) (hv : v₀ ≠ v₁) (hr₀ : 0 < r₀)
    (hX : ContDiffOn ℝ 1 X (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁))
    (hd : ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁,
      HasFDerivWithinAt X (dUV (A p) (B p)) (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) p)
    (hfix : ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁,
      goursatMap u₀ v₀ XB XB' XL XL'
        (fun Y => waveF Λ Y.1 Y.2.1 Y.2.2) (fun p => (X p,A p,B p)) p =
        (X p,A p,B p))
    (hr : ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, r₀ ≤ (X p).1)
    (hrEdge : ∀ p ∈ (uIcc u₀ u₁ ×ˢ {v₀}) ∪ ({u₀} ×ˢ uIcc v₀ v₁),
      2 * r₀ ≤ (X p).1)
    (k : ℕ) (hk : 2 ≤ k)
    (hXB : ContDiffOn ℝ k (fun u => X (u,v₀)) (uIcc u₀ u₁))
    (hXL : ContDiffOn ℝ k (fun v => X (u₀,v)) (uIcc v₀ v₁))
    (hrB : ContDiffOn ℝ (k+1 : ℕ) (fun u => (X (u,v₀)).1) (uIcc u₀ u₁))
    (hrL : ContDiffOn ℝ (k+1 : ℕ) (fun v => (X (u₀,v)).1) (uIcc v₀ v₁)) :
    ContDiffOn ℝ k X (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) ∧
    ContDiffOn ℝ (k+1 : ℕ) (fun p => (X p).1) (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) := by
  have _hEdge := hrEdge
  exact CriticalCollapse.CtxSmall.ctxGou_fixedPoint hu hv hr₀ hX hd hfix hr k hk
    hXB hXL hrB hrL

end CriticalCollapse.CtxGou2

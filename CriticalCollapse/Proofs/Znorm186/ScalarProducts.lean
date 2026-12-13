module

public import CriticalCollapse.Proofs.Znorm186.ScalarJets

@[expose] public section
namespace CriticalCollapse.Znorm186
open Set ZClass ReadyD179 CtxSmall3 CtxSmall CtxSmall2 SmallSet2 Loc4 Loc4b CentreExt DoubleNull

/-- Graph node C3X-Z2: a signed product obeys
the same bounded-algebra estimate. -/
theorem zNorm_neg_mul_bound {α : ℝ} {D : Set (ℝ × ℝ)} {a b : ℝ}
    {f g : ℝ × ℝ → ℝ} (ha : 0 ≤ a)
    (hf : zNorm α D f ≤ ENNReal.ofReal a) (hg : zNorm α D g ≤ ENNReal.ofReal b) :
    zNorm α D (fun p => -f p*g p) ≤ ENNReal.ofReal (a*b) := by
  simpa only [neg_mul,abs_neg,abs_one,one_mul,neg_one_mul] using
    zNorm_const_mul_bound (α := α) (Ω := D) (-1) (zNorm_mul_bound ha hf hg)

/-- Graph nodes C3X-H2, CTX-MT2:
the scalar-source product estimate is linear in its top factors.
Here every lower factor has Z norm at most l and every second R/phi
factor at most B; the conclusion keeps the exact MT2 coefficients. -/
theorem scalarSource_partial_zNorm_of_factors {t₀ δ α l B : ℝ}
    {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hδ : 0 < δ) (hR : ContDiffOn ℝ 2 (loc4R t₀ δ X.1) (deltaJ t₀ δ))
    (hφ : ContDiffOn ℝ 2 X.2.2 (deltaJ t₀ δ))
    (hRp : ∀ p ∈ deltaJ t₀ δ, loc4R t₀ δ X.1 p ≠ 0)
    (hl : 0 ≤ l) (hB : 0 ≤ B) (j : Bool)
    (nQ : zNorm α (deltaJ t₀ δ) (fun p => (loc4R t₀ δ X.1 p)⁻¹) ≤ ENNReal.ofReal l)
    (nQj : zNorm α (deltaJ t₀ δ) (pd (deltaJ t₀ δ) j (fun p => (loc4R t₀ δ X.1 p)⁻¹)) ≤ ENNReal.ofReal l)
    (nR : ∀ i : Bool, zNorm α (deltaJ t₀ δ) (pd (deltaJ t₀ δ) i (loc4R t₀ δ X.1)) ≤ ENNReal.ofReal l)
    (nφ : ∀ i : Bool, zNorm α (deltaJ t₀ δ) (pd (deltaJ t₀ δ) i X.2.2) ≤ ENNReal.ofReal l)
    (nRj : ∀ i : Bool, zNorm α (deltaJ t₀ δ)
      (pd (deltaJ t₀ δ) j (pd (deltaJ t₀ δ) i (loc4R t₀ δ X.1))) ≤ ENNReal.ofReal B)
    (nφj : ∀ i : Bool, zNorm α (deltaJ t₀ δ)
      (pd (deltaJ t₀ δ) j (pd (deltaJ t₀ δ) i X.2.2)) ≤ ENNReal.ofReal B) :
    zNorm α (deltaJ t₀ δ) (pd (deltaJ t₀ δ) j (scalarSource t₀ δ X)) ≤
      ENNReal.ofReal (2*l^3+4*l^2*B) := by
  let D := deltaJ t₀ δ
  let R := loc4R t₀ δ X.1
  let W := fun p => -pd D true R p*pd D true X.2.2 p + pd D false R p*pd D false X.2.2 p
  let Wj := fun p => -pd D j (pd D true R) p*pd D true X.2.2 p -
    pd D true R p*pd D j (pd D true X.2.2) p +
    pd D j (pd D false R) p*pd D false X.2.2 p +
    pd D false R p*pd D j (pd D false X.2.2) p
  have hWa := zNorm_neg_mul_bound hl (nR true) (nφ true)
  have hWb := zNorm_mul_bound hl (nR false) (nφ false)
  have hW : zNorm α D W ≤ ENNReal.ofReal (2*l^2) := by
    refine ((zNorm_add α D _ _).trans (add_le_add hWa hWb)).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  have hA : zNorm α D (fun p => -pd D j (pd D true R) p*pd D true X.2.2 p) ≤
      ENNReal.ofReal (l*B) := by
    simpa only [mul_comm B l] using zNorm_neg_mul_bound hB (nRj true) (nφ true)
  have hB' := zNorm_mul_bound hl (nR true) (nφj true)
  have hC : zNorm α D (fun p => pd D j (pd D false R) p*pd D false X.2.2 p) ≤
      ENNReal.ofReal (l*B) := by
    simpa only [mul_comm B l] using zNorm_mul_bound hB (nRj false) (nφ false)
  have hD' := zNorm_mul_bound hl (nR false) (nφj false)
  have hAB := (zNorm_sub α D _ _).trans (add_le_add hA hB')
  have hABC := (zNorm_add α D _ _).trans (add_le_add hAB hC)
  have hABCD := (zNorm_add α D _ _).trans (add_le_add hABC hD')
  have hWj : zNorm α D Wj ≤ ENNReal.ofReal (4*l*B) := by
    refine hABCD.trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  have h1 := zNorm_mul_bound hl nQj hW
  have h2 := zNorm_mul_bound hl nQ hWj
  rw [zNorm_congr (scalarSource_partial (uniqueDiffOn_deltaJ t₀ hδ) hR hφ hRp rfl j)]
  refine ((zNorm_add α D _ _).trans (add_le_add h1 h2)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith)

end CriticalCollapse.Znorm186

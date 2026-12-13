module

public import CriticalCollapse.Proofs.CtxHol2.EdgeBounds

@[expose] public section

namespace CriticalCollapse.CtxHol

open Set ZClass
open scoped ENNReal

/-- Graph node CTX-HOL: actual pure null
edge derivatives inherit the Holder bounds of the tangential within-edge data.
This lemma works at either source level without a global regularity premise. -/
theorem ctxHol_edge_holder_pairs {u₀ u₁ v₀ v₁ γ : ℝ} (hu : u₀ < u₁) (hv : v₀ < v₁)
    (j : ℕ) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ j f (Icc u₀ u₁ ×ˢ Icc v₀ v₁))
    {E : ℝ≥0∞} (hE : E ≠ ⊤)
    (hU : holderSemi1 γ (Icc u₀ u₁) (iteratedDerivWithin j (fun u => f (u,v₀)) (Icc u₀ u₁)) ≤ E)
    (hV : holderSemi1 γ (Icc v₀ v₁) (iteratedDerivWithin j (fun v => f (u₀,v)) (Icc v₀ v₁)) ≤ E) :
    let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
    (∀ u ∈ Icc u₀ u₁, ∀ u' ∈ Icc u₀ u₁,
      |((partialU Q)^[j] f) (u,v₀)-((partialU Q)^[j] f) (u',v₀)| ≤ E.toReal* |u-u'| ^γ) ∧
    (∀ v ∈ Icc v₀ v₁, ∀ v' ∈ Icc v₀ v₁,
      |((partialV Q)^[j] f) (u₀,v)-((partialV Q)^[j] f) (u₀,v')| ≤ E.toReal* |v-v'| ^γ) := by
  dsimp only
  let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
  have hQ : UniqueDiffOn ℝ Q := uniqueDiffOn_convex ((convex_Icc _ _).prod (convex_Icc _ _)) (by
    rw [interior_prod_eq,interior_Icc,interior_Icc]
    exact (nonempty_Ioo.mpr hu).prod (nonempty_Ioo.mpr hv))
  have hI : UniqueDiffOn ℝ (Icc u₀ u₁) := uniqueDiffOn_convex (convex_Icc _ _) (by
    rw [interior_Icc]; exact nonempty_Ioo.mpr hu)
  have hJ : UniqueDiffOn ℝ (Icc v₀ v₁) := uniqueDiffOn_convex (convex_Icc _ _) (by
    rw [interior_Icc]; exact nonempty_Ioo.mpr hv)
  have heU := GGGou2.iterate_partialU_edge hI hQ (show v₀ ∈ Icc v₀ v₁ from ⟨le_rfl,hv.le⟩) j hf
  have heV := GGGou2.iterate_partialV_edge hJ hQ (show u₀ ∈ Icc u₀ u₁ from ⟨le_rfl,hu.le⟩) j hf
  constructor
  · intro u hu' u' hu''
    rw [heU u hu',heU u' hu'']
    exact (abs_sub_le_holderSemi1 (ne_top_of_le_ne_top hE hU) hu' hu'').trans
      (mul_le_mul_of_nonneg_right (ENNReal.toReal_mono hE hU) (Real.rpow_nonneg (abs_nonneg _) _))
  · intro v hv' v' hv''
    rw [heV v hv',heV v' hv'']
    exact (abs_sub_le_holderSemi1 (ne_top_of_le_ne_top hE hV) hv' hv'').trans
      (mul_le_mul_of_nonneg_right (ENNReal.toReal_mono hE hV) (Real.rpow_nonneg (abs_nonneg _) _))

end CriticalCollapse.CtxHol

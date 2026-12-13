module

public import CriticalCollapse.Proofs.GGGou2.RectangleRegularity
public import CriticalCollapse.Proofs.GGGou.WaveC3

@[expose] public section

namespace CriticalCollapse.GGGou2

open Set Goursat GGGou

/-- Graph node GG-GOU (GTCONT-GAPS L.80): a nondegenerate characteristic rectangle
has nonempty interior, irrespective of the corner or the quadrant. -/
theorem rectangle_interior_nonempty {u₀ u₁ v₀ v₁ : ℝ} (hu : u₀ ≠ u₁) (hv : v₀ ≠ v₁) :
    (interior (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁)).Nonempty := by
  rw [interior_prod_eq, uIcc, uIcc, interior_Icc, interior_Icc]
  exact (nonempty_Ioo.mpr (inf_lt_sup.mpr hu)).prod
    (nonempty_Ioo.mpr (inf_lt_sup.mpr hv))

/-- Graph node GG-GOU (GTCONT-GAPS L.94-162), `k = 2`: the slice result of
`GGGou.ggGou_secondOrder` gives `ContDiffOn ℝ 2 X Q`. -/
theorem ggGou_contDiffOn_two {Λ u₀ u₁ v₀ v₁ : ℝ} {X A B : ℝ × ℝ → ℝ × ℝ × ℝ}
    (hu : u₀ ≠ u₁) (hv : v₀ ≠ v₁) (hsol : IsC1WaveSolution Λ u₀ u₁ v₀ v₁ X A B)
    (hr : ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, 0 < (X p).1)
    (hXB : ContDiffOn ℝ 2 (fun u => X (u, v₀)) (uIcc u₀ u₁))
    (hXL : ContDiffOn ℝ 2 (fun v => X (u₀, v)) (uIcc v₀ v₁)) :
    ContDiffOn ℝ 2 X (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) := by
  obtain ⟨Auu, Bvv, h1, h2, h3, h4, h5, h6, h7⟩ := ggGou_secondOrder hu hv hsol hr hXB hXL
  have hint := rectangle_interior_nonempty hu hv
  have hA : ContDiffOn ℝ 1 A (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) :=
    contDiffOn_succ_of_slices (n := 0) (convex_uIcc _ _) (convex_uIcc _ _) hint hsol.2.1
      (contDiffOn_zero.mpr h1) (contDiffOn_zero.mpr h3) h4 h6
  have hB : ContDiffOn ℝ 1 B (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) :=
    contDiffOn_succ_of_slices (n := 0) (convex_uIcc _ _) (convex_uIcc _ _) hint hsol.2.2.1
      (contDiffOn_zero.mpr h3) (contDiffOn_zero.mpr h2) h7 h5
  exact contDiffOn_succ_of_slices (n := 1) (convex_uIcc _ _) (convex_uIcc _ _) hint
    hsol.1 hA hB hsol.2.2.2.1 hsol.2.2.2.2.1

/-- Graph node GG-GOU (GTCONT-GAPS L.94-162), `k = 3`: the complete third-order
slice result gives third-order continuous differentiability on the whole closed rectangle. -/
theorem ggGou_contDiffOn_three {Λ u₀ u₁ v₀ v₁ : ℝ} {X A B : ℝ × ℝ → ℝ × ℝ × ℝ}
    (hu : u₀ ≠ u₁) (hv : v₀ ≠ v₁) (hsol : IsC1WaveSolution Λ u₀ u₁ v₀ v₁ X A B)
    (hr : ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, 0 < (X p).1)
    (hXB : ContDiffOn ℝ 3 (fun u => X (u, v₀)) (uIcc u₀ u₁))
    (hXL : ContDiffOn ℝ 3 (fun v => X (u₀, v)) (uIcc v₀ v₁)) :
    ContDiffOn ℝ 3 X (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) := by
  obtain ⟨Auu, Bvv, Auuu, Bvvv, DuF, DvF, h1, h2, h3, h4, h5, h6, h7,
    k1, k2, k3, k4, k5, k6, k7, k8, k9, k10⟩ := ggGou_thirdOrder hu hv hsol hr hXB hXL
  have hint := rectangle_interior_nonempty hu hv
  have hAuu : ContDiffOn ℝ 1 Auu (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) :=
    contDiffOn_succ_of_slices (n := 0) (convex_uIcc _ _) (convex_uIcc _ _) hint h1
      (contDiffOn_zero.mpr k1) (contDiffOn_zero.mpr k3) k5 k6
  have hBvv : ContDiffOn ℝ 1 Bvv (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) :=
    contDiffOn_succ_of_slices (n := 0) (convex_uIcc _ _) (convex_uIcc _ _) hint h2
      (contDiffOn_zero.mpr k4) (contDiffOn_zero.mpr k2) k9 k10
  have hF : ContDiffOn ℝ 1 (fun p => waveF Λ (X p) (A p) (B p))
      (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) :=
    contDiffOn_succ_of_slices (n := 0) (convex_uIcc _ _) (convex_uIcc _ _) hint h3
      (contDiffOn_zero.mpr k3) (contDiffOn_zero.mpr k4) k7 k8
  have hA : ContDiffOn ℝ 2 A (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) :=
    contDiffOn_succ_of_slices (n := 1) (convex_uIcc _ _) (convex_uIcc _ _) hint hsol.2.1 hAuu hF h4 h6
  have hB : ContDiffOn ℝ 2 B (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) :=
    contDiffOn_succ_of_slices (n := 1) (convex_uIcc _ _) (convex_uIcc _ _) hint hsol.2.2.1 hF hBvv h7 h5
  exact contDiffOn_succ_of_slices (n := 2) (convex_uIcc _ _) (convex_uIcc _ _) hint
    hsol.1 hA hB hsol.2.2.2.1 hsol.2.2.2.2.1

end CriticalCollapse.GGGou2

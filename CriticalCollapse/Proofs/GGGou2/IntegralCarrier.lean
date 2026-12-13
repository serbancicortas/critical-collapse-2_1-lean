module

public import CriticalCollapse.Proofs.GGGou2.Directional
public import CriticalCollapse.Proofs.GGGou2.LowOrders
public import CriticalCollapse.Proofs.Goursat.GoursatC1

@[expose] public section

namespace CriticalCollapse.GGGou2

open Set Goursat

/-- The vector-valued extension of frozen `partialU`: the within-domain full
derivative evaluated at `(1,0)` (GTCONT-GAPS L.70, L.83-85). -/
noncomputable def vectorU {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : Set (ℝ × ℝ)) (f : ℝ × ℝ → E) (p : ℝ × ℝ) : E :=
  fderivWithin ℝ f Q p (1, 0)

/-- The vector-valued extension of frozen `partialV`, with the same within-domain
convention (GTCONT-GAPS L.70, L.83-85). -/
noncomputable def vectorV {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : Set (ℝ × ℝ)) (f : ℝ × ℝ → E) (p : ℝ × ℝ) : E :=
  fderivWithin ℝ f Q p (0, 1)

/-- Minimal integral-system carrier for (H1)-(H2) of GG-GOU, GTCONT-GAPS
L.81-86. Positivity and the edge regularity (H3) are supplied separately.
All derivative fields are canonical within-domain derivatives, with no extra unknowns. -/
def IsIntegralWaveSolution (Λ u₀ u₁ v₀ v₁ : ℝ) (X : ℝ × ℝ → ℝ × ℝ × ℝ) : Prop :=
  let Q := uIcc u₀ u₁ ×ˢ uIcc v₀ v₁
  let A := vectorU Q X
  let B := vectorV Q X
  ContDiffOn ℝ 1 X Q ∧
    (∀ p ∈ Q, A p = A (p.1, v₀) + ∫ t in v₀..p.2, waveF Λ (X (p.1, t)) (A (p.1, t)) (B (p.1, t))) ∧
    (∀ p ∈ Q, B p = B (u₀, p.2) + ∫ s in u₀..p.1, waveF Λ (X (s, p.2)) (A (s, p.2)) (B (s, p.2)))

/-- Graph node GG-GOU (GTCONT-GAPS L.88-90): (H1)-(H2) imply the checked
landed `IsC1WaveSolution` carrier. This discharges the integral-to-differential
identification instead of assuming a mixed derivative in the main theorem. -/
theorem isC1WaveSolution_of_integral {Λ u₀ u₁ v₀ v₁ : ℝ} {X : ℝ × ℝ → ℝ × ℝ × ℝ}
    (hu : u₀ ≠ u₁) (hv : v₀ ≠ v₁) (hsol : IsIntegralWaveSolution Λ u₀ u₁ v₀ v₁ X)
    (hr : ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, 0 < (X p).1) :
    IsC1WaveSolution Λ u₀ u₁ v₀ v₁ X
      (vectorU (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) X)
      (vectorV (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) X) := by
  let I := uIcc u₀ u₁
  let J := uIcc v₀ v₁
  let Q := I ×ˢ J
  let A := vectorU Q X
  let B := vectorV Q X
  obtain ⟨hX, h2u, _⟩ := hsol
  have hQ : UniqueDiffOn ℝ Q := uniqueDiffOn_convex ((convex_uIcc _ _).prod (convex_uIcc _ _))
    (rectangle_interior_nonempty hu hv)
  have hD : ContDiffOn ℝ 0 (fderivWithin ℝ X Q) Q := hX.fderivWithin hQ (by norm_num)
  have hAc : ContinuousOn A Q := (hD.clm_apply contDiffOn_const).continuousOn
  have hBc : ContinuousOn B Q := (hD.clm_apply contDiffOn_const).continuousOn
  have hdu : ∀ p ∈ Q, HasDerivWithinAt (fun s => X (s, p.2)) (A p) I p.1 :=
    fun p hp => hasDerivWithinAt_sliceU hp (hX.differentiableOn one_ne_zero p hp)
  have hdv : ∀ p ∈ Q, HasDerivWithinAt (fun t => X (p.1, t)) (B p) J p.2 := by
    intro p hp
    have hl : HasDerivWithinAt (fun t : ℝ => (p.1, t)) (0, 1) J p.2 :=
      (hasDerivWithinAt_const p.2 J p.1).prodMk (hasDerivWithinAt_id p.2 J)
    exact (hX.differentiableOn one_ne_zero p hp).hasFDerivWithinAt.comp_hasDerivWithinAt p.2 hl
      (show MapsTo (fun t : ℝ => (p.1, t)) J Q from fun t ht => ⟨hp.1, ht⟩)
  let F : ℝ × ℝ → ℝ × ℝ × ℝ := fun p => waveF Λ (X p) (A p) (B p)
  have hFc : ContinuousOn F Q :=
    (continuousOn_waveF Λ).comp (hX.continuousOn.prodMk (hAc.prodMk hBc))
      (fun p hp => (hr p hp).ne')
  refine ⟨hX.continuousOn, hAc, hBc, hdu, hdv, fun p hp => ?_⟩
  have hslice : ContinuousOn (fun t => F (p.1, t)) J := continuousOn_sliceV hFc hp.1 subset_rfl
  have hext : Continuous (fun t => F (p.1, projI v₀ v₁ t)) := continuous_comp_projI hslice
  have hd := (hext.integral_hasStrictDerivAt v₀ p.2).hasDerivAt.const_add (A (p.1, v₀))
  rw [projI_of_mem hp.2] at hd
  have heq : EqOn (fun t => A (p.1, t))
      (fun t => A (p.1, v₀) + ∫ s in v₀..t, F (p.1, projI v₀ v₁ s)) J := by
    intro t ht
    have h2 : ∀ q ∈ Q, A q = A (q.1, v₀) + ∫ s in v₀..q.2, F (q.1, s) := h2u
    change A (p.1, t) = _
    rw [h2 (p.1, t) ⟨hp.1, ht⟩]
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    change F (p.1, s) = F (p.1, projI v₀ v₁ s)
    rw [projI_of_mem ((uIcc_subset_uIcc left_mem_uIcc ht) hs)]
  exact hd.hasDerivWithinAt.congr_of_mem heq hp.2

end CriticalCollapse.GGGou2

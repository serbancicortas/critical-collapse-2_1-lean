module

public import CriticalCollapse.Proofs.BpTsc.SegmentCalculus

@[expose] public section
namespace CriticalCollapse.BpChainB
open Set MeasureTheory

/-- BP-PERT-LOC#exact-representations (R3),:
FTC for a difference of fields on two solution domains. The derivative in each
integrand is taken within that field's own domain. Boundary matching is the
source v=0 identity; this helper does not assert the other five representations. -/
theorem outgoing_difference_primitive {D E : Set (ℝ × ℝ)}
    {f g : ℝ × ℝ → ℝ} {u v : ℝ} (hv : 0 ≤ v)
    (hD : UniqueDiffOn ℝ D) (hE : UniqueDiffOn ℝ E)
    (hf : ContDiffOn ℝ 1 f D) (hg : ContDiffOn ℝ 1 g E)
    (hsegD : ∀ t ∈ Icc 0 v, (u, t) ∈ D)
    (hsegE : ∀ t ∈ Icc 0 v, (u, t) ∈ E)
    (hmatch : f (u, 0) = g (u, 0)) :
    f (u, v) - g (u, v) =
      ∫ t in (0 : ℝ)..v, (partialV D f (u, t) - partialV E g (u, t)) := by
  by_cases hv0 : v = 0
  · subst v
    simp [hmatch]
  have hvp : 0 < v := lt_of_le_of_ne hv (Ne.symm hv0)
  have hfC : ContinuousOn (fun t => f (u, t)) (Icc 0 v) :=
    hf.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) hsegD
  have hgC : ContinuousOn (fun t => g (u, t)) (Icc 0 v) :=
    hg.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) hsegE
  have hdfC : ContinuousOn (fun t => partialV D f (u, t)) (Icc 0 v) :=
    (DoubleNull.contDiffOn_partialV (n := 0) hf hD).continuousOn.comp
      (continuousOn_const.prodMk continuousOn_id) hsegD
  have hdgC : ContinuousOn (fun t => partialV E g (u, t)) (Icc 0 v) :=
    (DoubleNull.contDiffOn_partialV (n := 0) hg hE).continuousOn.comp
      (continuousOn_const.prodMk continuousOn_id) hsegE
  have hF := BpTsc.outgoing_ftc hvp hsegD
    (fun t ht => hf.differentiableOn (by norm_num) (u, t) (hsegD t ht)) hfC hdfC
  have hG := BpTsc.outgoing_ftc hvp hsegE
    (fun t ht => hg.differentiableOn (by norm_num) (u, t) (hsegE t ht)) hgC hdgC
  rw [intervalIntegral.integral_sub (hdfC.intervalIntegrable_of_Icc hv)
    (hdgC.intervalIntegrable_of_Icc hv), hF, hG, hmatch]
  ring

/-- BP-PERT-LOC#exact-representations (R3): the radius representation follows
in the frozen solution carrier, without assuming an integral representation. -/
theorem bpPertLoc_radius_representation {D E : Set (ℝ × ℝ)}
    {Ol rl phil O0 r0 phi0 : ℝ × ℝ → ℝ} {Λ u v : ℝ}
    (hl : IsDoubleNullSolution 2 Λ D Ol rl phil)
    (h0 : IsDoubleNullSolution 2 Λ E O0 r0 phi0) (hv : 0 ≤ v)
    (hsegD : ∀ t ∈ Icc 0 v, (u, t) ∈ D)
    (hsegE : ∀ t ∈ Icc 0 v, (u, t) ∈ E)
    (hmatch : rl (u, 0) = r0 (u, 0)) :
    rl (u, v) - r0 (u, v) =
      ∫ t in (0 : ℝ)..v, (partialV D rl (u, t) - partialV E r0 (u, t)) :=
  outgoing_difference_primitive hv hl.2.1 h0.2.1
    (hl.2.2.2.1.of_le (by norm_num)) (h0.2.2.2.1.of_le (by norm_num)) hsegD hsegE hmatch

end CriticalCollapse.BpChainB

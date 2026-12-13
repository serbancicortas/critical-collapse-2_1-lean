module

public import CriticalCollapse.Proofs.BnChainE.SourceBoundary
public import CriticalCollapse.Proofs.BnChainE.TopDataRegularity

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainE

open Set

/-- Graph node BND-BULK, tangential top jets of actual fields
. Both the first and second
closed-interval data derivatives are the frozen outgoing partials.
Ingoing derivatives are not needed at this boundary. -/
theorem bndBulk_top_trace_jets
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set (ℝ × ℝ)} {X : ℝ × ℝ → E} {c lo hi : ℝ}
    (hI : lo < hi) (hD : UniqueDiffOn ℝ D) (hX : ContDiffOn ℝ 2 X D)
    (hm : MapsTo (fun ξ => (c,ξ)) (Icc lo hi) D) {ξ : ℝ} (hξ : ξ ∈ Icc lo hi) :
    iteratedDerivWithin 1 (fun ξ => X (c,ξ)) (Icc lo hi) ξ = bndPartial D (0,1) X (c,ξ) ∧
    iteratedDerivWithin 2 (fun ξ => X (c,ξ)) (Icc lo hi) ξ =
      bndPartial D (0,1) (bndPartial D (0,1) X) (c,ξ) := by
  have hpath (ξ : ℝ) : HasDerivAt (fun ξ : ℝ => (c,ξ)) (0,1) ξ :=
    (hasDerivAt_const ξ c).prodMk (hasDerivAt_id ξ)
  have he : EqOn (derivWithin (fun ξ => X (c,ξ)) (Icc lo hi))
      (fun ξ => bndPartial D (0,1) X (c,ξ)) (Icc lo hi) := by
    intro ξ hξ
    exact bndData_fibre_derivative hI (hX.differentiableOn two_ne_zero) hpath hm hξ
  refine ⟨by simpa only [iteratedDerivWithin_one] using he hξ,?_⟩
  rw [show (2:ℕ)=1+1 from rfl,iteratedDerivWithin_succ,iteratedDerivWithin_one,
    derivWithin_congr he (he hξ)]
  exact bndData_fibre_derivative hI
    ((bndBulk_partial_regular (0,1) hD hX).differentiableOn one_ne_zero) hpath hm hξ

/-- Graph node BND-BULK, the V boundary error is controlled
by the actual source top-data error.
The l1 norm is exactly the sum of the six tangential errors. -/
theorem bndBulk_top_error_controls_V
    {D Q : Set (ℝ × ℝ)} {X Y : ℝ × ℝ → ℝ × ℝ × ℝ} {c lo hi : ℝ}
    (hI : lo < hi) (hD : UniqueDiffOn ℝ D) (hQ : UniqueDiffOn ℝ Q)
    (hX : ContDiffOn ℝ 2 X D) (hY : ContDiffOn ℝ 2 Y Q)
    (hmX : MapsTo (fun ξ => (c,ξ)) (Icc lo hi) D)
    (hmY : MapsTo (fun ξ => (c,ξ)) (Icc lo hi) Q)
    {ξ : ℝ} (hξ : ξ ∈ Icc lo hi) :
    ‖bndL1PairEquiv (bndV D X (c,ξ)-bndV Q Y (c,ξ))‖ ≤
      bndTopError (Icc lo hi) (fun ξ => X (c,ξ)) (fun ξ => Y (c,ξ)) ξ := by
  obtain ⟨hX₁,hX₂⟩ := bndBulk_top_trace_jets hI hD hX hmX hξ
  obtain ⟨hY₁,hY₂⟩ := bndBulk_top_trace_jets hI hQ hY hmY hξ
  simp only [bndV,Prod.mk_sub_mk,bndBulk_l1_pair,bndTopError,
    Finset.sum_range_succ,Finset.sum_range_zero,zero_add,hX₁,hX₂,hY₁,hY₂]
  linarith [norm_nonneg (bndL1FieldEquiv
    (iteratedDerivWithin 0 (fun ξ => X (c,ξ)) (Icc lo hi) ξ-
      iteratedDerivWithin 0 (fun ξ => Y (c,ξ)) (Icc lo hi) ξ))]

end CriticalCollapse.BnChainE

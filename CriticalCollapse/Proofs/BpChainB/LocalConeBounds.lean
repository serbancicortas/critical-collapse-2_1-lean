module

public import CriticalCollapse.Proofs.BpChainB.LocalBlueshift
public import CriticalCollapse.Proofs.BpChainB.LinearisationAlgebra

@[expose] public section
namespace CriticalCollapse.BpChainB
open Set MeasureTheory Model2

/-- BP-PERT-LOC(c,d),:
the actual b_lambda primitive is nonnegative and uniformly bounded on a
compact regular positive-radius rectangle. -/
theorem local_cone_bounds {D : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ}
    {L u0 uTop sigma : ℝ} (hL : 0 ≤ L)
    (hs : IsDoubleNullSolution 2 (-L) D O r phi)
    (hu : u0 ≤ uTop) (hv : 0 ≤ sigma)
    (hKD : Icc u0 uTop ×ˢ Icc 0 sigma ⊆ D)
    (hrv : ∀ q ∈ Icc u0 uTop ×ˢ Icc 0 sigma, 0 < partialV D r q)
    (hr : ∀ q ∈ Icc u0 uTop ×ˢ Icc 0 sigma, 0 ≤ r q) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ q ∈ Icc u0 uTop ×ˢ Icc 0 sigma,
      0 ≤ coneB L u0 D O r q ∧ coneB L u0 D O r q ≤ B := by
  let K := Icc u0 uTop ×ˢ Icc 0 sigma
  let F := fun q => (L/2)*r q*renormLapse D O r q
  have hgc := gamma_continuousOn hs hKD (fun q hq => (hrv q hq).ne')
  have hFc : ContinuousOn F K := ((hs.2.2.2.1.continuousOn.mono hKD).const_mul (L/2)).mul hgc
  obtain ⟨N,hN⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hFc.abs
  let M := max 0 N
  have hM : 0 ≤ M := le_max_left _ _
  refine ⟨M*(uTop-u0),mul_nonneg hM (sub_nonneg.mpr hu),?_⟩
  intro q hq
  have hsub : ∀ t ∈ Icc u0 q.1, (t,q.2) ∈ K := fun t ht =>
    ⟨⟨ht.1,ht.2.trans hq.1.2⟩,hq.2⟩
  constructor
  · apply intervalIntegral.integral_nonneg hq.1.1
    intro t ht
    have hg : 0 < renormLapse D O r (t,q.2) :=
      div_pos (hs.2.2.2.2.2.1 _ (hKD (hsub t ht))) (hrv _ (hsub t ht))
    have := hr _ (hsub t ht)
    positivity
  · have hi := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := u0) (b := q.1) (f := fun t => F (t,q.2)) (C := M) (fun t ht => ?_)
    · rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hq.1.1)] at hi
      have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_right hq.1.2 u0) hM
      exact (le_abs_self _).trans (hi.trans hmul)
    · rw [Real.norm_eq_abs]
      exact (hN (mem_image_of_mem _ (hsub t ⟨(uIoc_of_le hq.1.1 ▸ ht).1.le,(uIoc_of_le hq.1.1 ▸ ht).2⟩))).trans (le_max_right _ _)

/-- BP-PERT-LOC(d),:
the exponential expansion of b_lambda follows from its proved height bound
and the actual compact-field bounds. -/
theorem local_cone_expansion {D : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ}
    {L u0 uTop sigma : ℝ} (hL : 0 ≤ L)
    (hs : IsDoubleNullSolution 2 (-L) D O r phi)
    (hu : u0 ≤ uTop) (hv : 0 ≤ sigma)
    (hKD : Icc u0 uTop ×ˢ Icc 0 sigma ⊆ D)
    (hrv : ∀ q ∈ Icc u0 uTop ×ˢ Icc 0 sigma, 0 < partialV D r q)
    (hr : ∀ q ∈ Icc u0 uTop ×ˢ Icc 0 sigma, 0 ≤ r q) :
    ∃ C : ℝ, 0 < C ∧ ∀ q ∈ Icc u0 uTop ×ˢ Icc 0 sigma,
      |Real.exp (coneB L u0 D O r q)-Real.exp (coneB L u0 D O r (q.1,0))| ≤ C*q.2 := by
  obtain ⟨B,hB,hbounds⟩ := local_cone_bounds hL hs hu hv hKD hrv hr
  obtain ⟨K,hK,hLip⟩ := bpPertLoc_blueshift_lipschitz hL hs hu hv hKD (fun q hq => (hrv q hq).ne')
  refine ⟨Real.exp B*K,by positivity,?_⟩
  intro q hq
  have hq0 : (q.1,(0 : ℝ)) ∈ Icc u0 uTop ×ˢ Icc 0 sigma := ⟨hq.1,le_rfl,hv⟩
  have hh := exp_difference_le (coneB L u0 D O r q) (coneB L u0 D O r (q.1,0))
  have hm : max (Real.exp (coneB L u0 D O r q)) (Real.exp (coneB L u0 D O r (q.1,0))) ≤ Real.exp B :=
    max_le (Real.exp_le_exp.mpr (hbounds q hq).2) (Real.exp_le_exp.mpr (hbounds _ hq0).2)
  have hh' := mul_le_mul hm (hLip q hq) (abs_nonneg _) (Real.exp_pos B).le
  nlinarith only [hh,hh']

end CriticalCollapse.BpChainB

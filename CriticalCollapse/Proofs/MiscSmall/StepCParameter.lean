module

public import CriticalCollapse.Proofs.MiscSmall.StepCIntegralBounds
public import CriticalCollapse.Proofs.BpTsc.DifferentialInequality

@[expose] public section
namespace CriticalCollapse.MiscSmall
open Set Filter intervalIntegral
open scoped Topology

/-- Graph node BP-TSC#stepC-integration (BRANCH-POSITIVE L452):
the inhomogeneous integral has its classical derivative everywhere on
the positive closed x interval, including its one-sided endpoints. -/
theorem bpTsc_F_hasDerivAt {δ x : ℝ} (hδ : 0 < δ) (hx : x ∈ Icc (tscEndpoint δ) 1) :
    HasDerivAt (tscF δ) (-(tscWeight δ x*tscForcing δ x/x)) x := by
  have hpos : ∀ t ∈ Icc x 1, 0 < t ∧ 0 < tscDen δ t :=
    fun t ht => bpTsc_den_pos hδ (hx.1.trans ht.1)
  have hdc : Continuous (tscDen δ) := by unfold tscDen; fun_prop
  have hWc : ContinuousOn (tscWeight δ) (Icc x 1) := fun t ht =>
    (bpTsc_weight_hasDerivAt (hpos t ht).1 (hpos t ht).2).continuousAt.continuousWithinAt
  have hcont : ContinuousOn (fun t => tscWeight δ t*tscForcing δ t/t) (Icc x 1) :=
    (hWc.mul (continuousOn_const.div (continuousOn_const.mul hdc.continuousOn)
      (fun t ht => mul_ne_zero (by norm_num) (hpos t ht).2.ne'))).div continuousOn_id
      (fun t ht => (hpos t ht).1.ne')
  have hpx := bpTsc_den_pos hδ hx.1
  have hca : ContinuousAt (fun t => tscWeight δ t*tscForcing δ t/t) x :=
    ((bpTsc_weight_hasDerivAt hpx.1 hpx.2).continuousAt.mul
      (continuousAt_const.div (continuousAt_const.mul hdc.continuousAt)
        (mul_ne_zero (by norm_num) hpx.2.ne'))).div continuousAt_id hpx.1.ne'
  have hm : Measurable (fun t => tscWeight δ t*tscForcing δ t/t) := by
    unfold tscWeight tscForcing tscDen
    fun_prop
  exact intervalIntegral.integral_hasDerivAt_left
    (by apply ContinuousOn.intervalIntegrable; simpa [uIcc_of_le hx.2] using hcont)
    hm.aestronglyMeasurable.stronglyMeasurableAtFilter hca

/-- Graph node BP-TSC#stepC-integration (BRANCH-POSITIVE L446–452):
the integrating-factor argument in the original time parameter. This
avoids imposing any globally differentiable extension or inverse on X. -/
theorem bpTsc_integration_param {δ a b : ℝ} {η X η' X' : ℝ → ℝ}
    (hab : a < b) (hδ : 0 < δ)
    (hX : ∀ u ∈ Icc a b, X u ∈ Icc (tscEndpoint δ) 1) (hXa : X a = 1)
    (hηd : ∀ u ∈ Icc a b, HasDerivWithinAt η (η' u) (Icc a b) u)
    (hXd : ∀ u ∈ Icc a b, HasDerivWithinAt X (X' u) (Icc a b) u)
    (hineq : ∀ u ∈ Icc a b,
      (-X' u/X u)*(tscCoefficient δ (X u)*η u-tscForcing δ (X u)) ≤ η' u) :
    ∀ u ∈ Icc a b, η a ≤ tscF δ (X u)+η u*tscWeight δ (X u) := by
  let H : ℝ → ℝ := fun u => η u*tscWeight δ (X u)+tscF δ (X u)
  let H' : ℝ → ℝ := fun u =>
    η' u*tscWeight δ (X u)+η u*(tscWeight δ (X u)*tscCoefficient δ (X u)/X u*X' u)-
      (tscWeight δ (X u)*tscForcing δ (X u)/X u)*X' u
  have hH : ∀ u ∈ Icc a b, HasDerivWithinAt H (H' u) (Icc a b) u := by
    intro u hu
    have hp := bpTsc_den_pos hδ (hX u hu).1
    have hw := (bpTsc_weight_hasDerivAt hp.1 hp.2).comp_hasDerivWithinAt u (hXd u hu)
    have hf := (bpTsc_F_hasDerivAt hδ (hX u hu)).comp_hasDerivWithinAt u (hXd u hu)
    convert ((hηd u hu).mul hw).add hf using 1
    · funext t
      rfl
    · dsimp [H']
      ring
  have hsign : ∀ u ∈ Icc a b, 0 ≤ H' u := by
    intro u hu
    have hp := bpTsc_den_pos hδ (hX u hu).1
    have hw : 0 ≤ tscWeight δ (X u) := (Real.exp_pos _).le
    have hi := mul_le_mul_of_nonneg_right (hineq u hu) hw
    have heq : H' u = tscWeight δ (X u)*
        (η' u-(-X' u/X u)*(tscCoefficient δ (X u)*η u-tscForcing δ (X u))) := by
      dsimp [H']
      ring
    rw [heq]
    nlinarith only [hi]
  have hmono : MonotoneOn H (Icc a b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun u hu => (hH u hu).continuousWithinAt)
      (fun u hu => (hH u (interior_subset hu)).mono interior_subset)
      (fun u hu => hsign u (interior_subset hu))
  intro u hu
  have hi := hmono ⟨le_rfl,hab.le⟩ hu hu.1
  have hw1 : tscWeight δ 1 = 1 := by simp [tscWeight,tscDen]
  have hf1 : tscF δ 1 = 0 := by simp [tscF]
  simp only [H,hXa,hw1,hf1,mul_one,add_zero] at hi
  linarith

end CriticalCollapse.MiscSmall

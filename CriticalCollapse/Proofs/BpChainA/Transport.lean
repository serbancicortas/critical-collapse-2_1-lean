module

public import CriticalCollapse.Proofs.BpTsc.SegmentCalculus
public import CriticalCollapse.Proofs.Ext.Gronwall
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section
namespace CriticalCollapse.BpChainA
open Set Filter Topology MeasureTheory

/-- Graph node BP-BS, calculus input:
a C3 solution supplies the landed C2 identity carrier. -/
theorem solution_two_of_three {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 3 Λ D Ω2 r φ) :
    IsDoubleNullSolution 2 Λ D Ω2 r φ := by
  exact ⟨by norm_num, hs.2.1, hs.2.2.1.of_le (by norm_num),
    hs.2.2.2.1.of_le (by norm_num), hs.2.2.2.2.1.of_le (by norm_num), hs.2.2.2.2.2⟩

/-- Graph node BP-BS, normalized-cone derivative: the within derivative of r(u,0)=-u/2 is exactly -1/2. -/
theorem normalized_incoming_du {Λ u0 v1 : ℝ} (hv1 : 0 ≤ v1)
    {Ω2 r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ (Ico u0 0 ×ˢ Icc 0 v1) Ω2 r φ)
    (hnorm : ∀ u ∈ Ico u0 0, r (u, 0) = -u / 2) {u : ℝ} (hu : u ∈ Ico u0 0) :
    partialU (Ico u0 0 ×ˢ Icc 0 v1) r (u, 0) = -1 / 2 := by
  have hline : ∀ t ∈ Ico u0 0, (t, (0 : ℝ)) ∈ Ico u0 0 ×ˢ Icc 0 v1 :=
    fun t ht => ⟨ht, le_rfl, hv1⟩
  have hd := BpTsc.traceU_derivative
    (hs.2.2.2.1.differentiableOn (by norm_num) (u, 0) (hline u hu)) hline
  have hn : HasDerivWithinAt (fun t => r (t, 0)) (-1 / 2) (Ico u0 0) u := by
    convert ((((hasDerivAt_id u).neg).div_const 2).hasDerivWithinAt.congr_of_mem hnorm hu) using 1
  exact (hd.derivWithin (uniqueDiffOn_Ico u0 0 u hu)).symm.trans
    (hn.derivWithin (uniqueDiffOn_Ico u0 0 u hu))

/-- Graph node BP-BS(c), outgoing-cone derivative: the source outgoing normalization gives derivative 1/2, including
both endpoints of the closed outgoing interval. -/
theorem normalized_outgoing_dv {Λ u0 v1 : ℝ} (hu0 : u0 < 0) (hv1 : 0 < v1)
    {Ω2 r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ (Ico u0 0 ×ˢ Icc 0 v1) Ω2 r φ)
    (hnorm : ∀ v ∈ Icc 0 v1, r (u0, v) = (v - u0) / 2) {v : ℝ} (hv : v ∈ Icc 0 v1) :
    partialV (Ico u0 0 ×ˢ Icc 0 v1) r (u0, v) = 1 / 2 := by
  have hline : ∀ t ∈ Icc 0 v1, (u0, t) ∈ Ico u0 0 ×ˢ Icc 0 v1 :=
    fun t ht => ⟨⟨le_rfl, hu0⟩, ht⟩
  have hd := BpTsc.traceV_derivative
    (hs.2.2.2.1.differentiableOn (by norm_num) (u0, v) (hline v hv)) hline
  have hn : HasDerivWithinAt (fun t => r (u0, t)) (1 / 2) (Icc 0 v1) v := by
    exact ((((hasDerivAt_id v).sub_const u0).div_const 2).hasDerivWithinAt.congr_of_mem hnorm hv)
  exact (hd.derivWithin (uniqueDiffOn_Icc hv1 v hv)).symm.trans
    (hn.derivWithin (uniqueDiffOn_Icc hv1 v hv))

/-- Graph node BP-BS(c), integration step:
the homogeneous transport equation gives its exact exponential formula.
Only ordinary derivatives in the interior of the closed integration interval
are used; its endpoint values require continuity alone. -/
theorem homogeneous_transport {a b f0 : ℝ} {k f : ℝ → ℝ} (hab : a ≤ b)
    (hk : ContinuousOn k (Icc a b)) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f (-k t * f t) t) (h0 : f a = f0) :
    f b = f0 * Real.exp (-(∫ t in a..b, k t)) := by
  let K := fun x => ∫ t in a..x, k t
  have hKc : ContinuousOn K (Icc a b) := Ext.continuousOn_primitive_Icc hab hk
  have hfc : ContinuousOn (fun t => Real.exp (K t) * f t) (Icc a b) := hKc.rexp.mul hf
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hfc
    (f' := fun _ => (0 : ℝ)) (fun t ht => ?_) (by simp)
  · have hK0 : K a = 0 := by simp [K]
    simp only [intervalIntegral.integral_zero, hK0, Real.exp_zero, one_mul, h0] at hFTC
    have hid : Real.exp (K b) * Real.exp (-K b) = 1 := by rw [← Real.exp_add]; simp
    change f b = f0 * Real.exp (-K b)
    apply mul_left_cancel₀ (Real.exp_ne_zero (K b))
    calc
      Real.exp (K b) * f b = f0 := by linarith
      _ = Real.exp (K b) * (f0 * Real.exp (-K b)) := by
        calc
          f0 = f0 * (Real.exp (K b) * Real.exp (-K b)) := by rw [hid, mul_one]
          _ = _ := by ring
  · have hdK : HasDerivAt K (k t) t := Ext.hasDerivAt_primitive_of_continuousOn hk ht
    convert hdK.exp.mul (hd t ht) using 1
    ring

/-- Graph node BP-BS(a), calculus input:
the Hawking mass is C1 on the solution domain in the frozen convention. -/
theorem mass_regular_solution {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 3 Λ D Ω2 r φ) :
    ContDiffOn ℝ 1 (hawkingMass Λ D Ω2 r) D := by
  have hr2 : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by norm_num)
  have hΩ1 : ContDiffOn ℝ 1 Ω2 D := hs.2.2.1.of_le (by norm_num)
  have hΩi : ContDiffOn ℝ 1 (fun p => (Ω2 p)⁻¹) D :=
    hΩ1.inv (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')
  have hru : ContDiffOn ℝ 1 (partialU D r) D := DoubleNull.contDiffOn_partialU hr2 hs.2.1
  have hrv : ContDiffOn ℝ 1 (partialV D r) D := DoubleNull.contDiffOn_partialV hr2 hs.2.1
  have hr1 : ContDiffOn ℝ 1 r D := hr2.of_le (by norm_num)
  unfold hawkingMass
  fun_prop

/-- Graph node BP-BS(a), outgoing monotonicity integration
: nonnegative outgoing partials imply increase. -/
theorem outgoing_ge {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 1 f D)
    {a b u : ℝ} (hab : a ≤ b) (hseg : ∀ t ∈ Icc a b, (u, t) ∈ D)
    (hsign : ∀ t ∈ Icc a b, 0 ≤ partialV D f (u, t)) :
    f (u, a) ≤ f (u, b) := by
  have hi := Energy2.integral_partialV_segment hD hf (a := a) (b := b) (u := u)
    (by simpa only [uIcc_of_le hab] using hseg)
  have hn := intervalIntegral.integral_nonneg (μ := volume) hab hsign
  linarith

end CriticalCollapse.BpChainA

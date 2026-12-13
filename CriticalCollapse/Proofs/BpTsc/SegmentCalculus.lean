module

public import CriticalCollapse.Proofs.BpTsc.Trapped
public import CriticalCollapse.Proofs.BPIds2.Identities
public import CriticalCollapse.Proofs.Gt18p.WeightedSchwarz

@[expose] public section

namespace CriticalCollapse.BpTsc

open Set Filter
open scoped Topology

/-- Graph node BP-TSC#stepC-differential-inequality, regularity input
(BRANCH-POSITIVE L.211): a development supplies the C² solution carrier. -/
theorem solution_two {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φd D Ω2 r φ) :
    IsDoubleNullSolution 2 Λ D Ω2 r φ := by
  have hs := hdev.2.2.2.2.2.1
  refine ⟨le_rfl,hs.2.1,hs.2.2.1.of_le ?_,hs.2.2.2.1.of_le ?_,
    hs.2.2.2.2.1.of_le ?_,hs.2.2.2.2.2⟩
  all_goals have hk := hs.1; norm_cast at hk ⊢ <;> omega

/-- Graph node BP-TSC#stepC-differential-inequality, calculus input
(BRANCH-POSITIVE L.430-445): incoming traces have the frozen incoming partial. -/
theorem traceU_derivative {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    {I : Set ℝ} {u v : ℝ} (hf : DifferentiableWithinAt ℝ f D (u,v))
    (hseg : ∀ t ∈ I, (t,v) ∈ D) :
    HasDerivWithinAt (fun t => f (t,v)) (partialU D f (u,v)) I u := by
  exact hf.hasFDerivWithinAt.comp_hasDerivWithinAt u
    ((hasDerivWithinAt_id u I).prodMk (hasDerivWithinAt_const u I v)) hseg

/-- Graph node BP-TSC#stepC-differential-inequality, calculus input
(BRANCH-POSITIVE L.432-437): outgoing traces have the frozen outgoing partial. -/
theorem traceV_derivative {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    {I : Set ℝ} {u v : ℝ} (hf : DifferentiableWithinAt ℝ f D (u,v))
    (hseg : ∀ t ∈ I, (u,t) ∈ D) :
    HasDerivWithinAt (fun t => f (u,t)) (partialV D f (u,v)) I v := by
  exact hf.hasFDerivWithinAt.comp_hasDerivWithinAt v
    ((hasDerivWithinAt_const v I u).prodMk (hasDerivWithinAt_id v I)) hseg

/-- Graph node BP-TSC#stepC-differential-inequality, calculus input
(BRANCH-POSITIVE L.432-437): segment FTC needs differentiability only at the
segment points, allowing logarithms and square roots on their source domains. -/
theorem outgoing_ftc {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    {a b u : ℝ} (hab : a < b) (hseg : ∀ t ∈ Icc a b, (u,t) ∈ D)
    (hf : ∀ t ∈ Icc a b, DifferentiableWithinAt ℝ f D (u,t))
    (hc : ContinuousOn (fun t => f (u,t)) (Icc a b))
    (hdc : ContinuousOn (fun t => partialV D f (u,t)) (Icc a b)) :
    ∫ t in a..b, partialV D f (u,t) = f (u,b)-f (u,a) := by
  apply intervalIntegral.integral_eq_sub_of_hasDeriv_right
    (by simpa [uIcc_of_le hab.le] using hc)
    (fun t ht => ?_)
    (by simpa [uIcc_of_le hab.le] using hdc.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hab.le)
  have ht' : t ∈ Ioo a b := by simpa [min_eq_left hab.le,max_eq_right hab.le] using ht
  have hd := traceV_derivative (hf t ⟨ht'.1.le,ht'.2.le⟩) hseg
  exact (hd.hasDerivAt (Icc_mem_nhds ht'.1 ht'.2)).hasDerivWithinAt

/-- Graph node BP-TSC#stepC-differential-inequality, analytic input
(BRANCH-POSITIVE L.432-434): the renormalized lapse is positive on a regular segment. -/
theorem gamma_pos {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φd D Ω2 r φ)
    {p : ℝ × ℝ} (hp : p ∈ D) (hv : 0 < partialV D r p) :
    0 < Model2.renormLapse D Ω2 r p :=
  div_pos (hdev.2.2.2.2.2.1.2.2.2.2.2.1 p hp) hv

/-- Graph node BP-TSC#stepC-differential-inequality, regularity input
(BRANCH-POSITIVE L.430): the Hawking mass is C¹ within a development. -/
theorem mass_regular {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φd D Ω2 r φ) :
    ContDiffOn ℝ 1 (hawkingMass Λ D Ω2 r) D := by
  have hs := solution_two hdev
  have hr2 : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by norm_num)
  have hΩ1 : ContDiffOn ℝ 1 Ω2 D := hs.2.2.1.of_le (by norm_num)
  have hΩi : ContDiffOn ℝ 1 (fun p => (Ω2 p)⁻¹) D :=
    hΩ1.inv (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')
  have hru : ContDiffOn ℝ 1 (partialU D r) D := DoubleNull.contDiffOn_partialU hr2 hs.2.1
  have hrv := dvRadius_regular hdev
  have hr1 : ContDiffOn ℝ 1 r D := hr2.of_le (by norm_num)
  unfold hawkingMass
  fun_prop

end CriticalCollapse.BpTsc

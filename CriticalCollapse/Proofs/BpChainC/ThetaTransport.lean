module

public import CriticalCollapse.Proofs.Model2.Restrict
public import CriticalCollapse.Proofs.BpChainB.ErrorBound
public import CriticalCollapse.Proofs.BpChainB.FieldCalculus
public import CriticalCollapse.Proofs.BpChainA.Transport

@[expose] public section
namespace CriticalCollapse.BpChainC
open Set Filter Topology Model2

/-- BP-PERT#improve-A3,: the actual theta
difference satisfies its inhomogeneous transport equation with the source
Err. Derivatives restrict to the common rectangle and retain each solution's
own frozen derivative domain inside its theta field. -/
theorem bpPert_theta_difference_transport {L : ℝ} {E D Q : Set (ℝ × ℝ)}
    {O0 r0 φ0 O r φ : ℝ × ℝ → ℝ}
    (hs0 : IsDoubleNullSolution 2 (-L) E O0 r0 φ0)
    (hs : IsDoubleNullSolution 2 (-L) D O r φ)
    (hQE : Q ⊆ E) (hQD : Q ⊆ D) (hQ : UniqueDiffOn ℝ Q)
    {q : ℝ × ℝ} (hq : q ∈ Q) (hr0 : 0 < r0 q) (hr : 0 < r q)
    (hv0 : partialV E r0 q ≠ 0) (hv : partialV D r q ≠ 0) :
    partialU Q (fun q => renormDvPhi D r φ q - renormDvPhi E r0 φ0 q) q =
      (L/2) * r q * renormLapse D O r q *
        (renormDvPhi D r φ q - renormDvPhi E r0 φ0 q) +
      BpChainB.perturbationError L E D O0 r0 φ0 O r φ q := by
  have hd0 := BpChainB.theta_differentiable hs0 (hQE hq) hr0 hv0
  have hd := BpChainB.theta_differentiable hs (hQD hq) hr hv
  rw [DoubleNull.partialU_sub (hQ q hq) (hd.mono hQD) (hd0.mono hQE),
    Model2.partialU_subset hQD hQ hq hd,Model2.partialU_subset hQE hQ hq hd0,
    BPIds2.bpIds_duTheta_offCentre hs (hQD hq) hr hv,
    BPIds2.bpIds_duTheta_offCentre hs0 (hQE hq) hr0 hv0]
  unfold BpChainB.perturbationError
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

/-- BP-PERT#improve-A3, integrated representation: the integrating factor solves the inhomogeneous source equation.
Only interior ordinary derivatives are required, with continuity at both
endpoints; no representation formula is a proof premise. -/
theorem bpPert_theta_inhomogeneous_transport {a b : ℝ} {k f err : ℝ → ℝ}
    (hab : a ≤ b) (hk : ContinuousOn k (Icc a b))
    (hf : ContinuousOn f (Icc a b)) (he : ContinuousOn err (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f (k t * f t + err t) t) :
    f b = Real.exp (∫ t in a..b, k t) *
      (f a + ∫ t in a..b, err t * Real.exp (-(∫ s in a..t, k s))) := by
  let K := fun t => ∫ s in a..t, k s
  have hKc : ContinuousOn K (Icc a b) := Ext.continuousOn_primitive_Icc hab hk
  have hfc : ContinuousOn (fun t => Real.exp (-K t) * f t) (Icc a b) := hKc.neg.rexp.mul hf
  have hiec : ContinuousOn (fun t => err t * Real.exp (-K t)) (Icc a b) := he.mul hKc.neg.rexp
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hfc
    (f' := fun t => err t * Real.exp (-K t)) (fun t ht => ?_)
    (hiec.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hab)
  · have hKa : K a = 0 := by simp [K]
    rw [hKa,neg_zero,Real.exp_zero,one_mul] at hFTC
    have hid : Real.exp (K b) * Real.exp (-K b) = 1 := by rw [← Real.exp_add]; simp
    change f b = Real.exp (K b) * (f a + ∫ t in a..b, err t * Real.exp (-K t))
    rw [hFTC]
    rw [show f a + (Real.exp (-K b)*f b-f a) = Real.exp (-K b)*f b by ring,
      ← mul_assoc,hid,one_mul]
  · have hdK : HasDerivAt K (k t) t := Ext.hasDerivAt_primitive_of_continuousOn hk ht
    convert hdK.neg.exp.mul (hd t ht) using 1 <;> simp only [Pi.neg_apply] <;> ring

end CriticalCollapse.BpChainC

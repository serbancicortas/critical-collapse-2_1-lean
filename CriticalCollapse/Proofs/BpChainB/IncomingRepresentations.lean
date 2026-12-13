module

public import CriticalCollapse.Proofs.BpChainB.FieldCalculus
public import CriticalCollapse.Proofs.BpChainB.Transport

@[expose] public section
namespace CriticalCollapse.BpChainB
open Set MeasureTheory Model2

/-- BP-PERT-LOC#exact-representations (R2),:
the exact exponential transport of the outgoing radius derivative along an
incoming segment, with the source initial value 1/2. -/
theorem incoming_radius_transport {D : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ}
    {L u0 u v : ℝ} (hs : IsDoubleNullSolution 2 (-L) D O r phi)
    (hu : u0 ≤ u) (hseg : ∀ t ∈ Icc u0 u, (t,v) ∈ D)
    (hrv : ∀ t ∈ Icc u0 u, partialV D r (t,v) ≠ 0)
    (h0 : partialV D r (u0,v) = 1 / 2) :
    partialV D r (u,v) = (1 / 2) * Real.exp (-coneB L u0 D O r (u,v)) := by
  have hr2 : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by norm_num)
  have hdv := (DoubleNull.contDiffOn_partialV (n := 1) hr2 hs.2.1).continuousOn.comp
    (continuous_id.prodMk continuous_const).continuousOn hseg
  have hOc := hs.2.2.1.continuousOn.comp
    (continuous_id.prodMk continuous_const).continuousOn hseg
  have hrc := hs.2.2.2.1.continuousOn.comp
    (continuous_id.prodMk continuous_const).continuousOn hseg
  have hgc : ContinuousOn (fun t => renormLapse D O r (t,v)) (Icc u0 u) := hOc.div hdv hrv
  have hk : ContinuousOn (fun t => -(L / 2) * r (t,v) * renormLapse D O r (t,v)) (Icc u0 u) :=
    (continuousOn_const.mul hrc).mul hgc
  have hh := inhomogeneous_transport (f := fun t => partialV D r (t,v))
    (k := fun t => -(L / 2) * r (t,v) * renormLapse D O r (t,v))
    (e := fun _ => 0) hu hdv hk continuousOn_const (fun t ht => ?_)
  · simp only [zero_mul, intervalIntegral.integral_zero, add_zero, h0] at hh
    rw [hh]
    have hi : (∫ t in u0..u, -(L / 2) * r (t,v) * renormLapse D O r (t,v)) =
        -coneB L u0 D O r (u,v) := by
      simp only [coneB, ← intervalIntegral.integral_neg]
      congr 1
      funext t
      ring
    rw [hi, mul_comm]
  · have hp := hseg t ⟨ht.1.le,ht.2.le⟩
    have hd := (BpTsc.traceU_derivative
      (DoubleNull.differentiableWithinAt_partialV hr2 hs.2.1 hp) hseg).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)
    convert hd using 1
    rw [BPIds2.bpIds_waveRadius hs hp (hrv t ⟨ht.1.le,ht.2.le⟩)]
    ring

/-- BP-PERT-LOC#exact-representations (R2), L.596: subtract the two exact
transport exponents to obtain the radius-derivative ratio, without assuming R2. -/
theorem bpPertLoc_radius_ratio {D E : Set (ℝ × ℝ)}
    {Ol rl phil O0 r0 phi0 : ℝ × ℝ → ℝ} {L u0 u v : ℝ}
    (hl : IsDoubleNullSolution 2 (-L) D Ol rl phil)
    (hb : IsDoubleNullSolution 2 (-L) E O0 r0 phi0)
    (hu : u0 ≤ u) (hsegD : ∀ t ∈ Icc u0 u, (t,v) ∈ D)
    (hsegE : ∀ t ∈ Icc u0 u, (t,v) ∈ E)
    (hrvl : ∀ t ∈ Icc u0 u, partialV D rl (t,v) ≠ 0)
    (hrv0 : ∀ t ∈ Icc u0 u, partialV E r0 (t,v) ≠ 0)
    (hedge : partialV D rl (u0,v) = 1 / 2 ∧ partialV E r0 (u0,v) = 1 / 2) :
    partialV D rl (u,v) / partialV E r0 (u,v) =
      Real.exp (-(L / 2) * ∫ t in u0..u,
        (rl (t,v) * renormLapse D Ol rl (t,v) - r0 (t,v) * renormLapse E O0 r0 (t,v))) := by
  have hcl : ContinuousOn (fun t => rl (t,v) * renormLapse D Ol rl (t,v)) (Icc u0 u) := by
    apply (hl.2.2.2.1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hsegD).mul
    exact (hl.2.2.1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hsegD).div
      ((DoubleNull.contDiffOn_partialV (n := 1) (hl.2.2.2.1.of_le (by norm_num)) hl.2.1).continuousOn.comp
        (continuous_id.prodMk continuous_const).continuousOn hsegD) hrvl
  have hc0 : ContinuousOn (fun t => r0 (t,v) * renormLapse E O0 r0 (t,v)) (Icc u0 u) := by
    apply (hb.2.2.2.1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hsegE).mul
    exact (hb.2.2.1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hsegE).div
      ((DoubleNull.contDiffOn_partialV (n := 1) (hb.2.2.2.1.of_le (by norm_num)) hb.2.1).continuousOn.comp
        (continuous_id.prodMk continuous_const).continuousOn hsegE) hrv0
  rw [incoming_radius_transport hl hu hsegD hrvl hedge.1,
    incoming_radius_transport hb hu hsegE hrv0 hedge.2]
  have he : (-(L / 2) * ∫ t in u0..u,
      (rl (t,v) * renormLapse D Ol rl (t,v) - r0 (t,v) * renormLapse E O0 r0 (t,v))) =
      -coneB L u0 D Ol rl (u,v) - (-coneB L u0 E O0 r0 (u,v)) := by
    rw [intervalIntegral.integral_sub (hcl.intervalIntegrable_of_Icc hu) (hc0.intervalIntegrable_of_Icc hu)]
    simp only [coneB, mul_assoc, intervalIntegral.integral_const_mul]
    ring
  rw [he, Real.exp_sub]
  field_simp

/-- BP-PERT-LOC#exact-representations (R1), L.595: the exact incoming
integrating-factor formula for theta difference, with the actual source Err. -/
theorem bpPertLoc_theta_representation {D E : Set (ℝ × ℝ)}
    {Ol rl phil O0 r0 phi0 : ℝ × ℝ → ℝ} {L u0 u v lam : ℝ} (p : ℕ)
    (hl : IsDoubleNullSolution 2 (-L) D Ol rl phil)
    (hb : IsDoubleNullSolution 2 (-L) E O0 r0 phi0)
    (hu : u0 ≤ u) (hsegD : ∀ t ∈ Icc u0 u, (t,v) ∈ D)
    (hsegE : ∀ t ∈ Icc u0 u, (t,v) ∈ E)
    (hrl : ∀ t ∈ Icc u0 u, 0 < rl (t,v))
    (hr0 : ∀ t ∈ Icc u0 u, 0 < r0 (t,v))
    (hrvl : ∀ t ∈ Icc u0 u, partialV D rl (t,v) ≠ 0)
    (hrv0 : ∀ t ∈ Icc u0 u, partialV E r0 (t,v) ≠ 0)
    (hedge : renormDvPhi D rl phil (u0,v) - renormDvPhi E r0 phi0 (u0,v) = lam * v ^ p) :
    renormDvPhi D rl phil (u,v) - renormDvPhi E r0 phi0 (u,v) =
      Real.exp (coneB L u0 D Ol rl (u,v)) *
        (lam * v ^ p + ∫ t in u0..u, perturbationError L E D O0 r0 phi0 Ol rl phil (t,v) *
          Real.exp (-coneB L u0 D Ol rl (t,v))) := by
  have hrcL := hl.2.2.2.1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hsegD
  have hrc0 := hb.2.2.2.1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hsegE
  have hdvL := (DoubleNull.contDiffOn_partialV (n := 1)
    (hl.2.2.2.1.of_le (by norm_num)) hl.2.1).continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn hsegD
  have hdv0 := (DoubleNull.contDiffOn_partialV (n := 1)
    (hb.2.2.2.1.of_le (by norm_num)) hb.2.1).continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn hsegE
  have hgl : ContinuousOn (fun t => renormLapse D Ol rl (t,v)) (Icc u0 u) :=
    (hl.2.2.1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hsegD).div hdvL hrvl
  have hg0 : ContinuousOn (fun t => renormLapse E O0 r0 (t,v)) (Icc u0 u) :=
    (hb.2.2.1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hsegE).div hdv0 hrv0
  have htl : ContinuousOn (fun t => renormDvPhi D rl phil (t,v)) (Icc u0 u) :=
    (hrcL.sqrt.mul ((DoubleNull.contDiffOn_partialV (n := 1) hl.2.2.2.2.1 hl.2.1).continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn hsegD)).div hdvL hrvl
  have ht0 : ContinuousOn (fun t => renormDvPhi E r0 phi0 (t,v)) (Icc u0 u) :=
    (hrc0.sqrt.mul ((DoubleNull.contDiffOn_partialV (n := 1) hb.2.2.2.2.1 hb.2.1).continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn hsegE)).div hdv0 hrv0
  have hpL := (DoubleNull.contDiffOn_partialU (n := 1) hl.2.2.2.2.1 hl.2.1).continuousOn.comp
    (continuous_id.prodMk continuous_const).continuousOn hsegD
  have hp0 := (DoubleNull.contDiffOn_partialU (n := 1) hb.2.2.2.2.1 hb.2.1).continuousOn.comp
    (continuous_id.prodMk continuous_const).continuousOn hsegE
  have hec : ContinuousOn (fun t => perturbationError L E D O0 r0 phi0 Ol rl phil (t,v)) (Icc u0 u) :=
    (((continuousOn_const.mul ((hrcL.mul hgl).sub (hrc0.mul hg0))).mul ht0).sub
      (continuousOn_const.mul (((hrcL.sqrt.inv₀ (fun t ht => (Real.sqrt_pos.2 (hrl t ht)).ne')).mul hpL).sub
        ((hrc0.sqrt.inv₀ (fun t ht => (Real.sqrt_pos.2 (hr0 t ht)).ne')).mul hp0))))
  have hh := inhomogeneous_transport
    (f := fun t => renormDvPhi D rl phil (t,v) - renormDvPhi E r0 phi0 (t,v))
    (k := fun t => (L / 2) * rl (t,v) * renormLapse D Ol rl (t,v))
    (e := fun t => perturbationError L E D O0 r0 phi0 Ol rl phil (t,v))
    hu (htl.sub ht0) ((continuousOn_const.mul hrcL).mul hgl) hec (fun t ht => ?_)
  · simpa only [coneB, mul_assoc, hedge] using hh
  · have ht' : t ∈ Icc u0 u := ⟨ht.1.le,ht.2.le⟩
    have hdL := (BpTsc.traceU_derivative
      (theta_differentiable hl (hsegD t ht') (hrl t ht') (hrvl t ht')) hsegD).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)
    have hd0 := (BpTsc.traceU_derivative
      (theta_differentiable hb (hsegE t ht') (hr0 t ht') (hrv0 t ht')) hsegE).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)
    convert hdL.sub hd0 using 1
    rw [BPIds2.bpIds_duTheta_offCentre hl (hsegD t ht') (hrl t ht') (hrvl t ht'),
      BPIds2.bpIds_duTheta_offCentre hb (hsegE t ht') (hr0 t ht') (hrv0 t ht')]
    simp only [perturbationError, div_eq_mul_inv]
    ring

end CriticalCollapse.BpChainB

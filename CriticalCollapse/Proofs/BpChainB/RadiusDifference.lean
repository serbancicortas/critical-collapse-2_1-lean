module

public import CriticalCollapse.Proofs.BpChainB.LinearisationAlgebra
public import CriticalCollapse.Proofs.BpChainB.IncomingRepresentations

@[expose] public section
namespace CriticalCollapse.BpChainB
open Set MeasureTheory Model2

/-- BP-PERT-a#absorption (3.4),:
the exact incoming transport and monotone blueshifts give the radius derivative
difference bound. There is no smallness assumption on the exponent difference. -/
theorem bpPertA_radius_difference_integral {D E : Set (ℝ × ℝ)}
    {Ol rl phil O0 r0 phi0 : ℝ × ℝ → ℝ} {L u0 u v b : ℝ}
    (hL : 0 ≤ L) (hu : u0 ≤ u)
    (hl : IsDoubleNullSolution 2 (-L) D Ol rl phil)
    (hb : IsDoubleNullSolution 2 (-L) E O0 r0 phi0)
    (hsegD : ∀ t ∈ Icc u0 u, (t,v) ∈ D) (hsegE : ∀ t ∈ Icc u0 u, (t,v) ∈ E)
    (hrvl : ∀ t ∈ Icc u0 u, partialV D rl (t,v) ≠ 0)
    (hrv0 : ∀ t ∈ Icc u0 u, partialV E r0 (t,v) ≠ 0)
    (hinit : partialV D rl (u0,v) = 1/2 ∧ partialV E r0 (u0,v) = 1/2)
    (hbl : b ≤ coneB L u0 D Ol rl (u,v)) (hb0 : b ≤ coneB L u0 E O0 r0 (u,v)) :
    |partialV D rl (u,v)-partialV E r0 (u,v)| ≤
      (L/4)*Real.exp (-b)*(∫ t in u0..u,
        |rl (t,v)*renormLapse D Ol rl (t,v)-r0 (t,v)*renormLapse E O0 r0 (t,v)|) := by
  have hrcL := hl.2.2.2.1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hsegD
  have hrc0 := hb.2.2.2.1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hsegE
  have hgcL : ContinuousOn (fun t => renormLapse D Ol rl (t,v)) (Icc u0 u) :=
    (hl.2.2.1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hsegD).div
      ((DoubleNull.contDiffOn_partialV (n := 1) (hl.2.2.2.1.of_le (by norm_num)) hl.2.1).continuousOn.comp
        (continuous_id.prodMk continuous_const).continuousOn hsegD) hrvl
  have hgc0 : ContinuousOn (fun t => renormLapse E O0 r0 (t,v)) (Icc u0 u) :=
    (hb.2.2.1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hsegE).div
      ((DoubleNull.contDiffOn_partialV (n := 1) (hb.2.2.2.1.of_le (by norm_num)) hb.2.1).continuousOn.comp
        (continuous_id.prodMk continuous_const).continuousOn hsegE) hrv0
  have hcl : IntervalIntegrable (fun t => rl (t,v)*renormLapse D Ol rl (t,v)) volume u0 u :=
    (hrcL.mul hgcL).intervalIntegrable_of_Icc hu
  have hc0 : IntervalIntegrable (fun t => r0 (t,v)*renormLapse E O0 r0 (t,v)) volume u0 u :=
    (hrc0.mul hgc0).intervalIntegrable_of_Icc hu
  have hid : coneB L u0 D Ol rl (u,v)-coneB L u0 E O0 r0 (u,v) =
      (L/2)*(∫ t in u0..u, (rl (t,v)*renormLapse D Ol rl (t,v)-r0 (t,v)*renormLapse E O0 r0 (t,v))) := by
    rw [intervalIntegral.integral_sub hcl hc0]
    simp only [coneB,mul_assoc,intervalIntegral.integral_const_mul]
    ring
  have hB : |coneB L u0 D Ol rl (u,v)-coneB L u0 E O0 r0 (u,v)| ≤
      (L/2)*(∫ t in u0..u, |rl (t,v)*renormLapse D Ol rl (t,v)-r0 (t,v)*renormLapse E O0 r0 (t,v)|) := by
    rw [hid,abs_mul,abs_of_nonneg (by positivity : 0 ≤ L/2)]
    exact mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs hu) (by positivity)
  have hm : max (Real.exp (-coneB L u0 D Ol rl (u,v))) (Real.exp (-coneB L u0 E O0 r0 (u,v))) ≤ Real.exp (-b) :=
    max_le (Real.exp_le_exp.mpr (neg_le_neg hbl)) (Real.exp_le_exp.mpr (neg_le_neg hb0))
  have he := exp_difference_le (-coneB L u0 D Ol rl (u,v)) (-coneB L u0 E O0 r0 (u,v))
  have ha : |-coneB L u0 D Ol rl (u,v)-(-coneB L u0 E O0 r0 (u,v))| =
      |coneB L u0 D Ol rl (u,v)-coneB L u0 E O0 r0 (u,v)| := by rw [neg_sub_neg,abs_sub_comm]
  rw [ha] at he
  have hh := he.trans (mul_le_mul hm hB (abs_nonneg _) (Real.exp_pos _).le)
  rw [incoming_radius_transport hl hu hsegD hrvl hinit.1,
    incoming_radius_transport hb hu hsegE hrv0 hinit.2,← mul_sub,abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1/2)]
  have hh' := mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 1/2)
  nlinarith only [hh']

end CriticalCollapse.BpChainB

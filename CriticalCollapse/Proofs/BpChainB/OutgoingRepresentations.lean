module

public import CriticalCollapse.Proofs.BpChainB.FieldCalculus

@[expose] public section
namespace CriticalCollapse.BpChainB
open Set MeasureTheory Model2

/-- BP-PERT-LOC#exact-representations, L.598: subtract two primitive
identities with matching initial data. Both integrands are integrable. -/
theorem subtract_primitives {a b fl gl f0 g0 : ℝ} {F G : ℝ → ℝ}
    (hF : IntervalIntegrable F volume a b) (hG : IntervalIntegrable G volume a b)
    (hf : fl - f0 = ∫ t in a..b, F t) (hg : gl - g0 = ∫ t in a..b, G t)
    (h0 : f0 = g0) : fl - gl = ∫ t in a..b, (F t - G t) := by
  rw [intervalIntegral.integral_sub hF hG, ← hf, ← hg, h0]
  ring

/-- BP-PERT-LOC#exact-representations (R4),:
the exact difference of logarithmic lapse primitives, from the two frozen
Ray-v equations and incoming-edge lapse matching. -/
theorem bpPertLoc_logGamma_representation {D E : Set (ℝ × ℝ)}
    {Ol rl phil O0 r0 phi0 : ℝ × ℝ → ℝ} {L u v : ℝ}
    (hl : IsDoubleNullSolution 2 (-L) D Ol rl phil)
    (hb : IsDoubleNullSolution 2 (-L) E O0 r0 phi0)
    (hv : 0 ≤ v) (hsegD : ∀ t ∈ Icc 0 v, (u,t) ∈ D)
    (hsegE : ∀ t ∈ Icc 0 v, (u,t) ∈ E)
    (hrl : ∀ t ∈ Icc 0 v, 0 < rl (u,t))
    (hr0 : ∀ t ∈ Icc 0 v, 0 < r0 (u,t))
    (hrvl : ∀ t ∈ Icc 0 v, 0 < partialV D rl (u,t))
    (hrv0 : ∀ t ∈ Icc 0 v, 0 < partialV E r0 (u,t))
    (hmatch : renormLapse D Ol rl (u,0) = renormLapse E O0 r0 (u,0)) :
    Real.log (renormLapse D Ol rl (u,v)) - Real.log (renormLapse E O0 r0 (u,v)) =
      ∫ t in (0 : ℝ)..v, (renormDvPhi D rl phil (u,t) ^ 2 * partialV D rl (u,t) -
        renormDvPhi E r0 phi0 (u,t) ^ 2 * partialV E r0 (u,t)) := by
  have hcl : ContinuousOn (fun t => renormDvPhi D rl phil (u,t) ^ 2 * partialV D rl (u,t)) (Icc 0 v) := by
    have hdv := (DoubleNull.contDiffOn_partialV (n := 1)
      (hl.2.2.2.1.of_le (by norm_num)) hl.2.1).continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn hsegD
    have ht : ContinuousOn (fun t => renormDvPhi D rl phil (u,t)) (Icc 0 v) :=
      ((hl.2.2.2.1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hsegD).sqrt.mul
        ((DoubleNull.contDiffOn_partialV (n := 1) hl.2.2.2.2.1 hl.2.1).continuousOn.comp
          (continuous_const.prodMk continuous_id).continuousOn hsegD)).div hdv (fun t ht => (hrvl t ht).ne')
    exact (ht.pow 2).mul hdv
  have hc0 : ContinuousOn (fun t => renormDvPhi E r0 phi0 (u,t) ^ 2 * partialV E r0 (u,t)) (Icc 0 v) := by
    have hdv := (DoubleNull.contDiffOn_partialV (n := 1)
      (hb.2.2.2.1.of_le (by norm_num)) hb.2.1).continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn hsegE
    have ht : ContinuousOn (fun t => renormDvPhi E r0 phi0 (u,t)) (Icc 0 v) :=
      ((hb.2.2.2.1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hsegE).sqrt.mul
        ((DoubleNull.contDiffOn_partialV (n := 1) hb.2.2.2.2.1 hb.2.1).continuousOn.comp
          (continuous_const.prodMk continuous_id).continuousOn hsegE)).div hdv (fun t ht => (hrv0 t ht).ne')
    exact (ht.pow 2).mul hdv
  exact subtract_primitives (hcl.intervalIntegrable_of_Icc hv) (hc0.intervalIntegrable_of_Icc hv)
    (logGamma_primitive hl hv hsegD hrl hrvl) (logGamma_primitive hb hv hsegE hr0 hrv0) (congrArg Real.log hmatch)

/-- BP-PERT-LOC#exact-representations (R5), L.598: exact difference of the
incoming radius derivatives, with the source initial derivative matching. -/
theorem bpPertLoc_duRadius_representation {D E : Set (ℝ × ℝ)}
    {Ol rl phil O0 r0 phi0 : ℝ × ℝ → ℝ} {L u v : ℝ}
    (hl : IsDoubleNullSolution 2 (-L) D Ol rl phil)
    (hb : IsDoubleNullSolution 2 (-L) E O0 r0 phi0)
    (hv : 0 ≤ v) (hsegD : ∀ t ∈ Icc 0 v, (u,t) ∈ D)
    (hsegE : ∀ t ∈ Icc 0 v, (u,t) ∈ E)
    (hpiD : ∀ t ∈ Icc 0 v, (u,t) ∈ closure (interior D))
    (hpiE : ∀ t ∈ Icc 0 v, (u,t) ∈ closure (interior E))
    (hrvl : ∀ t ∈ Icc 0 v, partialV D rl (u,t) ≠ 0)
    (hrv0 : ∀ t ∈ Icc 0 v, partialV E r0 (u,t) ≠ 0)
    (hmatch : partialU D rl (u,0) = partialU E r0 (u,0)) :
    partialU D rl (u,v) - partialU E r0 (u,v) =
      ∫ t in (0 : ℝ)..v, (-(L / 2) * rl (u,t) * renormLapse D Ol rl (u,t) * partialV D rl (u,t) -
        (-(L / 2) * r0 (u,t) * renormLapse E O0 r0 (u,t) * partialV E r0 (u,t))) := by
  have hcl : ContinuousOn (fun t => -(L / 2) * rl (u,t) * renormLapse D Ol rl (u,t) * partialV D rl (u,t)) (Icc 0 v) := by
    have hdv := (DoubleNull.contDiffOn_partialV (n := 1)
      (hl.2.2.2.1.of_le (by norm_num)) hl.2.1).continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn hsegD
    have hgc : ContinuousOn (fun t => renormLapse D Ol rl (u,t)) (Icc 0 v) :=
      (hl.2.2.1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hsegD).div hdv hrvl
    exact ((continuousOn_const.mul (hl.2.2.2.1.continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn hsegD)).mul hgc).mul hdv
  have hc0 : ContinuousOn (fun t => -(L / 2) * r0 (u,t) * renormLapse E O0 r0 (u,t) * partialV E r0 (u,t)) (Icc 0 v) := by
    have hdv := (DoubleNull.contDiffOn_partialV (n := 1)
      (hb.2.2.2.1.of_le (by norm_num)) hb.2.1).continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn hsegE
    have hgc : ContinuousOn (fun t => renormLapse E O0 r0 (u,t)) (Icc 0 v) :=
      (hb.2.2.1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hsegE).div hdv hrv0
    exact ((continuousOn_const.mul (hb.2.2.2.1.continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn hsegE)).mul hgc).mul hdv
  exact subtract_primitives (hcl.intervalIntegrable_of_Icc hv) (hc0.intervalIntegrable_of_Icc hv)
    (duRadius_primitive hl hv hsegD hpiD hrvl) (duRadius_primitive hb hv hsegE hpiE hrv0) hmatch

/-- BP-PERT-LOC#exact-representations (R6), L.598: the exact difference
of the outgoing sqrt(r) phi_u primitives. Both boundary derivatives retain
their own solution domain, including at v=0. -/
theorem bpPertLoc_sqrtDuPhi_representation {D E : Set (ℝ × ℝ)}
    {Ol rl phil O0 r0 phi0 : ℝ × ℝ → ℝ} {L u v : ℝ}
    (hl : IsDoubleNullSolution 2 (-L) D Ol rl phil)
    (hb : IsDoubleNullSolution 2 (-L) E O0 r0 phi0)
    (hv : 0 ≤ v) (hsegD : ∀ t ∈ Icc 0 v, (u,t) ∈ D)
    (hsegE : ∀ t ∈ Icc 0 v, (u,t) ∈ E)
    (hpiD : ∀ t ∈ Icc 0 v, (u,t) ∈ closure (interior D))
    (hpiE : ∀ t ∈ Icc 0 v, (u,t) ∈ closure (interior E))
    (hrl : ∀ t ∈ Icc 0 v, 0 < rl (u,t))
    (hr0 : ∀ t ∈ Icc 0 v, 0 < r0 (u,t))
    (hrvl : ∀ t ∈ Icc 0 v, partialV D rl (u,t) ≠ 0)
    (hrv0 : ∀ t ∈ Icc 0 v, partialV E r0 (u,t) ≠ 0)
    (hmatch : Real.sqrt (rl (u,0)) * partialU D phil (u,0) =
      Real.sqrt (r0 (u,0)) * partialU E phi0 (u,0)) :
    Real.sqrt (rl (u,v)) * partialU D phil (u,v) - Real.sqrt (r0 (u,v)) * partialU E phi0 (u,v) =
      -(∫ t in (0 : ℝ)..v,
        (partialU D rl (u,t) * partialV D rl (u,t) * renormDvPhi D rl phil (u,t) / (2 * rl (u,t)) -
        partialU E r0 (u,t) * partialV E r0 (u,t) * renormDvPhi E r0 phi0 (u,t) / (2 * r0 (u,t)))) := by
  have hcl : ContinuousOn (fun t => -(partialU D rl (u,t) * partialV D rl (u,t) *
      renormDvPhi D rl phil (u,t) / (2 * rl (u,t)))) (Icc 0 v) := by
    have hrc := hl.2.2.2.1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hsegD
    have hdu := (DoubleNull.contDiffOn_partialU (n := 1)
      (hl.2.2.2.1.of_le (by norm_num)) hl.2.1).continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn hsegD
    have hdv := (DoubleNull.contDiffOn_partialV (n := 1)
      (hl.2.2.2.1.of_le (by norm_num)) hl.2.1).continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn hsegD
    have ht : ContinuousOn (fun t => renormDvPhi D rl phil (u,t)) (Icc 0 v) :=
      (hrc.sqrt.mul ((DoubleNull.contDiffOn_partialV (n := 1) hl.2.2.2.2.1 hl.2.1).continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn hsegD)).div hdv hrvl
    exact (((hdu.mul hdv).mul ht).div (continuousOn_const.mul hrc)
      (fun t ht => mul_ne_zero (by norm_num) (hrl t ht).ne')).neg
  have hc0 : ContinuousOn (fun t => -(partialU E r0 (u,t) * partialV E r0 (u,t) *
      renormDvPhi E r0 phi0 (u,t) / (2 * r0 (u,t)))) (Icc 0 v) := by
    have hrc := hb.2.2.2.1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hsegE
    have hdu := (DoubleNull.contDiffOn_partialU (n := 1)
      (hb.2.2.2.1.of_le (by norm_num)) hb.2.1).continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn hsegE
    have hdv := (DoubleNull.contDiffOn_partialV (n := 1)
      (hb.2.2.2.1.of_le (by norm_num)) hb.2.1).continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn hsegE
    have ht : ContinuousOn (fun t => renormDvPhi E r0 phi0 (u,t)) (Icc 0 v) :=
      (hrc.sqrt.mul ((DoubleNull.contDiffOn_partialV (n := 1) hb.2.2.2.2.1 hb.2.1).continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn hsegE)).div hdv hrv0
    exact (((hdu.mul hdv).mul ht).div (continuousOn_const.mul hrc)
      (fun t ht => mul_ne_zero (by norm_num) (hr0 t ht).ne')).neg
  have hh := subtract_primitives (hcl.intervalIntegrable_of_Icc hv) (hc0.intervalIntegrable_of_Icc hv)
    (sqrtDuPhi_primitive hl hv hsegD hpiD hrl hrvl) (sqrtDuPhi_primitive hb hv hsegE hpiE hr0 hrv0) hmatch
  rw [hh, ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro t _
  ring

end CriticalCollapse.BpChainB

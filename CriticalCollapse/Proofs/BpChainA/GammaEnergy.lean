module

public import CriticalCollapse.Proofs.BpChainA.BsSolution
public import CriticalCollapse.Proofs.BpChainA.BackgroundAlgebra

@[expose] public section
namespace CriticalCollapse.BpChainA
open Set Filter Topology MeasureTheory Model2

/-- Graph node BP-BG#geometry-improve-A2, logarithmic energy step
: on a regular vertical segment, integrating
Ray-v identifies the logarithmic gamma ratio with the theta energy, while
A2 and du r <= -1/2 bound it by 50 gamma(u,0) times the mass increment.
This intrinsic helper derives the geometry and flux signs from the actual
equations; it does not postulate an energy estimate. -/
theorem bg_log_mass_bound_on_strip {Λ u0 v1 : ℝ} (hΛ : Λ < 0) (hu0 : u0 < 0) (hv1 : 0 < v1)
    {Ω2 r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ (Ico u0 0 ×ˢ Icc 0 v1) Ω2 r φ)
    (hreg : ∀ p ∈ Ico u0 0 ×ˢ Icc 0 v1, 0 < partialV (Ico u0 0 ×ˢ Icc 0 v1) r p)
    (hin : ∀ u ∈ Ico u0 0, r (u, 0) = -u / 2)
    (hm0 : ∀ u ∈ Ico u0 0, 1 ≤ hawkingMass Λ (Ico u0 0 ×ˢ Icc 0 v1) Ω2 r (u, 0))
    {q : ℝ × ℝ} (hq : q ∈ Ico u0 0 ×ˢ Icc 0 v1)
    (A2 : ∀ v ∈ Icc 0 q.2,
      renormLapse (Ico u0 0 ×ˢ Icc 0 v1) Ω2 r (q.1, v) ≤
        100 * renormLapse (Ico u0 0 ×ˢ Icc 0 v1) Ω2 r (q.1, 0)) :
    let D := Ico u0 0 ×ˢ Icc 0 v1
    let gamma := renormLapse D Ω2 r
    let theta := renormDvPhi D r φ
    let m := hawkingMass Λ D Ω2 r
    0 ≤ Real.log (gamma q / gamma (q.1, 0)) ∧
    (∫ v in 0..q.2, theta (q.1, v) ^ 2 * partialV D r (q.1, v)) =
      Real.log (gamma q / gamma (q.1, 0)) ∧
    Real.log (gamma q / gamma (q.1, 0)) ≤ 50 * gamma (q.1, 0) * (m q - m (q.1, 0)) := by
  let D := Ico u0 0 ×ˢ Icc 0 v1
  let gamma := renormLapse D Ω2 r
  let theta := renormDvPhi D r φ
  let m := hawkingMass Λ D Ω2 r
  have hgeom := bs_strip_geometry hΛ hu0 hv1 hs hreg hin hm0
  have hseg : ∀ v ∈ Icc 0 q.2, (q.1, v) ∈ D :=
    fun v hv => ⟨hq.1, hv.1, hv.2.trans hq.2.2⟩
  have htrace : MapsTo (fun v => (q.1, v)) (Icc 0 q.2) D := hseg
  have hgp : ∀ p ∈ D, 0 < gamma p :=
    fun p hp => div_pos (hs.2.2.2.2.2.1 _ hp) (hreg p hp)
  have hr2 : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by norm_num)
  have hrv : ContDiffOn ℝ 1 (partialV D r) D := DoubleNull.contDiffOn_partialV hr2 hs.2.1
  have hg1 : ContDiffOn ℝ 1 gamma D :=
    (hs.2.2.1.of_le (by norm_num)).div hrv (fun p hp => (hreg p hp).ne')
  have hlog1 : ContDiffOn ℝ 1 (fun p => Real.log (gamma p)) D :=
    hg1.log (fun p hp => (hgp p hp).ne')
  have hm1 : ContDiffOn ℝ 1 m D := mass_regular_solution hs
  have hLogFTC := Energy2.integral_partialV_segment hs.2.1 hlog1 (a := 0) (b := q.2) (u := q.1)
    (by simpa only [uIcc_of_le hq.2.1] using hseg)
  have hMassFTC := Energy2.integral_partialV_segment hs.2.1 hm1 (a := 0) (b := q.2) (u := q.1)
    (by simpa only [uIcc_of_le hq.2.1] using hseg)
  have hlogRatio : (∫ v in 0..q.2, partialV D (fun p => Real.log (gamma p)) (q.1, v)) =
      Real.log (gamma q / gamma (q.1, 0)) := by
    rw [hLogFTC, Real.log_div (hgp q hq).ne' (hgp _ (hseg 0 ⟨le_rfl, hq.2.1⟩)).ne']
  have henergy : (∫ v in 0..q.2, theta (q.1, v) ^ 2 * partialV D r (q.1, v)) =
      Real.log (gamma q / gamma (q.1, 0)) := by
    rw [← hlogRatio]
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le hq.2.1] at hv
    have hp := hseg v hv
    have hh := Ident.w2DvLogGamma (solution_two_of_three hs) hp (hreg _ hp).ne' (hgeom _ hp).2.1.le
    dsimp only
    exact (hh.1.trans hh.2).symm
  have hnonneg : 0 ≤ Real.log (gamma q / gamma (q.1, 0)) := by
    rw [← henergy]
    exact intervalIntegral.integral_nonneg hq.2.1 (fun v hv => mul_nonneg (sq_nonneg _) (hreg _ (hseg v hv)).le)
  have hfluxpos : ∀ v ∈ Icc 0 q.2, 0 ≤ partialV D m (q.1, v) := by
    intro v hv
    have hp := hseg v hv
    rw [(Ident.w2_massPropagation (solution_two_of_three hs) hp (strip_mem_closure_interior hu0 hv1 hp)).1]
    have hdu : partialU D r (q.1, v) ≤ 0 := (hgeom _ hp).2.2.1.trans (by norm_num)
    exact mul_nonneg (mul_nonneg (mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (inv_nonneg.mpr (hs.2.2.2.2.2.1 _ hp).le)) hdu)
      (hgeom _ hp).2.1.le) (sq_nonneg _)
  have hpoint : ∀ v ∈ Icc 0 q.2,
      partialV D (fun p => Real.log (gamma p)) (q.1, v) ≤
        50 * gamma (q.1, 0) * partialV D m (q.1, v) := by
    intro v hv
    have hp := hseg v hv
    have hdu := (hgeom _ hp).2.2.1
    have hdun : partialU D r (q.1, v) ≠ 0 := by linarith
    have hden : 0 < -4 * partialU D r (q.1, v) := by linarith
    have hquot := BPIds2.bpIds_massQuotient_of_du_ne (solution_two_of_three hs) hp
      (strip_mem_closure_interior hu0 hv1 hp) (hreg _ hp).ne' hdun
    rw [Ident.pDvLogGamma_fst (solution_two_of_three hs) hp (hreg _ hp).ne', hquot]
    apply (div_le_iff₀ hden).mpr
    have hnum := mul_le_mul_of_nonneg_right (A2 v hv) (hfluxpos v hv)
    have hcoef : 0 ≤ 50 * gamma (q.1, 0) * partialV D m (q.1, v) := by
      exact mul_nonneg (mul_nonneg (by norm_num) (hgp _ (hseg 0 ⟨le_rfl, hq.2.1⟩)).le) (hfluxpos v hv)
    have hdprod := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ -4 * partialU D r (q.1, v) by linarith) hcoef
    nlinarith
  have hLogdc := (DoubleNull.contDiffOn_partialV (n := 0) hlog1 hs.2.1).continuousOn.comp
    (continuous_const.prodMk continuous_id).continuousOn htrace
  have hMassdc := (DoubleNull.contDiffOn_partialV (n := 0) hm1 hs.2.1).continuousOn.comp
    (continuous_const.prodMk continuous_id).continuousOn htrace
  have hh := intervalIntegral.integral_mono_on hq.2.1
    (hLogdc.intervalIntegrable_of_Icc (μ := volume) hq.2.1)
    ((hMassdc.const_mul (50 * gamma (q.1, 0))).intervalIntegrable_of_Icc (μ := volume) hq.2.1) hpoint
  change (∫ v in 0..q.2, partialV D (fun p => Real.log (gamma p)) (q.1, v)) ≤
    ∫ v in 0..q.2, (50 * gamma (q.1, 0)) * partialV D m (q.1, v) at hh
  rw [intervalIntegral.integral_const_mul, hMassFTC, hlogRatio] at hh
  exact ⟨hnonneg, henergy, hh⟩

end CriticalCollapse.BpChainA

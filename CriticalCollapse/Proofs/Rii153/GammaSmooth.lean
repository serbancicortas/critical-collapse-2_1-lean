module

public import CriticalCollapse.Proofs.Rii153.Gamma

@[expose] public section

namespace CriticalCollapse.Rii153

open Set MeasureTheory RiiX2
open scoped ContDiff

/-- Graph node RII-GA (RII-MAIN-GAPS §3(i), arXiv v1 L.1433–1437):
the explicit approximate lapse is C-infinity on its actual source domain.
The primitive is smooth only where its source coordinate is negative;
no global smoothness assumption on a solution is used. -/
theorem riiGa_smooth {L q : ℝ} (hL : 0 < L) (hq : 0 < q) (hq1 : q < 1) :
    ContDiffOn ℝ ∞ (gammaA L q)
      {p : ℝ × ℝ | p.1 < 0 ∧ p.2 < 0 ∧ p.1 ≤ curveU L q p.2} := by
  let β := 2 - regionAlpha q
  let k : ℝ → ℝ := fun u => |u| ^ (q + 1) * Real.exp (|u| ^ β / β)
  let F : ℝ → ℝ := fun u => ∫ t in (-1 : ℝ)..u, k t
  let D : Set (ℝ × ℝ) := {p | p.1 < 0 ∧ p.2 < 0 ∧ p.1 ≤ curveU L q p.2}
  have hβ : 0 < β := sub_pos.mpr (regionAlpha_lt_two hq hq1)
  have hK : 0 < curveK L q := curveK_pos hL
  have hkc : Continuous k :=
    ((Real.continuous_rpow_const (by linarith : 0 ≤ q + 1)).comp continuous_abs).mul
      ((((Real.continuous_rpow_const hβ.le).comp continuous_abs).div_const _).rexp)
  have hFd (u : ℝ) : HasDerivAt F (k u) u :=
    intervalIntegral.integral_hasDerivAt_right (hkc.intervalIntegrable (-1) u)
      (hkc.stronglyMeasurableAtFilter _ _) hkc.continuousAt
  have ha : ContDiffOn ℝ ∞ (fun u : ℝ => |u|) (Iio 0) :=
    contDiffOn_id.neg.congr (fun u hu => abs_of_neg hu)
  have hne : ∀ u ∈ Iio (0 : ℝ), |u| ≠ 0 := fun u hu => abs_ne_zero.mpr hu.ne
  have hk : ContDiffOn ℝ ∞ k (Iio 0) :=
    (ha.rpow_const_of_ne hne).mul (((ha.rpow_const_of_ne hne).div_const β).exp)
  have hF : ContDiffOn ℝ ∞ F (Iio 0) := by
    apply (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Iio).2
    exact ⟨fun u _ => (hFd u).differentiableAt.differentiableWithinAt,
      hk.congr (fun u _ => (hFd u).deriv)⟩
  have hcurve : ContDiffOn ℝ ∞ (curveU L q) (Iio 0) := by
    exact (((ha.div_const (curveK L q)).rpow_const_of_ne
      (fun u hu => div_ne_zero (hne u hu) hK.ne')).neg)
  have hU : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => |p.1|) D :=
    ha.comp contDiffOn_fst (fun _ hp => hp.1)
  have hV : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => |p.2|) D :=
    ha.comp contDiffOn_snd (fun _ hp => hp.2.1)
  have hnU : ∀ p ∈ D, |p.1| ≠ 0 := fun _ hp => abs_ne_zero.mpr hp.1.ne
  have hnV : ∀ p ∈ D, |p.2| ≠ 0 := fun _ hp => abs_ne_zero.mpr hp.2.1.ne
  have hS : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => curveU L q p.2) D :=
    hcurve.comp contDiffOn_snd (fun _ hp => hp.2.1)
  have hSn : ∀ p ∈ D, curveU L q p.2 < 0 := fun _ hp => curveU_neg hL hp.2.1
  have hAS : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => |curveU L q p.2|) D :=
    ha.comp hS hSn
  have hnS : ∀ p ∈ D, |curveU L q p.2| ≠ 0 := fun p hp => abs_ne_zero.mpr (hSn p hp).ne
  have hFU : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => F p.1) D :=
    hF.comp contDiffOn_fst (fun _ hp => hp.1)
  have hFS : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => F (curveU L q p.2)) D := hF.comp hS hSn
  have hG : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => sourceG L q (fun _ => 0) p.2 p.1) D := by
    have ht : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ =>
        (4 : ℝ) ^ (2 * q - 1 / 2) * |p.2| ^ q * Real.exp (|curveU L q p.2| ^ β / β) -
        L / 4 * (F p.1 - F (curveU L q p.2))) D :=
      ((contDiffOn_const.mul (hV.rpow_const_of_ne hnV)).mul
        (((hAS.rpow_const_of_ne hnS).div_const β).exp)).sub
          (contDiffOn_const.mul (hFU.sub hFS))
    apply ht.congr
    intro p _
    have hi := intervalIntegral.integral_add_adjacent_intervals
      (hkc.intervalIntegrable (μ := volume) (-1) (curveU L q p.2))
      (hkc.intervalIntegrable (μ := volume) (curveU L q p.2) p.1)
    have he : (∫ t in curveU L q p.2..p.1, k t) = F p.1 - F (curveU L q p.2) := by
      dsimp [F]; linarith
    simp only [sourceG,solutionKernel,errorPrimitive,intervalIntegral.integral_zero,add_zero]
    change _ - L / 4 * (∫ t in curveU L q p.2..p.1, k t) = _
    rw [he]
  have ht : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ =>
      |p.1| ^ (-q) * Real.exp (-(|p.1| ^ β / β)) * sourceG L q (fun _ => 0) p.2 p.1) D :=
    ((hU.rpow_const_of_ne hnU).mul (((hU.rpow_const_of_ne hnU).div_const β).neg.exp)).mul hG
  have htn : ∀ p ∈ D, |p.1| ^ (-q) * Real.exp (-(|p.1| ^ β / β)) *
      sourceG L q (fun _ => 0) p.2 p.1 ≠ 0 := by
    intro p hp
    exact (mul_pos (mul_pos (Real.rpow_pos_of_pos (abs_pos.mpr hp.1.ne) _) (Real.exp_pos _))
      (riiR42b_sourceG_pos hL hq hp.2.1 hp.2.2)).ne'
  apply (ht.inv htn).congr
  intro p _
  change gammaA L q p =
    (|p.1| ^ (-q) * Real.exp (-(|p.1| ^ β / β)) * sourceG L q (fun _ => 0) p.2 p.1)⁻¹
  apply inv_injective
  rw [inv_inv]
  exact riiGa_factor L q p.1 p.2

end CriticalCollapse.Rii153

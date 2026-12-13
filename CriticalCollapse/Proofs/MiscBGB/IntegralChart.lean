module

public import CriticalCollapse.Proofs.MiscBGB.SourceCharts
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

namespace CriticalCollapse.MiscBGB

open Set MeasureTheory intervalIntegral

/-- Paper L2686: positivity and continuity of the background trace imply
continuity of the literal outgoing-coordinate integrand. -/
theorem stripOutgoingCoordinate_integrand_continuous {uE c eps v : ℝ}
    {gamma : ℝ → ℝ} (huE : uE ≠ 0)
    (hg : ContinuousOn gamma (Icc v 0)) (hgp : ∀ z ∈ Icc v 0, 0 < gamma z) :
    ContinuousOn (fun z => (2 * |uE| ^ (c ^ 2) / gamma z) ^ (eps * (2 - eps)))
      (Icc v 0) := by
  apply ContinuousOn.rpow_const
  · exact continuousOn_const.div hg (fun z hz => (hgp z hz).ne')
  · intro z hz
    exact Or.inl (div_pos (mul_pos (by norm_num)
      (Real.rpow_pos_of_pos (abs_pos.mpr huE) _)) (hgp z hz)).ne'

/-- Paper L2686: the actual integral coordinate has its positive source
Jacobian at both closed-interval endpoints as well as in the interior. -/
theorem stripOutgoingCoordinate_hasDerivWithinAt {uE c eps v z : ℝ}
    {gamma : ℝ → ℝ} (huE : uE ≠ 0)
    (hg : ContinuousOn gamma (Icc v 0)) (hgp : ∀ z ∈ Icc v 0, 0 < gamma z)
    (hz : z ∈ Icc v 0) :
    HasDerivWithinAt (stripOutgoingCoordinate uE c eps gamma)
      ((2 * |uE| ^ (c ^ 2) / gamma z) ^ (eps * (2 - eps))) (Icc v 0) z := by
  have hF := stripOutgoingCoordinate_integrand_continuous (c := c) (eps := eps) huE hg hgp
  let : Fact (z ∈ Icc v 0) := ⟨hz⟩
  have hi : IntervalIntegrable
      (fun t => (2 * |uE| ^ (c ^ 2) / gamma t) ^ (eps * (2 - eps))) volume 0 z := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_ge hz.2]
    exact hF.mono (Icc_subset_Icc hz.1 le_rfl)
  exact integral_hasDerivWithinAt_right hi
    (hF.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc z) (hF z hz)

/-- Paper L2686: the integral-defined outgoing coordinate is strictly
increasing; no separate injectivity or inverse-range identity is assumed. -/
theorem stripOutgoingCoordinate_strictMonoOn {uE c eps v : ℝ}
    {gamma : ℝ → ℝ} (huE : uE ≠ 0)
    (hg : ContinuousOn gamma (Icc v 0)) (hgp : ∀ z ∈ Icc v 0, 0 < gamma z) :
    StrictMonoOn (stripOutgoingCoordinate uE c eps gamma) (Icc v 0) := by
  have hF := stripOutgoingCoordinate_integrand_continuous (c := c) (eps := eps) huE hg hgp
  intro x hx y hy hxy
  have hi0 : IntervalIntegrable
      (fun t => (2 * |uE| ^ (c ^ 2) / gamma t) ^ (eps * (2 - eps))) volume 0 x := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_ge hx.2]
    exact hF.mono (Icc_subset_Icc hx.1 le_rfl)
  have hixy : IntervalIntegrable
      (fun t => (2 * |uE| ^ (c ^ 2) / gamma t) ^ (eps * (2 - eps))) volume x y := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hxy.le]
    exact hF.mono (Icc_subset_Icc hx.1 hy.2)
  have hpos := intervalIntegral_pos_of_pos_on hixy (fun t ht =>
    Real.rpow_pos_of_pos (div_pos (mul_pos (by norm_num)
      (Real.rpow_pos_of_pos (abs_pos.mpr huE) _))
      (hgp t ⟨hx.1.trans ht.1.le, ht.2.le.trans hy.2⟩)) _) hxy
  have he := integral_add_adjacent_intervals hi0 hixy
  change (∫ t in 0..x, _) < ∫ t in 0..y, _
  linarith only [he, hpos]

/-- Paper L2686: the actual inverse coordinate fixes zero, sends the seam
to its defining endpoint, and preserves the entire closed strip interval.
These identities follow from the integral and its background trace. -/
theorem stripOutgoingCoordinate_inverse_interval {uE c eps v : ℝ}
    {gamma : ℝ → ℝ} (hv : v ≤ 0) (huE : uE ≠ 0)
    (hg : ContinuousOn gamma (Icc v 0)) (hgp : ∀ z ∈ Icc v 0, 0 < gamma z) :
    let chi := stripOutgoingCoordinate uE c eps gamma
    let inverse := Function.invFunOn chi (Icc v 0)
    chi v ≤ 0 ∧ inverse 0 = 0 ∧ inverse (chi v) = v ∧
    (∀ w ∈ Icc (chi v) 0, inverse w ∈ Icc v 0 ∧ chi (inverse w) = w) := by
  dsimp only
  let chi := stripOutgoingCoordinate uE c eps gamma
  have hm := stripOutgoingCoordinate_strictMonoOn (c := c) (eps := eps) huE hg hgp
  have h0 : chi 0 = 0 := stripOutgoingCoordinate_zero _ _ _ _
  have hcv : chi v ≤ 0 := by
    simpa only [stripOutgoingCoordinate_zero] using
      hm.monotoneOn (left_mem_Icc.mpr hv) (right_mem_Icc.mpr hv) hv
  have hc : ContinuousOn chi (Icc v 0) := by
    intro z hz
    exact (stripOutgoingCoordinate_hasDerivWithinAt huE hg hgp hz).continuousWithinAt
  have himage : chi '' Icc v 0 = Icc (chi v) 0 := by
    have hh := hc.image_Icc_of_monotoneOn hv hm.monotoneOn
    rw [h0] at hh
    exact hh
  refine ⟨hcv, ?_, hm.injOn.leftInvOn_invFunOn (left_mem_Icc.mpr hv), ?_⟩
  · have hh := hm.injOn.leftInvOn_invFunOn (right_mem_Icc.mpr hv)
    change Function.invFunOn chi (Icc v 0) (chi 0) = 0 at hh
    rw [h0] at hh
    exact hh
  · intro w hw
    have hwim : w ∈ chi '' Icc v 0 := himage.symm ▸ hw
    exact ⟨Function.invFunOn_mem hwim, Function.invFunOn_eq hwim⟩

end CriticalCollapse.MiscBGB

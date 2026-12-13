module

public import CriticalCollapse.Proofs.AxcLip.PrimitiveContinuity
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

namespace CriticalCollapse.AxcLip

open Set MeasureTheory Filter Topology AxcK3Verified

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 step 1, L.299;
review C-8): bounded source fields continuous off the corner have continuous
horizontal line primitives under an integrable coordinate majorant. No limit
of the integrand at the corner is required. -/
theorem weighted_primitiveX_continuousOn {η : ℝ} (hη : 0 ≤ η) {g : ℝ × ℝ → ℝ}
    (hg : Measurable g) (hc : ContinuousOn g (quadrant η \ {(0, 0)}))
    (bound : ℝ → ℝ) (hi : IntervalIntegrable bound volume 0 η)
    (hb : ∀ t ∈ Ioc 0 η, ∀ y ∈ Icc 0 η, |g (t, y)| ≤ bound t) :
    ContinuousOn (primitiveX g) (quadrant η) := by
  classical
  intro z hz
  let F := fun (w : ℝ × ℝ) (t : ℝ) =>
    Set.indicator {s : ℝ | s ≤ w.1} (fun s => g (s, w.2)) t
  have hFm : ∀ w : ℝ × ℝ, AEStronglyMeasurable (F w)
      (volume.restrict (uIoc 0 η)) := by
    intro w
    exact ((hg.comp (measurable_id.prodMk measurable_const)).indicator
      measurableSet_Iic).aestronglyMeasurable.restrict
  have hFb : ∀ w ∈ quadrant η, ∀ t ∈ uIoc 0 η, ‖F w t‖ ≤ bound t := by
    intro w hw t ht
    rw [uIoc_of_le hη] at ht
    by_cases htw : t ≤ w.1
    · simpa [F, htw, Real.norm_eq_abs] using hb t ht w.2 hw.2
    · simpa [F, htw] using (abs_nonneg (g (t, 0))).trans
        (hb t ht 0 ⟨le_rfl, hη⟩)
  have hFc : ∀ᵐ t ∂volume, t ∈ uIoc 0 η →
      ContinuousWithinAt (fun w => F w t) (quadrant η) z := by
    filter_upwards [volume.ae_ne z.1] with t htz ht
    rw [uIoc_of_le hη] at ht
    have htη : t ∈ Icc 0 η := ⟨ht.1.le, ht.2⟩
    have hn : ∀ w : ℝ × ℝ, (t, w.2) ≠ (0, 0) :=
      fun w he => ht.1.ne' (congrArg Prod.fst he)
    have hgc : ContinuousWithinAt (fun w : ℝ × ℝ => g (t, w.2)) (quadrant η) z :=
      (hc.comp (continuous_const.prodMk continuous_snd).continuousOn
        (fun w hw => ⟨⟨htη, hw.2⟩, hn w⟩)) z hz
    have hfst : Tendsto (fun w : ℝ × ℝ => w.1) (𝓝[quadrant η] z) (𝓝 z.1) :=
      continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rcases lt_or_gt_of_ne htz with hlt | hgt
    · have hev : ∀ᶠ w in 𝓝[quadrant η] z, F w t = g (t, w.2) := by
        filter_upwards [hfst.eventually (Ioi_mem_nhds hlt)] with w hw
        simp [F, hw.le]
      exact hgc.congr_of_eventuallyEq_of_mem hev hz
    · have hev : ∀ᶠ w in 𝓝[quadrant η] z, F w t = 0 := by
        filter_upwards [hfst.eventually (Iio_mem_nhds hgt)] with w hw
        simp [F, not_le.mpr hw]
      exact continuousWithinAt_const.congr_of_eventuallyEq_of_mem hev hz
  have hi : ContinuousWithinAt (fun w => ∫ t in (0 : ℝ)..η, F w t) (quadrant η) z :=
    intervalIntegral.continuousWithinAt_of_dominated_interval
      (Eventually.of_forall hFm) (by
        filter_upwards [self_mem_nhdsWithin] with w hw
        exact Eventually.of_forall fun t ht => hFb w hw t ht)
      hi hFc
  apply hi.congr_of_eventuallyEq_of_mem _ hz
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact (intervalIntegral.integral_indicator hw.1).symm


end CriticalCollapse.AxcLip

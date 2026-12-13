module

public import CriticalCollapse.Proofs.AxcLip.IntegralBounds
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

namespace CriticalCollapse.AxcLip

open Set MeasureTheory Filter Topology AxcK3Verified

/-- Horizontal source primitive, CTMAIN-ORDER §B.4 L.299. -/
noncomputable def primitiveX (g : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..z.1, g (t, z.2)

/-- Vertical source primitive, CTMAIN-ORDER §B.4 L.299. -/
noncomputable def primitiveY (g : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..z.2, g (z.1, t)

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 step 1, L.299;
review C-8): bounded source fields continuous off the corner have continuous
horizontal line primitives on the entire closed quadrant. No limit of
the integrand at the corner is required. -/
theorem primitiveX_continuousOn {η M : ℝ} (hη : 0 ≤ η) {g : ℝ × ℝ → ℝ}
    (hg : Measurable g) (hc : ContinuousOn g (quadrant η \ {(0, 0)}))
    (hb : ∀ z, |g z| ≤ M) : ContinuousOn (primitiveX g) (quadrant η) := by
  classical
  intro z hz
  let F := fun (w : ℝ × ℝ) (t : ℝ) =>
    Set.indicator {s : ℝ | s ≤ w.1} (fun s => g (s, w.2)) t
  have hFm : ∀ w : ℝ × ℝ, AEStronglyMeasurable (F w)
      (volume.restrict (uIoc 0 η)) := by
    intro w
    exact ((hg.comp (measurable_id.prodMk measurable_const)).indicator
      measurableSet_Iic).aestronglyMeasurable.restrict
  have hFb : ∀ w t, ‖F w t‖ ≤ M := by
    intro w t
    by_cases ht : t ≤ w.1
    · simpa [F, ht, Real.norm_eq_abs] using hb (t, w.2)
    · simpa [F, ht] using
        (abs_nonneg (g (0, 0))).trans (hb (0, 0))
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
      (Eventually.of_forall hFm) (Eventually.of_forall fun w => Eventually.of_forall fun t _ => hFb w t)
      intervalIntegrable_const hFc
  apply hi.congr_of_eventuallyEq_of_mem _ hz
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact (intervalIntegral.integral_indicator hw.1).symm

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 step 1, L.299):
the vertical line primitive is also continuous on the closed quadrant. -/
theorem primitiveY_continuousOn {η M : ℝ} (hη : 0 ≤ η) {g : ℝ × ℝ → ℝ}
    (hg : Measurable g) (hc : ContinuousOn g (quadrant η \ {(0, 0)}))
    (hb : ∀ z, |g z| ≤ M) : ContinuousOn (primitiveY g) (quadrant η) := by
  have hs := primitiveX_continuousOn hη (hg.comp measurable_swap)
    (hc.comp (continuous_snd.prodMk continuous_fst).continuousOn
      (fun z hz => ⟨⟨hz.1.2, hz.1.1⟩, fun he =>
        hz.2 (Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he))⟩))
    (fun z => hb (z.2, z.1))
  exact hs.comp (continuous_snd.prodMk continuous_fst).continuousOn
    (fun z hz => ⟨hz.2, hz.1⟩)

end CriticalCollapse.AxcLip

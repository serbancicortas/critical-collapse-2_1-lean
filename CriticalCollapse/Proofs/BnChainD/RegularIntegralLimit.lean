module

public import CriticalCollapse.Proofs.BnChainA.IntegralLimit
public import CriticalCollapse.Proofs.BnChainD.SingularTransportLimit

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology MeasureTheory

/-- Graph node BNC09-06: the regular inner
integrals in (I-r) and (I-omega) are continuous in their retained
coordinate on the full closed rectangle. -/
theorem bnc0906_inner_integral_continuous {x y : ℝ} (hy : 0 ≤ y)
    {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F (Icc 0 x ×ˢ Icc 0 y)) :
    ContinuousOn (fun s => ∫ t in (0:ℝ)..y, F (s,t)) (Icc 0 x) := by
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF
  have ht (t : ℝ) (ht : t ∈ uIoc 0 y) : t ∈ Icc 0 y := by
    simpa only [uIcc_of_le hy] using uIoc_subset_uIcc ht
  intro s hs
  apply intervalIntegral.continuousWithinAt_of_dominated_interval (bound := fun _ => M)
  · filter_upwards [self_mem_nhdsWithin] with s' hs'
    have hc : ContinuousOn (fun t => F (s',t)) (uIcc 0 y) :=
      hF.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun t ht => ⟨hs',by simpa only [uIcc_of_le hy] using ht⟩)
    exact (hc.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  · filter_upwards [self_mem_nhdsWithin] with s' hs'
    exact Eventually.of_forall (fun t hti => hM (s',t) ⟨hs',ht t hti⟩)
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun t hti =>
      (hF.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun s' hs' => ⟨hs',ht t hti⟩)) s hs

/-- Graph node BNC09-06: uniform convergence
of continuous regular sources passes through both actual integrals
in (I-r) and (I-omega), including zero and outer endpoints. -/
theorem bnc0906_rectangle_integral_limit {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    {Fn : ℕ → ℝ × ℝ → ℝ} {F : ℝ × ℝ → ℝ}
    (hFn : ∀ n, ContinuousOn (Fn n) (Icc 0 x ×ˢ Icc 0 y))
    (hF : ContinuousOn F (Icc 0 x ×ˢ Icc 0 y))
    (hl : TendstoUniformlyOn Fn F atTop (Icc 0 x ×ˢ Icc 0 y)) :
    Tendsto (fun n => ∫ s in (0:ℝ)..x, ∫ t in (0:ℝ)..y, Fn n (s,t)) atTop
      (𝓝 (∫ s in (0:ℝ)..x, ∫ t in (0:ℝ)..y, F (s,t))) := by
  have hv := BnChainA.bnc09RpLoc_vertical_integral_limit
    (a := 0) (b := x) (d := 0) (e := y)
    (by simpa only [uIcc_of_le hx,uIcc_of_le hy] using hFn)
    (by simpa only [uIcc_of_le hx,uIcc_of_le hy] using hF)
    (by simpa only [uIcc_of_le hx,uIcc_of_le hy] using hl)
  have hout : TendstoUniformlyOn (fun n s => ∫ t in (0:ℝ)..y, Fn n (s,t))
      (fun s => ∫ t in (0:ℝ)..y, F (s,t)) atTop (uIcc 0 x) :=
    (hv.comp (fun s => (s,y))).mono (fun s hs => ⟨hs,right_mem_uIcc⟩)
  apply hout.tendsto_intervalIntegral_of_continuousOn
  exact Eventually.of_forall (fun n => by
    simpa only [uIcc_of_le hx] using bnc0906_inner_integral_continuous hy (hFn n))

end CriticalCollapse.BnChainD

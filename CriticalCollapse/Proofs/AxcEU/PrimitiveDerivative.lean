module

public import CriticalCollapse.Proofs.AxcEU.IFSystem

@[expose] public section

namespace CriticalCollapse.AxcEU

open AxcLip AxcK3Verified Set MeasureTheory Filter Topology

/-- Graph node GT-AXC#existence (CTMAIN-ORDER §B.4 steps 6-7 L.332,L.338):
FTC for a locally continuous, absolutely integrable source on a closed
edge, including either endpoint with the agreed within-domain derivative. -/
theorem primitive_hasDerivWithinAt {η x : ℝ} {f : ℝ → ℝ}
    (hη : 0 ≤ η) (hx : x ∈ Icc 0 η) (hi : IntervalIntegrable f volume 0 η)
    (hc : ContinuousWithinAt f (Icc 0 η) x) :
    HasDerivWithinAt (fun u => ∫ t in (0 : ℝ)..u, f t) (f x) (Icc 0 η) x := by
  have : TendstoIxxClass Icc (𝓝[Icc 0 η] x) (𝓝[Icc 0 η] x) :=
    tendstoIxxClass_inf (l₁ := 𝓝 x) (l₁' := 𝓟 (Icc 0 η))
  have : TendstoIxxClass Ioc (𝓝[Icc 0 η] x) (𝓝[Icc 0 η] x) :=
    tendstoIxxClass_of_subset (fun _ _ => Ioc_subset_Icc_self)
  have : intervalIntegral.FTCFilter x (𝓝[Icc 0 η] x) (𝓝[Icc 0 η] x) :=
    { pure_le := pure_le_nhdsWithin hx
      le_nhds := inf_le_left
      meas_gen := measurableSet_Icc.nhdsWithin_isMeasurablyGenerated x }
  have hi' : IntervalIntegrable f volume 0 x := hi.mono_set (by
    rw [uIcc_of_le hx.1, uIcc_of_le hη]
    exact fun _ ht => ⟨ht.1, ht.2.trans hx.2⟩)
  have hm := ((intervalIntegrable_iff_integrableOn_Icc_of_le hη).mp hi).aestronglyMeasurable
  exact intervalIntegral.integral_hasDerivWithinAt_right hi'
    ⟨Icc 0 η, self_mem_nhdsWithin, hm⟩ hc

/-- Graph node GT-AXC#existence (CTMAIN-ORDER §B.4 step 6 L.332):
a rectangular primitive of a bounded punctured-continuous field has its
prescribed horizontal derivative of the vertical coefficient off c. -/
theorem primitiveX_hasDerivWithinAt {η : ℝ} (hη : 0 < η) (f : Field η)
    {z : ℝ × ℝ} (hz : z ∈ quadrant η) (hn : z ≠ (0, 0)) :
    HasDerivWithinAt (fun x => primitiveX (representative f) (x, z.2))
      (representative f z) (Icc 0 η) z.1 := by
  have hi : IntervalIntegrable (fun t => representative f (t, z.2)) volume 0 η :=
    bounded_intervalIntegrable ((representative_measurable hη.le f).comp
      (measurable_id.prodMk measurable_const)) (fun _ => representative_abs_le_norm f _)
  have hc : ContinuousWithinAt (fun t => representative f (t, z.2)) (Icc 0 η) z.1 := by
    have hcont := (representative_sourceField f).1
    have hm : ContinuousWithinAt (fun t : ℝ => (t, z.2)) (Icc 0 η) z.1 :=
      (continuous_id.prodMk continuous_const).continuousWithinAt
    apply (hcont z ⟨hz, hn⟩).comp_of_preimage_mem_nhdsWithin hm
    filter_upwards [self_mem_nhdsWithin,
      hm.eventually (isClosed_singleton.isOpen_compl.mem_nhds hn)] with t ht ht0
    exact ⟨⟨ht, hz.2⟩, ht0⟩
  exact primitive_hasDerivWithinAt hη.le hz.1 hi hc

end CriticalCollapse.AxcEU

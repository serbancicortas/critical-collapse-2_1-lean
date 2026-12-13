module

public import CriticalCollapse.Proofs.AxcEU.PrimitiveDerivative

@[expose] public section

namespace CriticalCollapse.AxcEU

open Set MeasureTheory Filter Topology

/-- Graph node GT-AXC#existence (CTMAIN-ORDER §B.4 step 7 L.338):
a square-root IF transport identity has the claimed within-edge derivative
at every point with positive radius. This one-dimensional calculus lemma
allows the radius to vanish at the other endpoint. -/
theorem sqrt_transport_hasDerivWithinAt {η x c R' : ℝ} {r F N : ℝ → ℝ}
    (hη : 0 ≤ η) (hx : x ∈ Icc 0 η) (hr : 0 < r x)
    (hd : HasDerivWithinAt r R' (Icc 0 η) x)
    (hN : ContinuousWithinAt N (Icc 0 η) x)
    (hi : IntervalIntegrable (fun t => N t / (2 * Real.sqrt (r t))) volume 0 η)
    (hIF : ∀ t ∈ Icc 0 η, Real.sqrt (r t) * F t =
      c + ∫ s in (0 : ℝ)..t, N s / (2 * Real.sqrt (r s))) :
    HasDerivWithinAt F ((N x - R' * F x) / (2 * r x)) (Icc 0 η) x := by
  have hs : 0 < Real.sqrt (r x) := Real.sqrt_pos.mpr hr
  have hkernel : ContinuousWithinAt (fun t => N t / (2 * Real.sqrt (r t))) (Icc 0 η) x := hN.div (continuousWithinAt_const.mul hd.continuousWithinAt.sqrt)
    (mul_pos (by norm_num) hs).ne'
  have hnum := (primitive_hasDerivWithinAt hη hx hi hkernel).const_add c
  have hroot := hd.sqrt hr.ne'
  have hquot := hnum.div hroot hs.ne'
  have hval := hIF x hx
  have hder :
      ((N x / (2 * Real.sqrt (r x))) * Real.sqrt (r x) -
        (c + ∫ s in (0 : ℝ)..x, N s / (2 * Real.sqrt (r s))) *
          (R' / (2 * Real.sqrt (r x)))) / (Real.sqrt (r x)) ^ 2 =
        (N x - R' * F x) / (2 * r x) := by
    rw [← hval, Real.sq_sqrt hr.le]
    field_simp
  have hquot' := hquot.congr_deriv hder
  apply hquot'.congr_of_eventuallyEq_of_mem _ hx
  have hpos := hd.continuousWithinAt.eventually (Ioi_mem_nhds hr)
  filter_upwards [self_mem_nhdsWithin, hpos] with t ht hrt
  have hs : Real.sqrt (r t) ≠ 0 := (Real.sqrt_pos.mpr hrt).ne'
  exact (eq_div_iff hs).mpr (by simpa only [mul_comm] using hIF t ht)

end CriticalCollapse.AxcEU

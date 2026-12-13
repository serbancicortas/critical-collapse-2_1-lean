module

public import CriticalCollapse.Proofs.Ext.Gronwall

@[expose] public section
namespace CriticalCollapse.BpChainB
open Set MeasureTheory

/-- BP-PERT-LOC#exact-representations (R1),:
inhomogeneous transport on a closed characteristic segment. Endpoint derivatives
are unnecessary; the identity follows from continuity and the interior equation. -/
theorem inhomogeneous_transport {a b : ℝ} {f k e : ℝ → ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hk : ContinuousOn k (Icc a b)) (he : ContinuousOn e (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f (k t * f t + e t) t) :
    f b = Real.exp (∫ t in a..b, k t) *
      (f a + ∫ t in a..b, e t * Real.exp (-(∫ s in a..t, k s))) := by
  let K := fun t => ∫ s in a..t, k s
  have hKc : ContinuousOn K (Icc a b) := Ext.continuousOn_primitive_Icc hab hk
  have hfc : ContinuousOn (fun t => Real.exp (-K t) * f t) (Icc a b) :=
    hKc.neg.rexp.mul hf
  have hic : ContinuousOn (fun t => e t * Real.exp (-K t)) (Icc a b) :=
    he.mul hKc.neg.rexp
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hfc
    (f' := fun t => e t * Real.exp (-K t)) (fun t ht => ?_)
    (hic.intervalIntegrable_of_Icc (μ := volume) hab)
  · have hK0 : K a = 0 := by simp [K]
    simp only [hK0, neg_zero, Real.exp_zero, one_mul] at hFTC
    have hid : Real.exp (K b) * Real.exp (-K b) = 1 := by rw [← Real.exp_add]; simp
    change f b = Real.exp (K b) * (f a + ∫ t in a..b, e t * Real.exp (-K t))
    rw [hFTC]
    calc
      f b = (Real.exp (K b) * Real.exp (-K b)) * f b := by rw [hid, one_mul]
      _ = _ := by ring
  · have hdk : HasDerivAt K (k t) t := Ext.hasDerivAt_primitive_of_continuousOn hk ht
    convert hdk.neg.exp.mul (hd t ht) using 1 <;> simp only [Pi.neg_apply] <;> ring

end CriticalCollapse.BpChainB

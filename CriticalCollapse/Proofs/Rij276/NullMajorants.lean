module

public import CriticalCollapse.Proofs.DoubleNull.Calculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
namespace CriticalCollapse.Rij276
open Set MeasureTheory Filter Topology

/-- Graph node RR-63A-C1, null-segment integration in clause 6.4
(RR-63A-CLOSE L216–222): a continuous incoming trace is controlled by
any integrable majorant of its within-domain incoming derivative. Only
open-segment differentiability is needed at the centre endpoint. -/
theorem incoming_null_majorant {D : Set (ℝ × ℝ)} {g : ℝ × ℝ → ℝ}
    {u v : ℝ} {B : ℝ → ℝ} (huv : u ≤ v)
    (hcont : ContinuousOn (fun s => g (s,v)) (Icc u v))
    (hseg : ∀ s ∈ Icc u v, (s,v) ∈ D)
    (hd : ∀ s ∈ Ioo u v, DifferentiableWithinAt ℝ g D (s,v))
    (hB : ∀ s ∈ Ioo u v, |partialU D g (s,v)| ≤ B s)
    (hBi : IntervalIntegrable B volume u v) :
    |g (u,v)-g (v,v)| ≤ ∫ s in u..v, B s := by
  have hder (s : ℝ) (hs : s ∈ Ioo u v) :
      HasDerivAt (fun t => g (t,v)) (partialU D g (s,v)) s := by
    have hl : HasDerivWithinAt (fun t : ℝ => (t,v)) ((1:ℝ),0) (Icc u v) s :=
      (hasDerivWithinAt_id s _).prodMk (hasDerivWithinAt_const s _ v)
    have h := (hd s hs).hasFDerivWithinAt.comp_hasDerivWithinAt s hl hseg
    exact h.hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  have hh := norm_sub_le_integral_of_norm_deriv_le_of_le huv hcont
    (fun s hs => (hder s hs).differentiableAt.differentiableWithinAt)
    (ae_of_all _ fun s hs => by rw [(hder s hs).deriv]; exact hB s hs) hBi
  simpa only [Real.norm_eq_abs,abs_sub_comm] using hh

/-- Graph node RR-63A-C1, null-segment integration in clause 6.4
(RR-63A-CLOSE L216–222): the outgoing trace version, permitting a
singular but integrable derivative majorant at Gamma. -/
theorem outgoing_null_majorant {D : Set (ℝ × ℝ)} {g : ℝ × ℝ → ℝ}
    {u v : ℝ} {B : ℝ → ℝ} (huv : u ≤ v)
    (hcont : ContinuousOn (fun t => g (u,t)) (Icc u v))
    (hseg : ∀ t ∈ Icc u v, (u,t) ∈ D)
    (hd : ∀ t ∈ Ioo u v, DifferentiableWithinAt ℝ g D (u,t))
    (hB : ∀ t ∈ Ioo u v, |partialV D g (u,t)| ≤ B t)
    (hBi : IntervalIntegrable B volume u v) :
    |g (u,v)-g (u,u)| ≤ ∫ t in u..v, B t := by
  have hder (t : ℝ) (ht : t ∈ Ioo u v) :
      HasDerivAt (fun s => g (u,s)) (partialV D g (u,t)) t := by
    have hl : HasDerivWithinAt (fun s : ℝ => (u,s)) ((0:ℝ),1) (Icc u v) t :=
      (hasDerivWithinAt_const t _ u).prodMk (hasDerivWithinAt_id t _)
    have h := (hd t ht).hasFDerivWithinAt.comp_hasDerivWithinAt t hl hseg
    exact h.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hh := norm_sub_le_integral_of_norm_deriv_le_of_le huv hcont
    (fun t ht => (hder t ht).differentiableAt.differentiableWithinAt)
    (ae_of_all _ fun t ht => by rw [(hder t ht).deriv]; exact hB t ht) hBi
  simpa only [Real.norm_eq_abs] using hh

/-- Graph node RR-63A-C1, singular kernel (RR-63A-CLOSE L216–220):
the inverse-square-root incoming kernel is integrable and has its exact
primitive 2 sqrt(v-u). -/
theorem incoming_sqrt_kernel (u v : ℝ) :
    IntervalIntegrable (fun s => (v-s)^(-(1:ℝ)/2)) volume u v ∧
    (∫ s in u..v, (v-s)^(-(1:ℝ)/2)) = 2*Real.sqrt (v-u) := by
  constructor
  · have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := v-u)
        (by norm_num : -(1:ℝ) < -(1:ℝ)/2)).comp_sub_left v
    simpa only [sub_zero,sub_sub_cancel] using h.symm
  · rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x^(-(1:ℝ)/2)) v,sub_self,integral_rpow (Or.inl (by norm_num : -(1:ℝ) < -(1:ℝ)/2))]
    norm_num [Real.sqrt_eq_rpow]
    ring

/-- Graph node RR-63A-C1, singular kernel (RR-63A-CLOSE L220):
the outgoing inverse-square-root kernel has the same integral. -/
theorem outgoing_sqrt_kernel (u v : ℝ) :
    IntervalIntegrable (fun t => (t-u)^(-(1:ℝ)/2)) volume u v ∧
    (∫ t in u..v, (t-u)^(-(1:ℝ)/2)) = 2*Real.sqrt (v-u) := by
  constructor
  · have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := v-u)
        (by norm_num : -(1:ℝ) < -(1:ℝ)/2)).comp_sub_right u
    simpa only [zero_add,sub_add_cancel] using h
  · rw [intervalIntegral.integral_comp_sub_right (fun x : ℝ => x^(-(1:ℝ)/2)) u,sub_self,integral_rpow (Or.inl (by norm_num : -(1:ℝ) < -(1:ℝ)/2))]
    norm_num [Real.sqrt_eq_rpow]
    ring


/-- Graph node RR-63A-C1, integrable centre domination (RR-63A-CLOSE
L216): r>=gap/4 gives the pointwise inverse-square-root kernel bound. -/
theorem inverse_sqrt_radius_bound {R gap : ℝ} (hgap : 0 < gap) (hR : gap/4 ≤ R) :
    1/Real.sqrt R ≤ 2*gap^(-(1:ℝ)/2) := by
  have hRp : 0 < R := by linarith only [hgap,hR]
  have hS := Real.sqrt_pos.mpr hRp
  have hG := Real.sqrt_pos.mpr hgap
  have hsqR := Real.sq_sqrt hRp.le
  have hsqG := Real.sq_sqrt hgap.le
  have hh : Real.sqrt gap ≤ 2*Real.sqrt R := by nlinarith only [hsqR,hsqG,hR,hS,hG]
  have he : gap^(-(1:ℝ)/2) = (Real.sqrt gap)⁻¹ := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_neg hgap.le]
    congr 1
    ring
  rw [he,← div_eq_mul_inv]
  exact (div_le_div_iff₀ hS hG).2 (by simpa only [one_mul] using hh)

end CriticalCollapse.Rij276

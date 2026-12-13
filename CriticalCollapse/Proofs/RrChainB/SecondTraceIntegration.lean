module

public import CriticalCollapse.Proofs.RrChainB.WeightedSecond
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set Filter Topology DoubleNull MeasureTheory

/-- Graph node RR-63-DC2, D2v integration (RR-63D-C2 §3.5–3.6):
integrate the actual weighted second jet backwards along a closed null
segment. Its endpoint is either the regular centre or the zero-data
outgoing cone. The centre limit and open-segment differentiability are
derived here; the commuted quantitative majorant is an explicit analytic
input, not a named full predecessor conclusion. -/
theorem rr63Dc2_weightedSecond_nullSegment {D : Set (ℝ × ℝ)}
    {r f : ℝ × ℝ → ℝ} {a b v F B P A K : ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 3 r D) (hf : ContDiffOn ℝ 3 f D)
    (hab : a ≤ b) (hseg : ∀ t ∈ Icc a b, (t,v) ∈ D)
    (hrStart : 0 < r (a,v))
    (hF : 0 ≤ F) (hB : 0 ≤ B) (hP : 0 ≤ P) (hA : 0 ≤ A)
    (hgeom : ∀ t ∈ Icc a b,
      0 ≤ r (t,v) ∧ |f (t,v)| ≤ F*(r (t,v))^2 ∧
      |partialV D f (t,v)| ≤ B*r (t,v) ∧
      |partialV D r (t,v)| ≤ P ∧ |partialV D (partialV D r) (t,v)| ≤ A)
    (hpos : ∀ t ∈ Ioo a b, 0 < r (t,v))
    (hend : r (b,v) = 0 ∨
      (f (b,v) = 0 ∧ partialV D f (b,v) = 0 ∧ partialV D (partialV D f) (b,v) = 0))
    (hmajorant : ∀ t ∈ Ioo a b,
      |partialU D (partialV D (partialV D (fun q => Real.sqrt (r q)*f q))) (t,v)| ≤ K) :
    |partialV D (partialV D (fun q => Real.sqrt (r q)*f q)) (a,v)| ≤ K*(b-a) := by
  let w := fun q => Real.sqrt (r q)*f q
  let G := fun t => Real.sqrt (r (t,v))*partialV D (partialV D f) (t,v)+
    partialV D r (t,v)*partialV D f (t,v)/Real.sqrt (r (t,v))+
    f (t,v)*partialV D (partialV D r) (t,v)/(2*Real.sqrt (r (t,v)))-
    f (t,v)*(partialV D r (t,v))^2/(4*(Real.sqrt (r (t,v)))^3)
  have hrv : ContDiffOn ℝ 2 (partialV D r) D := contDiffOn_partialV hr hD
  have hrvv : ContDiffOn ℝ 1 (partialV D (partialV D r)) D := contDiffOn_partialV hrv hD
  have hfv : ContDiffOn ℝ 2 (partialV D f) D := contDiffOn_partialV hf hD
  have hfvv : ContDiffOn ℝ 1 (partialV D (partialV D f)) D := contDiffOn_partialV hfv hD
  have hG : ContinuousOn G (Icc a b) :=
    rr63Dc2_secondTraceContinuous
      (hr.continuousOn.comp (by fun_prop) hseg)
      (hf.continuousOn.comp (by fun_prop) hseg)
      (hfv.continuousOn.comp (by fun_prop) hseg)
      (hfvv.continuousOn.comp (by fun_prop) hseg)
      (hrv.continuousOn.comp (by fun_prop) hseg)
      (hrvv.continuousOn.comp (by fun_prop) hseg) hF hB hP hA
      (fun t ht => (hgeom t ht).1) (fun t ht => (hgeom t ht).2.1)
      (fun t ht => (hgeom t ht).2.2.1) (fun t ht => (hgeom t ht).2.2.2.1)
      (fun t ht => (hgeom t ht).2.2.2.2)
  have hGb : G b = 0 := by
    dsimp only [G]
    rcases hend with hz | ⟨hz,hzv,hzvv⟩
    · simp [hz]
    · simp [hz,hzv,hzvv]
  have hGa : partialV D (partialV D w) (a,v) = G a :=
    rr63Dc2_weightedSecondIdentity hD (hr.of_le (by norm_num))
      (hf.of_le (by norm_num)) (hseg a ⟨le_rfl,hab⟩) hrStart
  have hgd (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt G (partialU D (partialV D (partialV D w)) (t,v)) t := by
    have hq : (t,v) ∈ D := hseg t ⟨ht.1.le,ht.2.le⟩
    have hw3 : ContDiffWithinAt ℝ 3 w D (t,v) :=
      ((hr (t,v) hq).sqrt (hpos t ht).ne').mul (hf (t,v) hq)
    have hwV : ContDiffWithinAt ℝ 2 (partialV D w) D (t,v) :=
      hw3.fderivWithin_right_apply (k := fun _ => ((0:ℝ),1))
        (m := 2) contDiffWithinAt_const hD (by norm_num) hq
    have hwVV : ContDiffWithinAt ℝ 1 (partialV D (partialV D w)) D (t,v) :=
      hwV.fderivWithin_right_apply (k := fun _ => ((0:ℝ),1))
        (m := 1) contDiffWithinAt_const hD (by norm_num) hq
    have hl := (hasDerivWithinAt_id t (Icc a b)).prodMk
      (hasDerivWithinAt_const t (Icc a b) v)
    have H := ((hwVV.differentiableWithinAt one_ne_zero).hasFDerivWithinAt.comp_hasDerivWithinAt
      t hl hseg).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have heq : G =ᶠ[𝓝 t] (fun s => partialV D (partialV D w) (s,v)) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact (rr63Dc2_weightedSecondIdentity hD (hr.of_le (by norm_num))
        (hf.of_le (by norm_num)) (hseg s ⟨hs.1.le,hs.2.le⟩) (hpos s hs)).symm
    exact H.congr_of_eventuallyEq heq
  have H := norm_sub_le_integral_of_norm_deriv_le_of_le hab hG
    (fun t ht => (hgd t ht).differentiableAt.differentiableWithinAt)
    (ae_of_all _ fun t ht => by rw [(hgd t ht).deriv]; exact hmajorant t ht)
    intervalIntegrable_const
  rw [Real.norm_eq_abs,hGb,zero_sub,abs_neg,intervalIntegral.integral_const] at H
  rw [hGa]
  simpa only [smul_eq_mul,mul_comm] using H

end CriticalCollapse.RrChainB

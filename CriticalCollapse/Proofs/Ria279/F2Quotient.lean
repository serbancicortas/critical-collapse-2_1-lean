module

public import CriticalCollapse.Proofs.Ria279.C2Coefficients

@[expose] public section
namespace CriticalCollapse.Ria279
open Set Filter Topology DoubleNull GarfExact Cont180

/-- Graph node RIB-F2, coefficient quotient in (2.4.2)
(RI-GAPS-B L224–228): its exact first outgoing derivative at nonzero
background radius, using only within-domain calculus. -/
theorem ribF2_quotient_first {D : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 2 r D)
    {p : ℝ × ℝ} (hp : p ∈ D) (hR : radius p ≠ 0) :
    partialV D (fun q => (r q-radius q)/(2*radius q)) p =
      (partialV D r p-1/2)/(2*radius p)-(r p-radius p)/(4*(radius p)^2) := by
  have dr := hr.differentiableOn (by norm_num) p hp
  have drG := (garfExact_radius_jet p).hasFDerivWithinAt (s := D) |>.differentiableWithinAt
  have eR : partialV D radius p = 1/2 := by
    simpa [Jet] using partialV_eq_of_hasFDerivWithinAt
      (garfExact_radius_jet p).hasFDerivWithinAt (hD p hp)
  have hd := partialV_div' (hD p hp) (mul_ne_zero (by norm_num) hR)
    (dr.sub drG) (drG.const_mul 2)
  simp only [Pi.sub_def] at hd
  rw [hd,partialV_sub (hD p hp) dr drG,GT03.partialV_const_mul 2 (hD p hp) drG,eR]
  field_simp
  ring

/-- Graph node RIB-F2, equation (2.4.2) (RI-GAPS-B L224–228):
the exact second outgoing derivative of the radius-error quotient.
The first derivative identity is used only near nonzero background radius. -/
theorem ribF2_quotient_second {D : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 3 r D)
    {p : ℝ × ℝ} (hp : p ∈ D) (hR : radius p ≠ 0) :
    partialV D (partialV D (fun q => (r q-radius q)/(2*radius q))) p =
      partialV D (partialV D r) p/(2*radius p)-
      (partialV D r p-1/2)/(2*(radius p)^2)+(r p-radius p)/(4*(radius p)^3) := by
  have hr2 : ContDiffOn ℝ 2 r D := hr.of_le (by norm_num)
  have dr := hr.differentiableOn (by norm_num) p hp
  have drG := (garfExact_radius_jet p).hasFDerivWithinAt (s := D) |>.differentiableWithinAt
  have drv := differentiableWithinAt_partialV hr2 hD hp
  have eR : partialV D radius p = 1/2 := by
    simpa [Jet] using partialV_eq_of_hasFDerivWithinAt
      (garfExact_radius_jet p).hasFDerivWithinAt (hD p hp)
  have he : (partialV D (fun q => (r q-radius q)/(2*radius q))) =ᶠ[𝓝[D] p]
      (fun q => (partialV D r q-1/2)/(2*radius q)-(r q-radius q)/(4*(radius q)^2)) := by
    filter_upwards [self_mem_nhdsWithin,drG.continuousWithinAt.eventually_ne hR] with q hq hR0
    exact ribF2_quotient_first hD hr2 hq hR0
  have heV := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0,1)) (he.fderivWithin_eq_of_mem hp)
  change partialV D (partialV D (fun q => (r q-radius q)/(2*radius q))) p =
    partialV D (fun q => (partialV D r q-1/2)/(2*radius q)-(r q-radius q)/(4*(radius q)^2)) p at heV
  have d1 := dwa_div (drv.sub_const (1/2)) (drG.const_mul 2) (mul_ne_zero (by norm_num) hR)
  have d2 := dwa_div (dr.sub drG) ((drG.pow 2).const_mul 4) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hR))
  have hs := partialV_sub (hD p hp) d1 d2
  simp only [Pi.sub_def,Pi.pow_apply] at hs
  have h1 := partialV_div' (hD p hp) (mul_ne_zero (by norm_num) hR)
    (drv.sub_const (1/2)) (drG.const_mul 2)
  have h2 := partialV_div' (hD p hp) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hR))
    (dr.sub drG) ((drG.pow 2).const_mul 4)
  simp only [Pi.sub_def,Pi.pow_apply] at h1 h2
  have he2 : radius^2 = (fun q => (radius q)^2) := by funext q; exact Pi.pow_apply radius 2 q
  have hc4 := GT03.partialV_const_mul 4 (hD p hp) (drG.pow 2)
  rw [he2] at hc4
  have eN : partialV D (fun q => partialV D r q-1/2) p = partialV D (partialV D r) p := by
    simpa only [sub_eq_add_neg] using (partialV_add_const (F := partialV D r) (p := p) (D := D) (-(1/2):ℝ))
  rw [heV,hs,h1,h2,eN,partialV_sub (hD p hp) dr drG,
    GT03.partialV_const_mul 2 (hD p hp) drG,hc4,partialV_sq (hD p hp) drG,eR]
  field_simp
  ring

end CriticalCollapse.Ria279

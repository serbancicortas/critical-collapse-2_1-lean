module

public import CriticalCollapse.Proofs.Rij276.NullMajorants
public import CriticalCollapse.Proofs.Rij276.SqrtCalculus

@[expose] public section
namespace CriticalCollapse.Ria279
open Set MeasureTheory DoubleNull Rij276

/-- Graph node RIB-C3PHI, B23b integration (RI-GAPS-B L306–323):
an inverse-square-root incoming transport majorant gives a uniform
bound for the transported scalar. Continuity handles the centre endpoint. -/
theorem ribC3phi_of_transport {D : Set (ℝ × ℝ)} {r a : ℝ × ℝ → ℝ}
    {u v R T H : ℝ} (_hD : UniqueDiffOn ℝ D)
    (hr : ContDiffOn ℝ 1 r D) (ha : ContDiffOn ℝ 1 a D)
    (huv : u ≤ v) (hT : 0 ≤ T) (hH : 0 ≤ H) (hR : 0 < R)
    (hseg : ∀ s ∈ Icc u v, (s,v) ∈ D)
    (hrp : r (u,v) = R) (hrz : r (v,v) = 0)
    (hrlow : ∀ s ∈ Ioo u v, (v-s)/4 ≤ r (s,v))
    (hgap : v-u ≤ 4*R)
    (hbound : ∀ s ∈ Ioo u v,
      |partialU D (fun q => Real.sqrt (r q)*a q) (s,v)| ≤ H/Real.sqrt (r (s,v))*T) :
    |a (u,v)| ≤ 8*H*T := by
  have hc : ContinuousOn (fun s => Real.sqrt (r (s,v))*a (s,v)) (Icc u v) :=
    ((hr.continuousOn.comp (by fun_prop) hseg).sqrt).mul (ha.continuousOn.comp (by fun_prop) hseg)
  have hpos (s : ℝ) (hs : s ∈ Ioo u v) : 0 < r (s,v) := by
    linarith only [hrlow s hs,hs.2]
  have hd (s : ℝ) (hs : s ∈ Ioo u v) :
      DifferentiableWithinAt ℝ (fun q => Real.sqrt (r q)*a q) D (s,v) :=
    ((hr.differentiableOn (by norm_num) _ (hseg s ⟨hs.1.le,hs.2.le⟩)).sqrt (hpos s hs).ne').mul
      (ha.differentiableOn (by norm_num) _ (hseg s ⟨hs.1.le,hs.2.le⟩))
  have hb (s : ℝ) (hs : s ∈ Ioo u v) :
      |partialU D (fun q => Real.sqrt (r q)*a q) (s,v)| ≤ (2*H*T)*(v-s)^(-(1:ℝ)/2) := by
    have hi := inverse_sqrt_radius_bound (sub_pos.mpr hs.2) (hrlow s hs)
    have hm := mul_le_mul_of_nonneg_left hi (mul_nonneg hH hT)
    calc
      _ ≤ H/Real.sqrt (r (s,v))*T := hbound s hs
      _ ≤ H*T*(2*(v-s)^(-(1:ℝ)/2)) := by convert hm using 1; ring
      _ = _ := by ring
  have hki := (incoming_sqrt_kernel u v).1.const_mul (2*H*T)
  have hh := incoming_null_majorant huv hc hseg hd hb hki
  rw [hrp,hrz,Real.sqrt_zero,zero_mul,sub_zero,abs_mul,
    abs_of_pos (Real.sqrt_pos.mpr hR),intervalIntegral.integral_const_mul,
    (incoming_sqrt_kernel u v).2] at hh
  have hsqrt : Real.sqrt (v-u) ≤ 2*Real.sqrt R := by
    have h1 := Real.sq_sqrt (sub_nonneg.mpr huv)
    have h2 := Real.sq_sqrt hR.le
    nlinarith only [h1,h2,hgap,Real.sqrt_nonneg (v-u),Real.sqrt_nonneg R]
  have hm := mul_le_mul_of_nonneg_left hsqrt (show 0 ≤ 4*H*T by positivity)
  have hh' : Real.sqrt R*|a (u,v)| ≤ Real.sqrt R*(8*H*T) := by
    nlinarith only [hh,hm]
  exact (mul_le_mul_iff_right₀ (Real.sqrt_pos.mpr hR)).mp hh'

end CriticalCollapse.Ria279

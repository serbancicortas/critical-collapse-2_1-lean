module

public import CriticalCollapse.Proofs.RrChainB.PointwiseEnergy
public import CriticalCollapse.Proofs.Rij276.CentreWeighted
public import CriticalCollapse.Proofs.Rij276.NullMajorants

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set MeasureTheory DoubleNull

/-- Graph node RR-63-DC2-I2, I4a (RR-63D-C2 §2.6): integration of
a weighted derivative majorant retaining the mixed radius derivative.
Its integral is controlled by the variation of a first radius jet, rather
than by a pointwise bound for the lapse. Endpoints require continuity only. -/
theorem rr63Dc2I2_traceFromRadiusVariation {a b K0 K1 : ℝ} {g dg k dk : ℝ → ℝ}
    (hab : a ≤ b) (hK1 : 0 ≤ K1)
    (hg : ContinuousOn g (Icc a b)) (hk : ContinuousOn k (Icc a b))
    (hd : ContinuousOn dk (Icc a b))
    (hgd : ∀ t ∈ Ioo a b, HasDerivAt g (dg t) t)
    (hkd : ∀ t ∈ Ioo a b, HasDerivAt k (dk t) t)
    (hbnd : ∀ t ∈ Ioo a b, |dg t| ≤ K0+K1*(-dk t))
    (hvar : k a-k b ≤ 1) :
    |g b-g a| ≤ K0*(b-a)+K1 := by
  have hdi := hd.intervalIntegrable_of_Icc (μ := volume) hab
  have hNI : IntervalIntegrable (fun t => -dk t) volume a b := hdi.neg
  have hKI : IntervalIntegrable (fun t => K1*(-dk t)) volume a b := hNI.const_mul K1
  have hBi : IntervalIntegrable (fun t => K0+K1*(-dk t)) volume a b :=
    intervalIntegrable_const.add hKI
  have H := norm_sub_le_integral_of_norm_deriv_le_of_le hab hg
    (fun t ht => (hgd t ht).differentiableAt.differentiableWithinAt)
    (ae_of_all _ fun t ht => by rw [(hgd t ht).deriv]; exact hbnd t ht) hBi
  rw [Real.norm_eq_abs,intervalIntegral.integral_add
    (f := fun _ => K0) (g := fun t => K1*(-dk t)) intervalIntegrable_const
    hKI,intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_neg,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hk hkd hdi] at H
  simp only [smul_eq_mul] at H
  nlinarith only [H,mul_le_mul_of_nonneg_left hvar hK1]

/-- Graph node RR-63-DC2-I2, second I3 form (RR-63D-C2 §2.6,
I4c): integrate the improved outgoing first jet with its exact negative
power. The endpoint factor is |v|/a, with a=c²-1/2+theta>0. -/
theorem rr63Dc2I2_secondC0 {D : Set (ℝ × ℝ)} {f r : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 2 f D)
    {u v a R K : ℝ} (huv : u ≤ v) (hv : v < 0) (ha : 0 < a)
    (_hR : 0 ≤ R) (hK : 0 ≤ K)
    (hseg : ∀ t ∈ Icc u v, (u,t) ∈ D) (hz : f (u,u) = 0)
    (hr : ∀ t ∈ Icc u v, 0 ≤ r (u,t) ∧ r (u,t) ≤ R)
    (hfirst : ∀ t ∈ Icc u v,
      |partialV D f (u,t)| ≤ K*(r (u,t))^2*|u|^a*|t|^(-a-1)) :
    |f (u,v)| ≤ (K/a)*R^2*(|u|^a*|v|^(-a-1))*|v| := by
  have hfc : ContinuousOn (fun t => partialV D f (u,t)) (Icc u v) :=
    (contDiffOn_partialV (n := 1) hf hD).continuousOn.comp (by fun_prop) hseg
  have hwc : ContinuousOn (fun t : ℝ => |t|^(-a-1)) (Icc u v) :=
    continuous_abs.continuousOn.rpow_const
      (fun t ht => Or.inl (abs_pos.mpr (ht.2.trans_lt hv).ne).ne')
  have hi := Energy2.integral_partialV_segment hD (hf.of_le (by norm_num))
    (a := u) (b := v) (u := u) (by simpa only [uIcc_of_le huv] using hseg)
  rw [hz,sub_zero] at hi
  have hmajor : ContinuousOn (fun t : ℝ => (K*R^2*|u|^a)*|t|^(-a-1)) (Icc u v) :=
    continuousOn_const.mul hwc
  have H := intervalIntegral.integral_mono_on huv
    (hfc.abs.intervalIntegrable_of_Icc (μ := volume) huv)
    (hmajor.intervalIntegrable_of_Icc (μ := volume) huv)
    (fun t ht => (hfirst t ht).trans (by
      have hh := pow_le_pow_left₀ (hr t ht).1 (hr t ht).2 2
      gcongr))
  rw [intervalIntegral.integral_const_mul] at H
  have hp := mul_le_mul_of_nonneg_left (Ri211.integral_negative_power huv hv ha)
    (show 0 ≤ K*R^2*|u|^a by positivity)
  have hvp : |v|^(-a-1)*|v| = |v|^(-a) := by
    calc
      _ = |v|^(-a-1)*|v|^(1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add (abs_pos.mpr hv.ne)]; congr 1; ring
  calc
    _ = |∫ t in u..v, partialV D f (u,t)| := by rw [hi]
    _ ≤ ∫ t in u..v, |partialV D f (u,t)| :=
      intervalIntegral.abs_integral_le_integral_abs huv
    _ ≤ (K*R^2*|u|^a)*(|v|^(-a)/a) := H.trans hp
    _ = _ := by rw [← hvp]; ring

end CriticalCollapse.RrChainB

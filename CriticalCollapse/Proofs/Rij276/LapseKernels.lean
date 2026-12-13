module

public import CriticalCollapse.Proofs.Rij276.MixedKernels
public import CriticalCollapse.Proofs.LocRi191.PowerIntegral

@[expose] public section
namespace CriticalCollapse.Rij276
open Set MeasureTheory Ri211 LocRi191

/-- Graph node RR-63A-C1, kernel regularity in clause 6.6
(RR-63A-CLOSE L233–244): arbitrary real powers of the absolute
negative segment parameter are continuous on the closed null interval. -/
theorem negative_segment_power_continuous {u v e : ℝ} (hv : v < 0) :
    ContinuousOn (fun t => |t|^e) (Icc u v) :=
  continuous_abs.continuousOn.rpow_const (fun _t ht => Or.inl (abs_pos.mpr (ht.2.trans_lt hv).ne).ne')

/-- Graph node RR-63A-C1, incoming lapse integrals in clause 6.6
(RR-63A-CLOSE L233–239): the three nonnegative source kernel terms
integrate to the displayed endpoint powers, with exact delta denominator
and mixed-kernel factor two. -/
theorem incoming_lapse_kernel_integral {u v d δ a b c : ℝ} (huv : u ≤ v)
    (hv : v < 0) (hd : 0 ≤ d) (hδ : 0 < δ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (∫ s in u..v, (a*(|s|/|v|)^d+b*|s|^(δ-1)+c*(|s|^δ*|s*v|^(-(1:ℝ)/2)))) ≤
      a*|u| *(|u|/|v|)^d+(b/δ)*|u|^δ+2*c*|u|^δ*Real.sqrt (|u|/|v|) := by
  have hu := huv.trans_lt hv
  have hU : 0 < |u| := abs_pos.mpr hu.ne
  have hV : 0 < |v| := abs_pos.mpr hv.ne
  have hratio : ContinuousOn (fun s => (|s|/|v|)^d) (Icc u v) :=
    (continuous_abs.continuousOn.div_const _).rpow_const (fun s hs =>
      Or.inl (div_pos (abs_pos.mpr (hs.2.trans_lt hv).ne) hV).ne')
  have hpow := negative_segment_power_continuous (u := u) (e := δ-1) hv
  have hpowδ := negative_segment_power_continuous (u := u) (e := δ) hv
  have hk : ContinuousOn (fun s => |s*v|^(-(1:ℝ)/2)) (Icc u v) :=
    ((continuous_abs.comp (continuous_id.mul continuous_const)).continuousOn).rpow_const
      (fun s hs => Or.inl (abs_ne_zero.mpr (mul_ne_zero (hs.2.trans_lt hv).ne hv.ne)))
  have hiR := hratio.intervalIntegrable_of_Icc (μ := volume) huv
  have hiP := hpow.intervalIntegrable_of_Icc (μ := volume) huv
  have hiK := hk.intervalIntegrable_of_Icc (μ := volume) huv
  have hiProd : IntervalIntegrable (fun s => |s|^δ*|s*v|^(-(1:ℝ)/2)) volume u v := by
    simpa only [Pi.mul_def] using (hpowδ.mul hk).intervalIntegrable_of_Icc (μ := volume) huv
  have hR : (∫ s in u..v, (|s|/|v|)^d) ≤ |u| *(|u|/|v|)^d := by
    have hpoint (s : ℝ) (hs : s ∈ Icc u v) : (|s|/|v|)^d ≤ (|u|/|v|)^d := by
      apply Real.rpow_le_rpow (by positivity) _ hd
      apply div_le_div_of_nonneg_right _ (abs_nonneg _)
      rw [abs_of_neg (hs.2.trans_lt hv),abs_of_neg hu]
      linarith only [hs.1]
    have hh := intervalIntegral.integral_mono_on huv hiR intervalIntegrable_const hpoint
    rw [intervalIntegral.integral_const] at hh
    simp only [smul_eq_mul] at hh
    have hlen : v-u ≤ |u| := by rw [abs_of_neg hu]; linarith only [hv]
    exact hh.trans (mul_le_mul_of_nonneg_right hlen (by positivity))
  have hP := riaEs_positive_power_integral huv hv hδ
  have hK : (∫ s in u..v, |s|^δ*|s*v|^(-(1:ℝ)/2)) ≤
      2*|u|^δ*Real.sqrt (|u|/|v|) := by
    have hpoint (s : ℝ) (hs : s ∈ Icc u v) : |s|^δ*|s*v|^(-(1:ℝ)/2) ≤ |u|^δ*|s*v|^(-(1:ℝ)/2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply Real.rpow_le_rpow (abs_nonneg _) _ hδ.le
      rw [abs_of_neg (hs.2.trans_lt hv),abs_of_neg hu]
      linarith only [hs.1]
    have hh := intervalIntegral.integral_mono_on huv hiProd (hiK.const_mul _) hpoint
    rw [intervalIntegral.integral_const_mul] at hh
    have hm := mul_le_mul_of_nonneg_left (lapse_mixed_kernel_integrals huv hv).1
      (show 0 ≤ |u|^δ by positivity)
    nlinarith only [hh,hm]
  rw [intervalIntegral.integral_add ((hiR.const_mul a).add (hiP.const_mul b)) (hiProd.const_mul c),
    intervalIntegral.integral_add (hiR.const_mul a) (hiP.const_mul b),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  have h1 := mul_le_mul_of_nonneg_left hR ha
  have h2 := mul_le_mul_of_nonneg_left hP hb
  have h3 := mul_le_mul_of_nonneg_left hK hc
  have h2' : b*(∫ t in u..v, |t|^(δ-1)) ≤ (b/δ)*|u|^δ := by
    convert h2 using 1; ring
  nlinarith only [h1,h2',h3]

/-- Graph node RR-63A-C1, outgoing lapse integrals in clause 6.6
(RR-63A-CLOSE L240–246): the same three source terms have the
subcritical factor (1-d)^(-1), the delta power and mixed-kernel factor two. -/
theorem outgoing_lapse_kernel_integral {u v d δ a b c : ℝ} (huv : u ≤ v)
    (hv : v < 0) (hd : d < 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (∫ t in u..v, (a*(|u|/|t|)^d+b*|u|^(δ-1)+c*(|u|^δ*|u*t|^(-(1:ℝ)/2)))) ≤
      (a/(1-d))*|u|+(b+2*c)*|u|^δ := by
  have hu := huv.trans_lt hv
  have hU : 0 < |u| := abs_pos.mpr hu.ne
  have hratio : ContinuousOn (fun t => (|u|/|t|)^d) (Icc u v) := by
    apply ContinuousOn.rpow_const
    · exact continuousOn_const.div continuous_abs.continuousOn (fun t ht => (abs_pos.mpr (ht.2.trans_lt hv).ne).ne')
    · intro t ht
      exact Or.inl (div_pos hU (abs_pos.mpr (ht.2.trans_lt hv).ne)).ne'
  have hk : ContinuousOn (fun t => |u*t|^(-(1:ℝ)/2)) (Icc u v) :=
    ((continuous_abs.comp (continuous_const.mul continuous_id)).continuousOn).rpow_const
      (fun t ht => Or.inl (abs_ne_zero.mpr (mul_ne_zero hu.ne (ht.2.trans_lt hv).ne)))
  have hiR := hratio.intervalIntegrable_of_Icc (μ := volume) huv
  have hiK := hk.intervalIntegrable_of_Icc (μ := volume) huv
  have hR := improveA3_power_integral huv hv hd
  have hK := (lapse_mixed_kernel_integrals huv hv).2
  rw [intervalIntegral.integral_add ((hiR.const_mul a).add intervalIntegrable_const) ((hiK.const_mul _).const_mul c),
    intervalIntegral.integral_add (hiR.const_mul a) intervalIntegrable_const,
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  simp only [smul_eq_mul]
  have hlen : v-u ≤ |u| := by rw [abs_of_neg hu]; linarith only [hv]
  have hP := mul_le_mul_of_nonneg_right hlen (show 0 ≤ b*|u|^(δ-1) by positivity)
  have hex : |u| *|u|^(δ-1) = |u|^δ := by
    calc
      _ = |u|^(δ-1)*|u|^(1:ℝ) := by rw [Real.rpow_one]; ring
      _ = _ := by rw [← Real.rpow_add hU]; congr 1; ring
  have h1 := mul_le_mul_of_nonneg_left hR ha
  have h3 := mul_le_mul_of_nonneg_left hK (show 0 ≤ c*|u|^δ by positivity)
  have hPe : |u| *(b*|u|^(δ-1)) = b*|u|^δ := by rw [← hex]; ring
  rw [hPe] at hP
  have heq : a*(|u|/(1-d)) = (a/(1-d))*|u| := by ring
  rw [heq] at h1
  nlinarith only [h1,hP,h3]

end CriticalCollapse.Rij276

module

public import CriticalCollapse.Proofs.Ri211.IntegralTools

@[expose] public section
namespace CriticalCollapse.Ri211
open Set MeasureTheory

/-- Graph node RIA-ES: a nonsingular incoming
power integral is bounded by its endpoint power with coefficient one. -/
theorem riaEs_nonnegative_power_integral {u v e : ℝ} (huv : u ≤ v) (hv : v < 0) (he : 0 ≤ e) :
    (∫ t in u..v, |t|^e) ≤ |u|^(e+1) := by
  have hu := huv.trans_lt hv
  have hU : 0 < |u| := abs_pos.mpr hu.ne
  have hc : ContinuousOn (fun t : ℝ => |t|^e) (Icc u v) :=
    continuous_abs.continuousOn.rpow_const (fun t ht => Or.inl (abs_pos.mpr (ht.2.trans_lt hv).ne).ne')
  have hpoint : ∀ t ∈ Icc u v, |t|^e ≤ |u|^e := by
    intro t ht
    apply Real.rpow_le_rpow (abs_nonneg t) _ he
    rw [abs_of_neg (ht.2.trans_lt hv),abs_of_neg hu]
    linarith only [ht.1]
  have hh := intervalIntegral.integral_mono_on huv (hc.intervalIntegrable_of_Icc (μ := volume) huv)
    (intervalIntegrable_const (c := |u|^e)) hpoint
  rw [intervalIntegral.integral_const] at hh
  simp only [smul_eq_mul] at hh
  have hlen : v-u ≤ |u| := by rw [abs_of_neg hu]; linarith only [hv]
  have hm := mul_le_mul_of_nonneg_right hlen (Real.rpow_nonneg hU.le e)
  have hex : |u| *|u|^e = |u|^(e+1) := by rw [Real.rpow_add hU,Real.rpow_one]; ring
  exact hh.trans (hm.trans_eq hex)

/-- Graph node RIA-ES: integrate the first outgoing
Schwarz power with the exact subcritical constant 1/d. -/
theorem riaEs_positive_power_integral {u v d : ℝ} (huv : u ≤ v) (hv : v < 0) (hd : 0 < d) :
    (∫ t in u..v, |t|^(d-1)) ≤ |u|^d/d := by
  have hu := huv.trans_lt hv
  have he : (∫ t in u..v, |t|^(d-1)) = ∫ x in (-v)..(-u), x^(d-1) := by
    calc
      _ = ∫ t in u..v, (-t)^(d-1) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le huv] at ht
        dsimp only
        rw [abs_of_neg (ht.2.trans_lt hv)]
      _ = _ := by simpa only [zero_sub] using
        (intervalIntegral.integral_comp_sub_left (fun x : ℝ => x^(d-1)) 0 (a := u) (b := v))
  rw [he,integral_rpow (Or.inl (by linarith : -1 < d-1)),show d-1+1=d by ring,abs_of_neg hu]
  apply (div_le_div_iff_of_pos_right hd).2
  have hn : 0 ≤ (-v)^d := Real.rpow_nonneg (by linarith) _
  linarith only [hn]

/-- Graph node RIA-ES: the singular incoming Schwarz
kernel has the uniform coefficient four on 3/4<=d. -/
theorem riaEs_incoming_power_integral {u v d : ℝ} (huv : u ≤ v) (hv : v < 0) (hd : 3/4 ≤ d) :
    (∫ t in u..v, |t|^(-d-1/2)) ≤ 4*|v|^(1/2-d) := by
  have he : 0 < d-1/2 := by linarith only [hd]
  have hh := integral_negative_power (d := d-1/2) huv hv he
  have hex : -(d-1/2)-1 = -d-1/2 := by ring
  have hex' : -(d-1/2) = 1/2-d := by ring
  rw [hex,hex'] at hh
  have hcoef : (|v|^(1/2-d))/(d-1/2) ≤ 4*|v|^(1/2-d) := by
    apply (div_le_iff₀ he).2
    have hn := Real.rpow_nonneg (abs_nonneg v) (1/2-d)
    nlinarith only [hd,hn]
  exact hh.trans hcoef

/-- Graph node RIA-ES: the singular first outgoing
squared kernel has the uniform coefficient two on 3/4<=d. -/
theorem riaEs_outgoing_power_integral {u v d : ℝ} (huv : u ≤ v) (hv : v < 0) (hd : 3/4 ≤ d) :
    (∫ t in u..v, |t|^(-2*d)) ≤ 2*|v|^(1-2*d) := by
  have he : 0 < 2*d-1 := by linarith only [hd]
  have hh := integral_negative_power (d := 2*d-1) huv hv he
  rw [show -(2*d-1)-1 = -2*d by ring,show -(2*d-1)=1-2*d by ring] at hh
  apply hh.trans
  apply (div_le_iff₀ he).2
  have hn := Real.rpow_nonneg (abs_nonneg v) (1-2*d)
  nlinarith only [hd,hn]

end CriticalCollapse.Ri211

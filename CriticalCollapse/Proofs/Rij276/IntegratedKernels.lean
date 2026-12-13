module

public import CriticalCollapse.Proofs.Rij276.NullMajorants
public import CriticalCollapse.Proofs.LocRi191.PowerIntegral

@[expose] public section
namespace CriticalCollapse.Rij276
open Set MeasureTheory LocRi191

/-- Graph node RR-63A-C1, incoming integral in clause 6.4
(RR-63A-CLOSE L216–219): the explicit integrable majorant gives the
source two-term bound, with coefficient eight for the centre kernel. -/
theorem incoming_weighted_kernel_integral {u v R A B H X : ℝ}
    (huv : u ≤ v) (hv : v < 0) (hR : 0 ≤ R) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hH : 0 ≤ H) (hX : 0 ≤ X) (hgap : v-u ≤ 4*R) :
    IntervalIntegrable (fun s => A*Real.sqrt R*X+2*B*H*(v-s)^(-(1:ℝ)/2)) volume u v ∧
    (∫ s in u..v, (A*Real.sqrt R*X+2*B*H*(v-s)^(-(1:ℝ)/2))) ≤
      A*Real.sqrt R*X*|u|+8*B*Real.sqrt R*H := by
  have hi := (incoming_sqrt_kernel u v).1.const_mul (2*B*H)
  have hInt := (intervalIntegrable_const (c := A*Real.sqrt R*X)).add hi
  refine ⟨hInt,?_⟩
  rw [intervalIntegral.integral_add intervalIntegrable_const hi,
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,
    (incoming_sqrt_kernel u v).2]
  simp only [smul_eq_mul]
  have hu := huv.trans_lt hv
  have hlen : v-u ≤ |u| := by rw [abs_of_neg hu]; linarith only [hv]
  have hs : Real.sqrt (v-u) ≤ 2*Real.sqrt R := by
    have hsR := Real.sq_sqrt hR
    have hsG := Real.sq_sqrt (sub_nonneg.mpr huv)
    nlinarith only [hsR,hsG,hgap,Real.sqrt_nonneg R,Real.sqrt_nonneg (v-u)]
  have h1 := mul_le_mul_of_nonneg_right hlen (show 0 ≤ A*Real.sqrt R*X by positivity)
  have h2 := mul_le_mul_of_nonneg_left hs (show 0 ≤ 4*B*H by positivity)
  nlinarith only [h1,h2]

/-- Graph node RR-63A-C1, outgoing integral in clause 6.4
(RR-63A-CLOSE L220–222): the integrable ratio power retains its exact
subcritical factor (1-d)^(-1). On the compact parameter box this factor is <=2n. -/
theorem outgoing_weighted_kernel_integral {u v R A B H d : ℝ}
    (huv : u ≤ v) (hv : v < 0) (hR : 0 ≤ R) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hH : 0 ≤ H) (hd : d < 1) (hgap : v-u ≤ 4*R) :
    IntervalIntegrable (fun t => A*Real.sqrt R*(|u|/|t|)^d+2*B*H*(t-u)^(-(1:ℝ)/2)) volume u v ∧
    (∫ t in u..v, (A*Real.sqrt R*(|u|/|t|)^d+2*B*H*(t-u)^(-(1:ℝ)/2))) ≤
      (A/(1-d))*Real.sqrt R*|u|+8*B*Real.sqrt R*H := by
  have hp : ContinuousOn (fun t => (|u|/|t|)^d) (Icc u v) := by
    apply ContinuousOn.rpow_const
    · exact continuousOn_const.div continuous_abs.continuousOn (fun t ht => (abs_pos.mpr (ht.2.trans_lt hv).ne).ne')
    · intro t ht
      exact Or.inl (div_pos (abs_pos.mpr (huv.trans_lt hv).ne) (abs_pos.mpr (ht.2.trans_lt hv).ne)).ne'
  have hpi := hp.intervalIntegrable_of_Icc (μ := volume) huv
  have hsi := (outgoing_sqrt_kernel u v).1.const_mul (2*B*H)
  have hInt := (hpi.const_mul (A*Real.sqrt R)).add hsi
  refine ⟨hInt,?_⟩
  rw [intervalIntegral.integral_add (hpi.const_mul _) hsi,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    (outgoing_sqrt_kernel u v).2]
  have hpow := mul_le_mul_of_nonneg_left (improveA3_power_integral huv hv hd)
    (show 0 ≤ A*Real.sqrt R by positivity)
  have hs : Real.sqrt (v-u) ≤ 2*Real.sqrt R := by
    have hsR := Real.sq_sqrt hR
    have hsG := Real.sq_sqrt (sub_nonneg.mpr huv)
    nlinarith only [hsR,hsG,hgap,Real.sqrt_nonneg R,Real.sqrt_nonneg (v-u)]
  have hs' := mul_le_mul_of_nonneg_left hs (show 0 ≤ 4*B*H by positivity)
  calc
    _ ≤ (A*Real.sqrt R)*(|u|/(1-d))+8*B*Real.sqrt R*H := by nlinarith only [hpow,hs']
    _ = _ := by ring

end CriticalCollapse.Rij276

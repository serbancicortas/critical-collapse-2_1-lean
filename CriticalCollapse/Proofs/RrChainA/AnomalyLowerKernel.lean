module

public import CriticalCollapse.Proofs.RrChainA.AnomalyLogLower

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set MeasureTheory

/-- Graph node RR-F1-H, H-low ( L40): on the
first half of an incoming segment, the lapse ratio power loses at most two,
uniformly for every source exponent in [0,1]. -/
theorem rrF1H_halfPower {U V S x : ℝ} (hU : 0 < U) (hV : 0 < V)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hS : U/2 ≤ S) :
    (U/V)^x/2 ≤ (S/V)^x := by
  have hp : (1/2 : ℝ) ≤ (1/2 : ℝ)^x := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
      (by norm_num : (0 : ℝ) < 1/2) (by norm_num : (1/2 : ℝ) ≤ 1) hx1
  calc
    _ ≤ (1/2 : ℝ)^x*(U/V)^x := by
      have hh := mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg (div_nonneg hU.le hV.le) x)
      linarith only [hh]
    _ = ((U/2)/V)^x := by
      rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1/2) (div_nonneg hU.le hV.le)]
      congr 1
      ring
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hS hV.le) hx0

/-- Graph node RR-F1-H, H-low ( L37–42): a
nonnegative differentiated-wave integrand needs its quantitative lower
bound only on the first half of the incoming segment. The rest contributes
with the same sign and can be discarded. -/
theorem rrF1H_incomingIntegralLower {u v L : ℝ} {g : ℝ → ℝ}
    (hu : u < 0) (hv : v < 0) (hquarter : |v| ≤ |u|/4)
    (hg : ContinuousOn g (Icc u v))
    (hpos : ∀ s ∈ Icc u v, 0 ≤ g s)
    (hlow : ∀ s ∈ Icc u (u/2), L ≤ g s) :
    L*(|u|/2) ≤ ∫ s in u..v, g s := by
  have hum : u ≤ u/2 := by linarith only [hu]
  have hmv : u/2 ≤ v := by
    rw [abs_of_neg hu,abs_of_neg hv] at hquarter
    linarith only [hquarter,hu]
  have hleft : Icc u (u/2) ⊆ Icc u v := Icc_subset_Icc le_rfl hmv
  have hright : Icc (u/2) v ⊆ Icc u v := Icc_subset_Icc hum le_rfl
  have hIl := (hg.mono hleft).intervalIntegrable_of_Icc (μ := volume) hum
  have hIr := (hg.mono hright).intervalIntegrable_of_Icc (μ := volume) hmv
  have hlo := intervalIntegral.integral_mono_on hum (intervalIntegrable_const (c := L)) hIl hlow
  have hnon := intervalIntegral.integral_nonneg (μ := volume) hmv (fun s hs => hpos s (hright hs))
  have hsum := intervalIntegral.integral_add_adjacent_intervals hIl hIr
  rw [intervalIntegral.integral_const,smul_eq_mul] at hlo
  rw [abs_of_neg hu]
  linarith only [hlo,hnon,hsum]

end CriticalCollapse.RrChainA

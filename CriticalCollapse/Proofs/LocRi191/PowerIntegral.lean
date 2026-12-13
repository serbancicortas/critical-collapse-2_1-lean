module

public import Mathlib
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
namespace CriticalCollapse.LocRi191
open Set MeasureTheory

/-- Graph node P:main-proposition-region-i#improve-A3-dvr (arXiv v1 L.1130–1131): the integrable subcritical power along a null segment.
The exact constant (1-d)⁻¹ gives the second branch of both source min estimates. -/
theorem improveA3_power_integral {u v d : ℝ} (huv : u ≤ v) (hv : v < 0) (hd : d < 1) :
    (∫ t in u..v, (|u|/|t|)^d) ≤ |u|/(1-d) := by
  have hu : u < 0 := huv.trans_lt hv
  have hU : 0 < -u := neg_pos.mpr hu
  have hV : 0 < -v := neg_pos.mpr hv
  have hVU : -v ≤ -u := neg_le_neg huv
  have he : (∫ t in u..v, (|u|/|t|)^d) =
      (-u)^d * ∫ x in (-v)..(-u), x^(-d) := by
    calc
      _ = ∫ t in u..v, (-u)^d * (-t)^(-d) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le huv] at ht
        have ht0 : t < 0 := ht.2.trans_lt hv
        dsimp only
        rw [abs_of_neg hu,abs_of_neg ht0,Real.div_rpow hU.le (neg_pos.mpr ht0).le,
          div_eq_mul_inv,Real.rpow_neg (neg_pos.mpr ht0).le]
      _ = (-u)^d * ∫ t in u..v, (-t)^(-d) := intervalIntegral.integral_const_mul _ _
      _ = _ := by
        congr 1
        simpa only [zero_sub] using
          (intervalIntegral.integral_comp_sub_left (fun x : ℝ => x^(-d)) 0 (a := u) (b := v))
  rw [he,integral_rpow (Or.inl (by linarith : -1 < -d))]
  have hden : 0 < 1-d := by linarith
  have hmul : (-u)^d * (-u)^(-d+1) = -u := by
    rw [← Real.rpow_add hU, show d + (-d+1) = 1 by ring,Real.rpow_one]
  rw [abs_of_neg hu]
  apply (le_div_iff₀ hden).mpr
  have heq : (-d+1) = 1-d := by ring
  rw [heq, mul_assoc, div_mul_cancel₀ _ hden.ne']
  have hn := mul_nonneg (Real.rpow_nonneg hU.le d) (Real.rpow_nonneg hV.le (1-d))
  rw [heq] at hmul
  nlinarith

end CriticalCollapse.LocRi191

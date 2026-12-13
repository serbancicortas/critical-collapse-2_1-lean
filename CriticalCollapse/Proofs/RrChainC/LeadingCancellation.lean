module

public import CriticalCollapse.Section3.GarfinklePhi
public import Mathlib

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set

/-- Graph nodes RR-F1-T2 and RR-64-B2-SIDES (RR-64-B-C23 §5.3): the
literal frozen Garfinkle scalar in the real power chart has exactly the
source logarithmic leading term, up to one constant independent of V. -/
theorem rrF1T2_garfinklePowerChart {u c m : ℝ} (hu : u < 0) (V : ℝ) :
    garfinklePhi c (u,-|V|^(2*m)) =
      (-c*Real.log |u|-2*c*Real.log (1/2 : ℝ))+
      (-2*c)*Real.log (1+|V|^m*|u|^(-(1 : ℝ)/2)) := by
  have hU : 0 < |u| := abs_pos.mpr hu.ne
  have hratio : -|V|^(2*m)/u = |V|^(2*m)/|u| := by rw [abs_of_neg hu]; ring
  have hsqrt : Real.sqrt (|V|^(2*m)/|u|) = |V|^m*|u|^(-(1 : ℝ)/2) := by
    rw [Real.sqrt_eq_rpow,Real.div_rpow (Real.rpow_nonneg (abs_nonneg V) _) hU.le,
      ← Real.rpow_mul (abs_nonneg V)]
    have he : (2*m)*((1 : ℝ)/2) = m := by ring
    rw [he,show (-1 : ℝ)/2 = -((1 : ℝ)/2) by ring,Real.rpow_neg hU.le,div_eq_mul_inv]
  unfold garfinklePhi
  dsimp only
  rw [hratio,hsqrt,← abs_of_neg hu,Real.log_mul (by norm_num : (1/2 : ℝ) ≠ 0)
    (by positivity : 1+|V|^m*|u|^(-(1 : ℝ)/2) ≠ 0)]
  ring

/-- Graph nodes RR-F1-T2 and RR-64-B2-SIDES (RR-64-B-C23 §5.3): every
positive-order within-domain V jet of the literal frozen scalar has the
coefficient -2c. This uses the actual source formula at real m. -/
theorem rrF1T2_garfinkleLeadingJets {u c m : ℝ} (hu : u < 0)
    (S : Set ℝ) {k : ℕ} (hk : 0 < k) (V : ℝ) :
    iteratedDerivWithin k (fun x => garfinklePhi c (u,-|x|^(2*m))) S V =
      -2*c*iteratedDerivWithin k
        (fun x => Real.log (1+|x|^m*|u|^(-(1 : ℝ)/2))) S V := by
  have heq : (fun x => garfinklePhi c (u,-|x|^(2*m))) =
      (fun x => (-c*Real.log |u|-2*c*Real.log (1/2 : ℝ))+
        (-2*c)*Real.log (1+|x|^m*|u|^(-(1 : ℝ)/2))) := by
    funext x
    exact rrF1T2_garfinklePowerChart hu x
  rw [heq,iteratedDerivWithin_const_add hk,iteratedDerivWithin_const_mul_field]

/-- Graph nodes RR-F1-T2 and RR-64-B2-SIDES (RR-64-B-C23 §5.3): the
n=4 leading cancellation is exact for all real parameters, including the
common exp(-3H) chart factor. The derivatives are partial in V at fixed u. -/
theorem rrF1T2_thirdLeadingCancellation {u c m H : ℝ} (hu : u < 0)
    (S : Set ℝ) (V : ℝ) :
    Real.exp (-3*H)*4*c^2*iteratedDerivWithin 3
        (fun x => Real.log (1+|x|^m*|u|^(-(1 : ℝ)/2))) S V+
      2*c*Real.exp (-3*H)*iteratedDerivWithin 3
        (fun x => garfinklePhi c (u,-|x|^(2*m))) S V = 0 := by
  rw [rrF1T2_garfinkleLeadingJets hu S (by norm_num : 0 < (3 : ℕ))]
  ring

end CriticalCollapse.RrChainC

module

public import CriticalCollapse.Proofs.MiscBGB.SourceGammaWeight

@[expose] public section
namespace CriticalCollapse.MiscBGB

/-- IIF-GAM multiplier estimate (II-F-CLOSE section 5): dropping
Y from the positive denominator gives the exact u power of W. -/
theorem iifGam_W_crude {U V a b C W : ℝ}
    (hU : 0 < U) (hV : 0 ≤ V) (hC : 0 ≤ C)
    (hW : W ≤ C*U^(a+1)/(U^(a+2)+V^b)^2) :
    W ≤ C*U^(-a-3) := by
  have hX : 0 < U^(a+2) := by positivity
  have hY : 0 ≤ V^b := by positivity
  have hden : (U^(a+2))^2 ≤ (U^(a+2)+V^b)^2 := by nlinarith only [hX,hY]
  have hb := div_le_div_of_nonneg_left (by positivity : 0 ≤ C*U^(a+1))
    (by positivity : 0 < (U^(a+2))^2) hden
  have heq : C*U^(a+1)/(U^(a+2))^2 = C*U^(-a-3) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hU.le,div_eq_mul_inv,
      ← Real.rpow_neg hU.le,mul_assoc,← Real.rpow_add hU]
    congr 2 <;> ring
  exact hW.trans (hb.trans_eq heq)

/-- IIF-GAM background profile estimates (II-F-CLOSE section 5):
the proved radial-Jacobian multiplier controls each scalar profile
separately. The V profile retains its V power. -/
theorem iifGam_W_profiles {U V a n C W : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hC : 0 ≤ C)
    (hW : W ≤ C*U^(a+1)/(U^(a+2)+V^(2*n-1))^2) :
    W*(U^(a+1))^2 ≤ C*U^(a-1) ∧
    W*(V^(n-1)*U^(-1/2:ℝ))^2 ≤ C*V^(2*n-2)*U^(-a-4) := by
  have hb := iifGam_W_crude hU hV.le hC hW
  constructor
  · have hh := mul_le_mul_of_nonneg_right hb (sq_nonneg (U^(a+1)))
    convert hh using 1
    rw [← Real.rpow_natCast,← Real.rpow_mul hU.le,mul_assoc,← Real.rpow_add hU]
    congr 2 <;> ring
  · have hh := mul_le_mul_of_nonneg_right hb (sq_nonneg (V^(n-1)*U^(-1/2:ℝ)))
    convert hh using 1
    rw [mul_pow,← Real.rpow_natCast,← Real.rpow_mul hV.le,
      ← Real.rpow_natCast,← Real.rpow_mul hU.le]
    calc
      C*V^(2*n-2)*U^(-a-4) = C*V^((n-1)*2)*U^((-a-3)+(-1/2:ℝ)*2) := by
        congr 2 <;> ring
      _ = C*U^(-a-3)*(V^((n-1)*2)*U^((-1/2:ℝ)*2)) := by
        rw [Real.rpow_add hU]; ring

end CriticalCollapse.MiscBGB

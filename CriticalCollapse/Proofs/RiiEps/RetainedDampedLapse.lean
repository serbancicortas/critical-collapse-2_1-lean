module

public import CriticalCollapse.Proofs.RiiEps.RetainedForcing

@[expose] public section

namespace CriticalCollapse.RiiEps

/-- Graph node RIIE1-D2SHARP (BTHETA-RERUN §0): the paired lapse-radius
coefficient cancels one factor of the mixed radius in the propagator.
The remaining power is the common weight for all three background
second-jet contributions. -/
theorem retained_lapse_damped_kernel
    {U s Y a loss eps C Cg Ck r re g ge K : ℝ}
    (hU : 0 < U) (hs : 0 < s) (hs1 : s ≤ 1) (hY : 0 ≤ Y)
    (ha : -1 ≤ a) (heps : 0 ≤ eps) (hC : 1 ≤ C) (hCk : 0 ≤ Ck)
    (hre : |re| ≤ C*s) (hr : |re-r| ≤ C*eps*s^(a+2-loss))
    (hg0 : 0 ≤ g)
    (hg : g ≤ Cg*s^a/(s^(a+2)+Y))
    (hgd : |ge-g| ≤ C*eps*s^(-loss)*|g|)
    (hK : K ≤ Ck*Real.sqrt (s/U)*((s^(a+2)+Y)/(U^(a+2)+Y))^2) :
    K*|ge*re-g*r| ≤
      (2*C^2*Cg*Ck)*eps*
        (U^(-(1/2 : ℝ))*(s^(a+2)+Y)*s^(a+3/2-loss)/(U^(a+2)+Y)^2) := by
  let D := s^(a+2)+Y
  let D0 := U^(a+2)+Y
  have hD : 0 < D := add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hs _) hY
  have hD0 : 0 < D0 := add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hU _) hY
  have hcoeff := retained_lapse_radius_coefficient hC hs hs1 ha heps hre hr hgd
  rw [abs_of_nonneg hg0] at hcoeff
  have hweight : Real.sqrt (s/U)*s^(1-loss)*s^a =
      U^(-(1/2 : ℝ))*s^(a+3/2-loss) := by
    rw [Real.sqrt_eq_rpow,Real.div_rpow hs.le hU.le,div_eq_mul_inv,← Real.rpow_neg hU.le]
    calc
      (s^(1/2 : ℝ)*U^(-(1/2 : ℝ)))*s^(1-loss)*s^a =
          U^(-(1/2 : ℝ))*(s^(1/2 : ℝ)*s^(1-loss)*s^a) := by ring
      _ = _ := by rw [← Real.rpow_add hs,← Real.rpow_add hs]; congr 2; ring
  calc
    _ ≤ (Ck*Real.sqrt (s/U)*(D/D0)^2)*(2*C^2*eps*s^(1-loss)*g) :=
      mul_le_mul hK hcoeff (abs_nonneg _) (by positivity)
    _ ≤ (Ck*Real.sqrt (s/U)*(D/D0)^2)*(2*C^2*eps*s^(1-loss)*(Cg*s^a/D)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg (by positivity)) (by positivity)
    _ = (2*C^2*Cg*Ck)*eps*((Real.sqrt (s/U)*s^(1-loss)*s^a)*D/D0^2) := by
      field_simp [hD.ne',hD0.ne']
    _ = _ := by
      rw [hweight]
      change (2*C^2*Cg*Ck)*eps*((U^(-(1/2 : ℝ))*s^(a+3/2-loss))*D/D0^2) =
        (2*C^2*Cg*Ck)*eps*(U^(-(1/2 : ℝ))*D*s^(a+3/2-loss)/D0^2)
      ring

end CriticalCollapse.RiiEps

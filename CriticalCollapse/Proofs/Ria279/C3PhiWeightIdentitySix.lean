module

public import CriticalCollapse.Proofs.Ria279.F2FinalWeightsFive

@[expose] public section
namespace CriticalCollapse.Ria279

/-- Graph node RIB-C3PHI, literal B23 weight (RI-GAPS-B L276–303):
the normalized inverse-sqrt weight equals the source's real-power weight. -/
theorem ribC3phi_sourceWeight6 {R U V d : ℝ} (hR : 0 < R) (hU : 0 < U) (hV : 0 < V) :
    (U/V)^d*U/(Real.sqrt R*V^2) = R^(-(1:ℝ)/2)*U^(d+1)*V^(-d-2) := by
  have hsqrt : R^(-(1:ℝ)/2) = 1/Real.sqrt R := by
    rw [show -(1:ℝ)/2 = -((1:ℝ)/2) by ring,Real.rpow_neg hR.le,Real.sqrt_eq_rpow]
    simp only [one_div]
  calc
    _ = (1/Real.sqrt R)*((U/V)^d*U/V^2) := by ring
    _ = _ := by rw [ribF2_finalWeight hU hV,hsqrt]; ring

end CriticalCollapse.Ria279

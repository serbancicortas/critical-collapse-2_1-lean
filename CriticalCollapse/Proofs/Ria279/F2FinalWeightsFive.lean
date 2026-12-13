module

public import CriticalCollapse.Proofs.Ria279.HigherCoefficientFive

@[expose] public section
namespace CriticalCollapse.Ria279

/-- Graph node RIB-F2, T2 in product and ratio form (RI-GAPS-B L245–251). -/
theorem ribF2_finalWeight {U V d : ℝ} (hU : 0 < U) (hV : 0 < V) :
    (U/V)^d*U/V^2 = U^(d+1)*V^(-d-2) := by
  rw [Real.div_rpow hU.le hV.le]
  rw [div_eq_mul_inv (U^d) (V^d),← Real.rpow_neg hV.le]
  have eU : U^d*U = U^(d+1) := by rw [Real.rpow_add_one hU.ne']
  have eV : V^(-d)/V^2 = V^(-d-2) := by
    rw [← Real.rpow_two,← Real.rpow_sub hV]
  calc
    _ = (U^d*U)*(V^(-d)/V^2) := by ring
    _ = _ := by rw [eU,eV]

/-- Graph node RIB-F2, diagonal T2 (RI-GAPS-B L219–253). -/
theorem ribF2_centreWeight {U d : ℝ} (hU : 0 < U) :
    U^(d+1)*U^(-d-2) = U^(-1:ℝ) := by
  rw [← Real.rpow_add hU]
  congr 1
  ring

end CriticalCollapse.Ria279

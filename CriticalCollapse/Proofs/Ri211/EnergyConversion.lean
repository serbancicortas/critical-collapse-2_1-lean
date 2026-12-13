module

public import CriticalCollapse.Proofs.Ri211.Region
public import CriticalCollapse.Proofs.Ri211.EnergyLog

@[expose] public section
namespace CriticalCollapse.Ri211
open Set

/-- Graph node RIA-ES: the exact Region I conversion
that produces delta1 in the incoming and first outgoing Schwarz terms.
The exponent identity is proved in riaEs_exponent_margins. -/
theorem riaEs_weight_conversion {U V R K d : ℝ} (hU : 0 < U) (hV : 0 < V)
    (hK : 0 < K) (_hR : 0 ≤ R) (hRU : R ≤ U) (hd : 1/2 ≤ d)
    (hbound : K*U^(d+2) ≤ V) :
    Real.sqrt R*U^d*V^(1/2-d) ≤ K^(1/2-d)*U^((1-d)*(3+2*d)/2) := by
  let e := d-1/2
  have he : 0 ≤ e := by dsimp [e]; linarith only [hd]
  have hratio : U/V ≤ K⁻¹*U^(-(d+1)) := by
    apply (div_le_iff₀ hV).2
    have hm := mul_le_mul_of_nonneg_left hbound (show 0 ≤ K⁻¹*U^(-(d+1)) by positivity)
    have hex : (K⁻¹*U^(-(d+1)))*(K*U^(d+2)) = U := by
      calc
        _ = (K⁻¹*K)*(U^(-(d+1))*U^(d+2)) := by ring
        _ = U := by rw [inv_mul_cancel₀ hK.ne',one_mul,← Real.rpow_add hU]; ring_nf; simp
    rw [hex] at hm
    exact hm
  have hpow := Real.rpow_le_rpow (div_nonneg hU.le hV.le) hratio he
  have hco : U*(U/V)^e ≤ K^(1/2-d)*U^((1-d)*(3+2*d)/2) := by
    have hm := mul_le_mul_of_nonneg_left hpow hU.le
    have hex : U*(K⁻¹*U^(-(d+1)))^e = K^(1/2-d)*U^((1-d)*(3+2*d)/2) := by
      rw [Real.mul_rpow (inv_nonneg.mpr hK.le) (Real.rpow_nonneg hU.le _),Real.inv_rpow hK.le,
        ← Real.rpow_neg hK.le,← Real.rpow_mul hU.le]
      have hKex : -e = 1/2-d := by dsimp [e]; ring
      rw [hKex]
      calc
        _ = K^(1/2-d)*(U^(1:ℝ)*U^(-(d+1)*e)) := by rw [Real.rpow_one]; ring
        _ = _ := by rw [← Real.rpow_add hU]; congr 1; dsimp [e]; ring
    exact hm.trans_eq hex
  have hsqrt : Real.sqrt R ≤ U^((1:ℝ)/2) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt hRU
  have hm := mul_le_mul_of_nonneg_right hsqrt (show 0 ≤ U^d*V^(1/2-d) by positivity)
  have hex : U^((1:ℝ)/2)*(U^d*V^(1/2-d)) = U*(U/V)^e := by
    rw [Real.div_rpow hU.le hV.le]
    simp only [div_eq_mul_inv]
    rw [← Real.rpow_neg hV.le]
    have heV : -e = 1/2-d := by dsimp [e]; ring
    rw [heV]
    have hUex : U^((1:ℝ)/2)*U^d = U*(U^e) := by
      calc
        _ = U^((1:ℝ)/2+d) := (Real.rpow_add hU _ _).symm
        _ = U^((1:ℝ)+e) := by congr 1; dsimp [e]; ring
        _ = U*U^e := by rw [Real.rpow_add hU,Real.rpow_one]
    calc
      U^((1:ℝ)/2)*(U^d*V^(1/2-d)) = (U^((1:ℝ)/2)*U^d)*V^(1/2-d) := by ring
      _ = (U*U^e)*V^(1/2-d) := by rw [hUex]
      _ = U*(U^e*V^(1/2-d)) := by ring
  have hm' : Real.sqrt R*U^d*V^(1/2-d) ≤ U*(U/V)^e := by
    convert hm.trans_eq hex using 1; ring
  exact hm'.trans hco

end CriticalCollapse.Ri211

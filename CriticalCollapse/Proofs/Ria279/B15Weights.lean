module

public import CriticalCollapse.Proofs.Ria279.FifthGeometry
public import CriticalCollapse.Proofs.Rij276.LapseKernels

@[expose] public section
namespace CriticalCollapse.Ria279
open Set Rij276

/-- Graph node RIB-B15, weight conversions in Steps 2–4
(RI-GAPS-B L136–155): the radius-weighted lapse kernel is U times Z;
its comparison constants are uniform in d. -/
theorem ribB15_weights {U V d : ℝ} (hV : 0 < V) (hVU : V ≤ U) :
    let X := (U/V)^d
    let Z := U^(d-1/2)*V^(-d-1/2)
    let W := U^(d+1/2)*V^(-d-1/2)
    U*Z = W ∧ U^d*V^(-d) = X ∧ Z*V ≤ X ∧ X ≤ W := by
  intro X Z W
  have hU : 0 < U := hV.trans_le hVU
  have hratio : 1 ≤ U/V := (le_div_iff₀ hV).2 (by simpa using hVU)
  have hW : W = (U/V)^(d+1/2) := by
    dsimp only [W]
    rw [Real.div_rpow hU.le hV.le,div_eq_mul_inv (U^(d+1/2)) (V^(d+1/2)),← Real.rpow_neg hV.le]
    congr 2; ring
  have hv1 : V^(-d-1/2)*V = V^(-d+1/2) := by
    calc
      _ = V^(-d-1/2)*V^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hV]; congr 1; ring
  have hZV : Z*V = (U/V)^(d-1/2) := by
    dsimp only [Z]
    rw [mul_assoc,hv1,Real.div_rpow hU.le hV.le,
      div_eq_mul_inv (U^(d-1/2)) (V^(d-1/2)),← Real.rpow_neg hV.le]
    congr 2; ring
  refine ⟨?_,?_,?_,?_⟩
  · dsimp only [Z,W]
    have hu1 : U*U^(d-1/2) = U^(d+1/2) := by
      calc
        _ = U^(1:ℝ)*U^(d-1/2) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hU]; congr 1; ring
    rw [← mul_assoc,hu1]
  · dsimp only [X]
    rw [Real.div_rpow hU.le hV.le,div_eq_mul_inv (U^d) (V^d),← Real.rpow_neg hV.le]
  · rw [hZV]
    exact Real.rpow_le_rpow_of_exponent_le hratio (by linarith)
  · rw [hW]
    exact Real.rpow_le_rpow_of_exponent_le hratio (by linarith)

/-- Graph node RIB-B15, cubic term in Step 2 (RI-GAPS-B L140):
source quadratic smallness absorbs the cubic integral while keeping R. -/
theorem ribB15_cubic_weight {R U V X Z W : ℝ}
    (hR : 0 ≤ R) (_hU : 0 ≤ U) (_hV : 0 ≤ V) (_hX : 0 ≤ X) (hZ : 0 ≤ Z)
    (hRU : R ≤ U) (hUZ : U*Z = W) (hZV : Z*V ≤ X)
    (hsmall : R^2*X ≤ 1) :
    R^4*Z^2*V ≤ R*W := by
  have hh := mul_le_mul_of_nonneg_left hZV (show 0 ≤ R^2 by positivity)
  have hh' : R^2*Z*V ≤ 1 := by nlinarith only [hh,hsmall]
  have hm := mul_le_mul_of_nonneg_left hh' (show 0 ≤ R^2*Z by positivity)
  have hRU' := mul_le_mul_of_nonneg_right hRU (show 0 ≤ R*Z by positivity)
  rw [← hUZ]
  nlinarith only [hm,hRU']

end CriticalCollapse.Ria279

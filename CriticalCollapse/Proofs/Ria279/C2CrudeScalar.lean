module

public import CriticalCollapse.Proofs.Ria279.C2Source
public import CriticalCollapse.Proofs.Ria279.B15Weights

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt GarfExact LocRi191 Ri211 Rij276

/-- Graph node C2PHI-L, Step 2.5(i) (C2PHI-I L275–280):
the scalar kernel Z factors as X times the background outgoing weight. -/
theorem c2phiL_scalar_weight {U V d : ℝ} (hU : 0 < U) (hV : 0 < V) :
    U^(d-1/2)*V^(-d-1/2) = (U/V)^d*(U*V)^(-(1:ℝ)/2) := by
  rw [Real.div_rpow hU.le hV.le,div_eq_mul_inv (U^d) (V^d),← Real.rpow_neg hV.le,
    Real.mul_rpow hU.le hV.le]
  symm
  calc
    _ = (U^d*U^(-(1:ℝ)/2))*(V^(-d)*V^(-(1:ℝ)/2)) := by ring
    _ = _ := by rw [← Real.rpow_add hU,← Real.rpow_add hV]; congr 2 <;> ring

/-- Graph node C2PHI-L, Step 2.5(i) (C2PHI-I L275–280): the
second incoming E3 bound and first outgoing E3 bound imply the crude
actual scalar derivatives with a constant independent of c and K. -/
theorem c2phiL_scalar_algebra {U V d R T a b gu gv : ℝ}
    (hV : 0 < V) (hVU : V ≤ U) (hR : 0 ≤ R) (hRU : R ≤ U)
    (hT : 0 ≤ T) (hsmall : U^2*(U/V)^d ≤ 1)
    (ha : |a| ≤ T*R^2*(U^(d-1/2)*V^(-d-1/2)))
    (hb : |b| ≤ T*R*(U^(d-1/2)*V^(-d-1/2))*V)
    (hgu : |gu| ≤ U⁻¹) (hgv : |gv| ≤ (U*V)^(-(1:ℝ)/2)) :
    |b+gu| ≤ (1+T)/U ∧ |a+gv| ≤ (1+T)*(U*V)^(-(1:ℝ)/2) := by
  have hU : 0 < U := hV.trans_le hVU
  let X := (U/V)^d
  let Z := U^(d-1/2)*V^(-d-1/2)
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hw := (ribB15_weights (d := d) hV hVU).2.2.1
  have hRUX : R*U*X ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_right hRU (show 0 ≤ U*X by positivity)
    nlinarith only [hh,hsmall]
  have hR2X : R^2*X ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR hRU 2) hX
    exact hh.trans hsmall
  constructor
  · have hbU : |b| *U ≤ T := by
      have h1 := mul_le_mul_of_nonneg_right hb hU.le
      have h2 := mul_le_mul_of_nonneg_left hw (show 0 ≤ T*R*U by positivity)
      have h3 := mul_le_mul_of_nonneg_left hRUX hT
      nlinarith only [h1,h2,h3]
    have hbb : |b| ≤ T/U := (le_div_iff₀ hU).2 hbU
    have hh := (abs_add_le b gu).trans (add_le_add hbb hgu)
    convert hh using 1; ring
  · rw [c2phiL_scalar_weight hU hV] at ha
    have h2 := mul_le_mul_of_nonneg_left hR2X
      (show 0 ≤ T*(U*V)^(-(1:ℝ)/2) by positivity)
    have haa : |a| ≤ T*(U*V)^(-(1:ℝ)/2) := by nlinarith only [ha,h2]
    have hh := (abs_add_le a gv).trans (add_le_add haa hgv)
    nlinarith only [hh]

end CriticalCollapse.Ria279

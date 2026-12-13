module

public import CriticalCollapse.Proofs.Ri211.PowerKernels
public import CriticalCollapse.Proofs.Ri211.WeightedSlicing
public import CriticalCollapse.Proofs.Ri211.EnergyConversion
public import CriticalCollapse.Proofs.Ri211.TriangleTools

@[expose] public section
namespace CriticalCollapse.Ri211
open Set MeasureTheory CentreExt

/-- Graph node RIA-ES: squaring one positive
real power doubles its exponent in the source Schwarz kernels. -/
theorem riaEs_rpow_sq {x : ℝ} (hx : 0 ≤ x) (e : ℝ) : (x^e)^2 = x^(2*e) := by
  rw [← Real.rpow_two,← Real.rpow_mul hx]
  congr 1
  ring

/-- Graph node RIA-ES: the exact incoming squared
kernel bound before taking its square root. -/
theorem riaEs_incoming_kernel_square {u t d : ℝ} (hut : u ≤ t) (ht : t < 0) (hd : 3/4 ≤ d) :
    (∫ s in u..t, (|s|^(d-1/2)*|t|^(-d-1/2))^2) ≤
      (|u|^d*|t|^(-d-1/2))^2 := by
  have he : (∫ s in u..t, (|s|^(d-1/2)*|t|^(-d-1/2))^2) =
      |t|^(-2*d-1)*(∫ s in u..t, |s|^(2*d-1)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s hs
    dsimp only
    rw [mul_pow,riaEs_rpow_sq (abs_nonneg s),riaEs_rpow_sq (abs_nonneg t),
      show 2*(d-1/2)=2*d-1 by ring,show 2*(-d-1/2)=-2*d-1 by ring]
    ring
  rw [he]
  have hh := riaEs_nonnegative_power_integral hut ht (show 0 ≤ 2*d-1 by linarith only [hd])
  rw [show 2*d-1+1=2*d by ring] at hh
  have hm := mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg (abs_nonneg t) (-2*d-1))
  rw [mul_pow,riaEs_rpow_sq (abs_nonneg u),riaEs_rpow_sq (abs_nonneg t),
    show 2*(-d-1/2)=-2*d-1 by ring]
  nlinarith only [hm]

/-- Graph node RIA-ES: the exact first outgoing
squared kernel bound, with coefficient two and no pointwise scalar estimate. -/
theorem riaEs_outgoing_kernel_square {s v d : ℝ} (hsv : s ≤ v) (hv : v < 0) (hd : 3/4 ≤ d) :
    (∫ t in s..v, (|s|^(d-1)*|t|^(-d))^2) ≤
      (Real.sqrt 2*|s|^(d-1)*|v|^(1/2-d))^2 := by
  have he : (∫ t in s..v, (|s|^(d-1)*|t|^(-d))^2) =
      |s|^(2*d-2)*(∫ t in s..v, |t|^(-2*d)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp only
    rw [mul_pow,riaEs_rpow_sq (abs_nonneg s),riaEs_rpow_sq (abs_nonneg t),
      show 2*(d-1)=2*d-2 by ring,show 2*(-d)=-2*d by ring]
  rw [he]
  have hm := mul_le_mul_of_nonneg_left (riaEs_outgoing_power_integral hsv hv hd)
    (Real.rpow_nonneg (abs_nonneg s) (2*d-2))
  rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
    riaEs_rpow_sq (abs_nonneg s),riaEs_rpow_sq (abs_nonneg v),
    show 2*(d-1)=2*d-2 by ring,show 2*(1/2-d)=1-2*d by ring]
  nlinarith only [hm]

/-- Graph node RIA-ES: restoring the energy
weight in either power Schwarz kernel gives exactly K^(1/2-d)*sqrt(M)*W. -/
theorem riaEs_power_flux_factor {U V R K d M : ℝ} (hU : 0 < U) (hV : 0 < V)
    (hK : 0 < K) (hR : 0 ≤ R) (hRU : R ≤ U) (hd : 1/2 ≤ d) (hM : 0 ≤ M)
    (hbound : K*U^(d+2) ≤ V) :
    let δ := (1-d)*(3+2*d)/2
    let W := R*U^(2*δ)
    Real.sqrt (M*W)*R*U^d*V^(1/2-d) ≤ K^(1/2-d)*Real.sqrt M*W := by
  intro δ W
  have hepow : U^(2*δ) = (U^δ)^2 := (riaEs_rpow_sq hU.le δ).symm
  have hsW : Real.sqrt W = Real.sqrt R*U^δ := by
    dsimp only [W]
    rw [Real.sqrt_mul hR,hepow,Real.sqrt_sq (Real.rpow_nonneg hU.le _)]
  have hsMW : Real.sqrt (M*W) = Real.sqrt M*Real.sqrt R*U^δ := by
    rw [Real.sqrt_mul hM,hsW]
    ring
  have hh := riaEs_weight_conversion hU hV hK hR hRU hd hbound
  have hm := mul_le_mul_of_nonneg_left hh (show 0 ≤ Real.sqrt M*R*U^δ by positivity)
  rw [hsMW]
  calc
    _ ≤ (Real.sqrt M*R*U^δ)*(K^(1/2-d)*U^δ) := by
      convert hm using 1; ring
    _ = K^(1/2-d)*Real.sqrt M*W := by
      dsimp only [W]
      rw [hepow]
      ring

end CriticalCollapse.Ri211

module

public import CriticalCollapse.Proofs.RrChainB.OutgoingPowerCalculus
public import CriticalCollapse.Proofs.GarfExact.Exact

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set

/-- Graph node RR-64-A (C4), RR-64A-CLOSE §2.3. The order-k Garfinkle
scalar derivative transforms by the exact logarithm formula for every
positive derivative order and every real similarity index. -/
theorem rr64A_curveGarfinkleJets {c m u V : ℝ} {J : Set ℝ} {k : ℕ}
    (hu : u < 0) (hJ : J ⊆ Iio 0) (hV : V ∈ J) (hk : 0 < k) :
    iteratedDerivWithin k (fun W => GarfExact.phi c (u,outgoingPowerInverse m W)) J V =
      -2*c*iteratedDerivWithin k
        (fun W => Real.log (1+|W|^m*|u|^(-1/2:ℝ))) J V := by
  let U := |u|
  have hU : 0 < U := abs_pos.mpr hu.ne
  let f := fun W : ℝ => Real.log (1+|W|^m*U^(-1/2:ℝ))
  let t := -2*c*Real.log (Real.sqrt U/2)
  have hEq : EqOn (fun W => GarfExact.phi c (u,outgoingPowerInverse m W))
      (fun W => t+(-2*c)*f W) J := by
    intro W hW
    have hW0 : W < 0 := hJ hW
    have hWpos := neg_pos.mpr hW0
    have ha : 0 < Real.sqrt U := Real.sqrt_pos.mpr hU
    have hOh : 0 < 1+|W|^m*U^(-1/2:ℝ) := by positivity
    have hInv : Real.sqrt U*U^(-1/2:ℝ) = 1 := by
      rw [Real.sqrt_eq_rpow,← Real.rpow_add hU]
      norm_num
    have hb : GarfExact.b (u,outgoingPowerInverse m W) = |W|^m := by
      simp only [GarfExact.b,outgoingPowerInverse,neg_neg]
      rw [Real.sqrt_eq_rpow,← Real.rpow_mul hWpos.le,abs_of_neg hW0]
      congr 1
      ring
    have hFact : (Real.sqrt U+|W|^m)/2 =
        (Real.sqrt U/2)*(1+|W|^m*U^(-1/2:ℝ)) := by
      linear_combination -(1/2:ℝ)*|W|^m*hInv
    dsimp only [GarfExact.phi,GarfExact.a,t,f]
    rw [hb,← abs_of_neg hu,hFact,Real.log_mul (by positivity) hOh.ne']
    ring
  rw [iteratedDerivWithin_congr hEq hV,iteratedDerivWithin_const_add hk,
    iteratedDerivWithin_const_mul_field]

module

public import CriticalCollapse.Proofs.RrChainB.OutgoingPowerCalculus
public import CriticalCollapse.Proofs.GarfExact.Exact

@[expose] public section
namespace CriticalCollapse.RrChainB

open Set

/-- Graph node RR-64-A (C4), RR-64A-CLOSE §2.3. At fixed negative
incoming coordinate the Garfinkle profile has the exact outgoing
derivative formula in the real-index chart, including the closed endpoints. -/
theorem rr64A_garfinkleChartDerivative {c m u a b : ℝ} (hu : u < 0) (hb : b < 0)
    (j : ℕ) (hj : 0 < j) {V : ℝ} (hV : V ∈ Icc a b) :
    iteratedDerivWithin j (fun t => GarfExact.phi c (u,outgoingPowerInverse m t))
        (Icc a b) V =
      (-2*c)*iteratedDerivWithin j
        (fun t => Real.log (1+|t|^m*|u|^(-1/2:ℝ))) (Icc a b) V := by
  let K := -2*c*Real.log (Real.sqrt |u|/2)
  let F := fun t : ℝ => Real.log (1+|t|^m*|u|^(-1/2:ℝ))
  have hEq : EqOn (fun t => GarfExact.phi c (u,outgoingPowerInverse m t))
      (fun t => K+(-2*c)*F t) (Icc a b) := by
    intro t ht
    have ht0 := ht.2.trans_lt hb
    have hU : 0 < |u| := abs_pos.mpr hu.ne
    have hS : 0 < Real.sqrt |u| := Real.sqrt_pos.mpr hU
    have hPow : Real.sqrt ((-t)^(2*m)) = |t|^m := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (neg_nonneg.mpr ht0.le), abs_of_neg ht0,
        show (2*m)*(1/2:ℝ) = m by ring]
    have hInv : |u|^(-1/2:ℝ) = (Real.sqrt |u|)⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hU.le]
      congr 1
      ring
    change -2*c*Real.log ((Real.sqrt (-u)+Real.sqrt (-(-((-t)^(2*m)))))/2) = K+(-2*c)*F t
    rw [neg_neg, ← abs_of_neg hu, hPow]
    have hAdd : (Real.sqrt |u|+|t|^m)/2 =
        (Real.sqrt |u|/2)*(1+|t|^m*|u|^(-1/2:ℝ)) := by
      rw [hInv]
      field_simp
    rw [hAdd, Real.log_mul (by positivity : Real.sqrt |u|/2 ≠ 0)
      (by positivity : 1+|t|^m*|u|^(-1/2:ℝ) ≠ 0)]
    dsimp only [K, F]
    ring
  rw [iteratedDerivWithin_congr hEq hV, iteratedDerivWithin_const_add hj,
    iteratedDerivWithin_const_mul_field]

end CriticalCollapse.RrChainB

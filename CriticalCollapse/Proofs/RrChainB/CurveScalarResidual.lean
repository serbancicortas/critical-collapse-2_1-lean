module

public import CriticalCollapse.Proofs.Rii283.CurveCalculus
public import CriticalCollapse.Proofs.Rii283.CurveFactors
public import CriticalCollapse.Proofs.Rii295.BootstrapInitial

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set

/-- Graph node RR-64-A (B2), RR-64A-CLOSE §2.2. The defining integral
of the approximate scalar gives exact equality with the trace at the
closed matching curve, including its endpoints. -/
theorem rr64A_curveScalarValue {c L u : ℝ} {φ : ℝ × ℝ → ℝ} {θ : ℝ → ℝ} :
    phiA c L θ (fun t => φ (t,vCurve c L t)) (u,vCurve c L u) = φ (u,vCurve c L u) := by
  simp only [phiA,intervalIntegral.integral_same,add_zero]

/-- Graph node RR-64-A (B2), RR-64A-CLOSE §2.2. The radius and outgoing
radius errors give the relative outgoing scalar error using the exact
trace of the approximate scalar ODE. This calculation works at real `c`. -/
theorem rr64A_curveScalarRelative {c L u r ν f A K : ℝ}
    (hL : L < 0) (hu : u < 0) (hX1 : |u| ≤ 1) (hxlo : 3/4 ≤ c^2) (hxhi : c^2 ≤ 1)
    (hr : 0 ≤ r) (hν : 1/4 ≤ ν) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hKcurve : |vCurve c L u| = K*|u|^(c^2+2))
    (hRadius : |r-(vCurve c L u-u)/2| ≤ A*|u|^3)
    (hNu : |ν-1/2| ≤ A*|u|^(2-alphaC c)) :
    let U := |u|
    let t := U^(2-alphaC c)
    let B := 2*A+K
    let D := 4*(A+1)
    let fa := (Real.sqrt r*f/ν)*dvRA c L (u,vCurve c L u)/Real.sqrt (U/2)
    |f-fa| ≤ (B+D+B*D)*t*|f| := by
  intro U t B D fa
  let q := c^2
  let β := 2-alphaC c
  have hX : 0 < U := abs_pos.mpr hu.ne
  have hq : 0 < q := by linarith only [hxlo]
  have hc : c ≠ 0 := sq_pos_iff.mp hq
  have hβ0 : 0 ≤ β := by
    change 0 ≤ 2-q*(q+1)
    nlinarith only [hxhi,mul_nonneg (sub_nonneg.mpr hxhi) (show 0 ≤ q+1 by positivity)]
  have hβ2 : β ≤ 2 := by dsimp [β,alphaC]; exact sub_le_self _ (by positivity)
  have hβq : β ≤ q+1 := by
    change 2-q*(q+1) ≤ q+1
    nlinarith only [sq_nonneg (q-3/4),hxlo]
  have hRadius' : |r-(vCurve c L u+U)/2| ≤ A*U^3 := by
    simpa only [U,abs_of_neg hu,sub_eq_add_neg] using hRadius
  have hR := Rii283.scalarApproxOnCurveC_radius_factor hX hX1 hβ0 hβ2 hβq hK hA hKcurve hRadius'
  let k := 1/(2*(q+2))
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hk1 : k ≤ 1 := (div_le_iff₀ (by positivity)).2 (by linarith only [hq])
  have hBound := Rii283.scalarApproxOnCurveC_factor_bound (r := r) (d := ν)
    (da := dvRA c L (u,vCurve c L u)) (t := t) (by positivity : 0 < U/2) hr
    (show 0 ≤ B by dsimp only [B]; positivity) hA hk
    (Real.rpow_nonneg hX.le _) (Real.rpow_le_one hX.le hX1 hβ0) hν hR hNu
    (Rii295.dvRA_on_curveC hc hL.ne hu)
  have hcoeff : B+4*(A+k)+B*(4*(A+k)) ≤ B+D+B*D := by
    have hB : 0 ≤ B := by dsimp only [B]; positivity
    have hDA : 4*(A+k) ≤ D := by dsimp only [D]; linarith only [hk1]
    exact add_le_add (add_le_add_right hDA _) (mul_le_mul_of_nonneg_left hDA hB)
  have hFactor : f-fa = -( ((Real.sqrt r/Real.sqrt (U/2)) *
      (dvRA c L (u,vCurve c L u)/ν)-1)*f) := by dsimp only [fa]; ring
  rw [hFactor,abs_neg,abs_mul]
  exact mul_le_mul_of_nonneg_right
    (hBound.trans (mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hX.le _))) (abs_nonneg _)

end CriticalCollapse.RrChainB

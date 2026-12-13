module

public import CriticalCollapse.Proofs.RrChainB.CurveData
public import CriticalCollapse.Proofs.GarfExact.Exact

@[expose] public section
namespace CriticalCollapse.RrChainB

/-- Graph node RR-64-A (A1–A3), RR-64A-CLOSE §2.1. The explicit
Garfinkle value and null jets give the leading terms at the matching
curve, including the controlled incoming first-jet expansion. -/
theorem rr64A_curveGarfinkleTrace {c U K : ℝ}
    (hU : 0 < U) (hU1 : U ≤ 1) (hK : 0 < K)
    (hx0 : 3/4 ≤ c^2) (hx1 : c^2 ≤ 1) :
    let x := c^2
    let Y := K*U^(x+2)
    let p := (-U,-Y)
    let s := Real.sqrt (Y/U)
    let α := x*(x+1)
    GarfExact.phi c p = -c*Real.log U-2*c*Real.log ((1+s)/2) ∧
    |GarfExact.phiU c p-(c/U)*(1-s)| ≤ K*U^(1-α+(x+1)/2) ∧
    |GarfExact.phiU c p-c/U| ≤ Real.sqrt K*U^(1-α) ∧
    GarfExact.phiV c p = c/(Y+Real.sqrt (U*Y)) := by
  intro x Y p s α
  have hY : 0 < Y := by dsimp only [Y]; positivity
  have hs : 0 < s := Real.sqrt_pos.mpr (div_pos hY hU)
  have hA : 0 < Real.sqrt U := Real.sqrt_pos.mpr hU
  have hS : s^2 = Y/U := Real.sq_sqrt (div_nonneg hY.le hU.le)
  have hB : Real.sqrt Y = Real.sqrt U*s := by
    dsimp only [s]
    rw [← Real.sqrt_mul hU.le]
    congr 1
    field_simp
  have hSform : s = Real.sqrt K*U^((x+1)/2) := by
    have hQuot : Y/U = K*U^(x+1) := by
      dsimp only [Y]
      rw [show x+2 = x+1+1 by ring,Real.rpow_add hU,Real.rpow_one]
      field_simp
    dsimp only [s]
    rw [hQuot,Real.sqrt_mul hK.le,Real.sqrt_eq_rpow (U^(x+1)),← Real.rpow_mul hU.le]
    congr 1
    ring
  have hc : |c| ≤ 1 := by
    apply (sq_le_sq₀ (abs_nonneg c) zero_le_one).mp
    simpa only [sq_abs,one_pow] using hx1
  have hMargin := (rr64A_curveMargins hx0 hx1).1
  have hPhiU : GarfExact.phiU c p = c/(U*(1+s)) := by
    simp only [GarfExact.phiU,GarfExact.a,GarfExact.b,p,neg_neg,hB]
    congr 1
    rw [mul_add,← mul_assoc,← pow_two,Real.sq_sqrt hU.le]
    ring
  refine ⟨?_,?_,?_,?_⟩
  · simp only [GarfExact.phi,GarfExact.a,GarfExact.b,p,neg_neg,hB]
    rw [show (Real.sqrt U+Real.sqrt U*s)/2 = Real.sqrt U*((1+s)/2) by ring,
      Real.log_mul hA.ne' (by positivity),Real.log_sqrt hU.le]
    ring
  · rw [hPhiU]
    have hIdentity : c/(U*(1+s))-(c/U)*(1-s) = c*s^2/(U*(1+s)) := by
      field_simp
      <;> ring
    rw [hIdentity,abs_div,abs_of_pos (by positivity : 0 < U*(1+s)),abs_mul,
      abs_of_nonneg (sq_nonneg s),hS]
    calc
      _ ≤ (1*(Y/U))/U := by gcongr <;> linarith only [hU,hs,mul_nonneg hU.le hs.le]
      _ = K*U^x := by
        dsimp only [Y]
        rw [Real.rpow_add hU,Real.rpow_two]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hU hU1 (by dsimp only [α,x]; linarith only [hMargin]))
        hK.le
  · rw [hPhiU]
    have hIdentity : c/(U*(1+s))-c/U = -(c*s)/(U*(1+s)) := by
      field_simp
      <;> ring
    rw [hIdentity,abs_div,abs_of_pos (by positivity : 0 < U*(1+s)),abs_neg,abs_mul,abs_of_pos hs]
    calc
      _ ≤ (1*s)/U := by gcongr <;> linarith only [hU,hs,mul_nonneg hU.le hs.le]
      _ = Real.sqrt K*U^((x+1)/2-1) := by
        rw [one_mul,hSform,mul_div_assoc]
        congr 1
        calc
          U^((x+1)/2)/U = U^((x+1)/2)/U^(1:ℝ) :=
            congrArg (fun den => U^((x+1)/2)/den) (Real.rpow_one U).symm
          _ = _ := (Real.rpow_sub hU _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hU hU1 (by dsimp only [α,x]; linarith only [hMargin]))
        (Real.sqrt_nonneg _)
  · simp only [GarfExact.phiV,GarfExact.a,GarfExact.b,p,neg_neg,Real.sqrt_mul hU.le]
    congr 1
    rw [mul_add,mul_comm (Real.sqrt Y) (Real.sqrt U),← pow_two,Real.sq_sqrt hY.le]
    ring

end CriticalCollapse.RrChainB

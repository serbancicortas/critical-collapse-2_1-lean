module

public import CriticalCollapse.Proofs.RrChainA.ParameterSource

@[expose] public section

namespace CriticalCollapse.Cond

open Set

set_option autoImplicit false

/-- Compare the first-order B1 rows in the power and corrected labels,
with a constant independent of the perturbation and seam point. -/
theorem rr64b2Seam_weightConversion
    {a m N U M V W r dR dφ Cr Hi Cφ : ℝ}
    (ha : a ∈ Icc (0:ℝ) 1) (hm : 1 ≤ m) (hmN : m ≤ N)
    (hU : 0 < U) (hUM : U ≤ M)
    (hV : 0 ≤ V) (hW : 0 ≤ W) (hVW : V ≤ 2*W)
    (hCr : 0 ≤ Cr) (hHi : 0 ≤ Hi) (hCφ : 0 ≤ Cφ)
    (hR : |r-U/2| ≤ Cr*U^(a+2))
    (hdR : |dR| ≤ Hi*(U^(a+2)+V^(2*m-1)))
    (hdφ : |dφ| ≤ Cφ*(V^(m-1)*U^(-(1/2):ℝ)+U^(a+1))) :
    let A := 1+Cr*(max 1 M)^3
    let F := (2:ℝ)^(2*N)
    |dR| ≤ (Hi*F)*(U^(a+2)+W^(2*m-1)) ∧
    |Real.sqrt r*dφ| ≤ (Real.sqrt A*Cφ*F)*(W^(m-1)+U^(a+3/2)) := by
  intro A F
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hFm : 1 ≤ F := Real.one_le_rpow (by norm_num) (by linarith)
  have hPow (x : ℝ) (hx : 0 ≤ x) (hxN : x ≤ 2*N) : V^x ≤ F*W^x := by
    calc
      _ ≤ (2*W)^x := Real.rpow_le_rpow hV hVW hx
      _ = (2:ℝ)^x*W^x := Real.mul_rpow (by norm_num) hW
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) hxN) (by positivity)
  have hU₁ : U^(a+1) ≤ (max 1 M)^3 := by
    by_cases hu : U ≤ 1
    · exact (Real.rpow_le_one hU.le hu (by linarith [ha.1])).trans
        (one_le_pow₀ (le_max_left _ _))
    · exact (Real.rpow_le_rpow hU.le (hUM.trans (le_max_right _ _)) (by linarith [ha.1])).trans
        (by rw [← Real.rpow_natCast]; exact
          Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) (by norm_num; linarith [ha.2]))
  have hR' : r ≤ A*U := by
    have hExp : U^(a+2) = U^(a+1)*U := by
      calc
        U^(a+2) = U^((a+1)+1) := by ring_nf
        _ = U^(a+1)*U := by rw [Real.rpow_add hU,Real.rpow_one]
    rw [hExp] at hR
    have hBound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hU₁ hCr) hU.le
    have hAbs := (le_abs_self (r-U/2)).trans hR
    dsimp only [A]
    nlinarith
  have hSqrt : Real.sqrt r ≤ Real.sqrt A*U^(1/2:ℝ) := by
    simpa only [Real.sqrt_mul hA,Real.sqrt_eq_rpow] using Real.sqrt_le_sqrt hR'
  constructor
  · have hPV := hPow (2*m-1) (by linarith) (by linarith)
    calc
      _ ≤ Hi*(U^(a+2)+V^(2*m-1)) := hdR
      _ ≤ Hi*(F*U^(a+2)+F*W^(2*m-1)) :=
        mul_le_mul_of_nonneg_left (add_le_add (le_mul_of_one_le_left (by positivity) hFm) hPV) hHi
      _ = _ := by ring
  · have hPV := hPow (m-1) (by linarith) (by linarith)
    have hBound : V^(m-1)*U^(-(1/2):ℝ)+U^(a+1) ≤
        F*(W^(m-1)*U^(-(1/2):ℝ)+U^(a+1)) := by
      rw [mul_add,← mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_right hPV (by positivity))
        (le_mul_of_one_le_left (by positivity) hFm)
    rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    calc
      _ ≤ (Real.sqrt A*U^(1/2:ℝ))*(Cφ*(F*(W^(m-1)*U^(-(1/2):ℝ)+U^(a+1)))) :=
        mul_le_mul hSqrt (hdφ.trans (mul_le_mul_of_nonneg_left hBound hCφ))
          (abs_nonneg _) (by positivity)
      _ = (Real.sqrt A*Cφ*F)*
          (W^(m-1)*(U^(1/2:ℝ)*U^(-(1/2):ℝ))+U^(1/2:ℝ)*U^(a+1)) := by ring
      _ = _ := by
        rw [← Real.rpow_add hU,← Real.rpow_add hU]
        congr 2
        · norm_num
        · congr 1
          ring

end CriticalCollapse.Cond

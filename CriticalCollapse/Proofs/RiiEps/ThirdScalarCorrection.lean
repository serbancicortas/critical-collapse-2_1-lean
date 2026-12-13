module

public import CriticalCollapse.Proofs.RiiEps.ThirdScalarWeightWindow
public import CriticalCollapse.Proofs.RiiOwnerC.ScalarThirdCorrection
public import CriticalCollapse.Proofs.RiiOwnerC.ScalarThirdWeighted

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set

/-- Graph node STRIP2-G, G4 (STRIP2-CLOSE §4.5): a lower radius bound
controls all three inverse half-powers in the commuted scalar equation. -/
theorem strip_inverse_radius_power {U r e : ℝ}
    (hU : 0 < U) (hr : U/4 ≤ r) (he : e ≤ 0) (he' : -3 ≤ e) :
    |r^e| ≤ 64*U^e := by
  have hr0 : 0 < r := (by positivity : 0 < U/4).trans_le hr
  rw [abs_of_nonneg (Real.rpow_nonneg hr0.le _)]
  calc
    _ ≤ (U/4)^e := Real.rpow_le_rpow_of_nonpos (by positivity) hr he
    _ = U^e*4^(-e) := by
      rw [Real.div_rpow hU.le (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 4), div_eq_mul_inv]
    _ ≤ 64*U^e := by
      rw [mul_comm 64]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        _ ≤ (4:ℝ)^(3:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = _ := by norm_num [Real.rpow_ofNat]

/-- Graph node STRIP2-G, G4 (STRIP2-CLOSE §4.5): the three lower-jet
correction products are controlled by the restarted third-scalar weight.
The same comparison applies at the outgoing endpoint and the zero seam. -/
theorem third_scalar_strip_correction_weights {U t n K : ℝ}
    (hU : 0 < U) (hU1 : U ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) (hn : 4 ≤ n) (hK : 1 ≤ K)
    (hw : t^n ≤ K*U^(((2*n-1)/(2*n)+2)/2)) :
    let a := (2*n-1)/(2*n)
    let d := n/(a+2)
    let D := U^(a+2)+t^(2*n-1)
    let R2 := U^(2*a+3)+U^(a+2)*t^(n-1-d)+t^(2*n-2)
    let P1 := U^(a+1)+t^(n-1)*U^(-(1/2) : ℝ)
    let P2 := U^(2*a+2)+t^(n-2)*U^(-(1/2) : ℝ)
    U^(-(1/2) : ℝ)*D*P2+U^(-(1/2) : ℝ)*R2*P1+U^(-(3/2) : ℝ)*D^2*P1 ≤
      (18*(1+K)^(6*n)*K^2)*(U^(3*a+7/2)+t^(n-3)+U^(a+3/2)*t^(n-2-d)) := by
  intro a d D R2 P1 P2
  have ha : 0 < a := div_pos (by linarith) (by linarith)
  have hd : d < n-2 := by
    apply (div_lt_iff₀ (by linarith : 0 < a+2)).mpr
    nlinarith [mul_pos ha (show 0 < n-2 by linarith)]
  let C := 18*(1+K)^(6*n)
  have hC : 18 ≤ C := by
    dsimp [C]
    have := Real.one_le_rpow (show 1 ≤ 1+K by linarith) (show 0 ≤ 6*n by positivity)
    linarith
  have hK2 : 1 ≤ K^2 := by nlinarith [sq_nonneg (K-1)]
  have hK12 : K ≤ K^2 := by nlinarith [mul_nonneg (show 0 ≤ K by linarith) (show 0 ≤ K-1 by linarith)]
  rcases ht.eq_or_lt with hz | ht0
  · have hzero (q : ℝ) (hq : 0 < q) : t^q = 0 := hz ▸ Real.zero_rpow hq.ne'
    dsimp only [D,R2,P1,P2]
    simp only [hzero (2*n-1) (by linarith),hzero (2*n-2) (by linarith),
      hzero (n-1-d) (by linarith),hzero (n-2-d) (by linarith),hzero (n-3) (by linarith),
      hzero (n-1) (by linarith),hzero (n-2) (by linarith),mul_zero,zero_mul,add_zero]
    have hadd (x y : ℝ) : U^x*U^y = U^(x+y) := (Real.rpow_add hU x y).symm
    rw [show (U^(a+2))^2 = U^((a+2)*2) by
      rw [← Real.rpow_natCast,← Real.rpow_mul hU.le]; norm_num]
    simp only [hadd]
    rw [show -(1/2:ℝ)+(a+2)+(2*a+2) = 3*a+7/2 by ring,
      show -(1/2:ℝ)+(2*a+3)+(a+1) = 3*a+7/2 by ring,
      show -(3/2:ℝ)+(a+2)*2+(a+1) = 3*a+7/2 by ring]
    calc
      _ = 3*U^(3*a+7/2) := by ring
      _ ≤ (C*K^2)*U^(3*a+7/2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact (show 3 ≤ C by linarith).trans (le_mul_of_one_le_right (by linarith) hK2)
  · obtain ⟨m,hm,hmU,hcurve,h1,h2,h3⟩ :=
      third_scalar_kernel_window hU ht0 ht1 hn hK hw
    have hpow : t^(n-1-d) ≤ t^(n-1)*m^(-(1/2) : ℝ) := by
      change t^(n-1)*m^(-(1/2) : ℝ) = K*t^(n-1-d) at h1
      rw [h1]
      exact le_mul_of_one_le_left (by positivity) hK
    have hR2 : R2 ≤ U^(2*a+3)+U^(a+2)*(t^(n-1)*m^(-(1/2) : ℝ))+t^(2*n-2) := by
      dsimp only [R2]
      gcongr
    have H := RiiOwnerC.scalarThird_correction_weights n hn hU hU1 ht0 hm hmU
      (show 0 < K by linarith) hcurve
    change t^(n-2)*m^(-(1/2) : ℝ) = K*t^(n-2-d) at h2
    have h3' : t^(2*n-3)*m^(-(1:ℝ)) ≤ K^2*t^(n-3) := h3
    change _ ≤ (C*K^2)*_ 
    calc
      _ ≤ U^(-(1/2) : ℝ)*D*P2+
          U^(-(1/2) : ℝ)*(U^(2*a+3)+U^(a+2)*(t^(n-1)*m^(-(1/2) : ℝ))+t^(2*n-2))*P1+
          U^(-(3/2) : ℝ)*D^2*P1 := by gcongr
      _ ≤ C*(U^(3*a+7/2)+t^(2*n-3)*m^(-(1:ℝ))+U^(a+3/2)*(t^(n-2)*m^(-(1/2):ℝ))) := by
        dsimp only [C,D,P1,P2,a] at *
        simpa only [mul_assoc, mul_comm (U^(-(1/2):ℝ)) (t^(n-2)),
          mul_comm (U^(-(1/2):ℝ)) (t^(n-1)), neg_div] using H
      _ ≤ (C*K^2)*(U^(3*a+7/2)+t^(n-3)+U^(a+3/2)*t^(n-2-d)) := by
        rw [h2, mul_assoc C]
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        rw [mul_add, mul_add]
        refine add_le_add (add_le_add ?_ h3') ?_
        · exact le_mul_of_one_le_left (by positivity) hK2
        · rw [← mul_left_comm]
          exact mul_le_mul_of_nonneg_right hK12 (by positivity)

end CriticalCollapse.RiiEps

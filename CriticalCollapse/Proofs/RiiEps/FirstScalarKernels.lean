module

public import Mathlib

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set MeasureTheory

private theorem positive_power_upper {T U p : ℝ}
    (hT : 0 < T) (hTU : T ≤ U) (hp : -1 < p) :
    (∫ s in T..U, s^p) ≤ U^(p+1)/(p+1) := by
  rw [integral_rpow (Or.inl hp)]
  exact div_le_div_of_nonneg_right
    (sub_le_self _ (Real.rpow_nonneg hT.le _)) (by linarith)

private theorem positive_power_lower {T U p : ℝ}
    (hT : 0 < T) (hTU : T ≤ U) (hp : p < -1) :
    (∫ s in T..U, s^p) ≤ T^(p+1)/(-p-1) := by
  rw [integral_rpow (Or.inr ⟨ne_of_lt hp,by
    rw [uIcc_of_le hTU]; intro hz; linarith [hz.1]⟩)]
  have he : (U^(p+1)-T^(p+1))/(p+1) =
      (T^(p+1)-U^(p+1))/(-p-1) := by
    field_simp [show p+1 ≠ 0 by linarith, show -p-1 ≠ 0 by linarith]; ring
  rw [he]
  exact div_le_div_of_nonneg_right
    (sub_le_self _ (Real.rpow_nonneg (hT.trans_le hTU).le _)) (by linarith)

private theorem power_continuous {T U : ℝ} (hT : 0 < T) (p : ℝ) :
    ContinuousOn (fun s : ℝ => s^p) (Icc T U) :=
  continuousOn_id.rpow_const (fun _ hs => Or.inl (hT.trans_le hs.1).ne')

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.2), free scalar
transport kernel. The closed interval may degenerate; t=0 is included.
The standing width coefficient K is retained. -/
theorem first_scalar_free_kernel {T U W t a n K : ℝ}
    (hT : 0 < T) (hTU : T ≤ U) (hU : U ≤ 1) (ht : 0 ≤ t)
    (htW : t ≤ W) (ha : 0 ≤ a) (hn : 1 ≤ n) (hK : 1 ≤ K)
    (hwidth : W^n ≤ K*T^((a+2)/2)) :
    (∫ s in T..U, (s^(a+2)+t^(2*n-1))*s^(-(3/2) : ℝ)) ≤
      (1+2*K)*(U^(a+3/2)+t^(n-1)) := by
  have hU0 : 0 < U := hT.trans_le hTU
  have hW : 0 ≤ W := ht.trans htW
  have hT1 := hTU.trans hU
  have hpow (s : ℝ) (hs : s ∈ uIcc T U) :
      (s^(a+2)+t^(2*n-1))*s^(-(3/2) : ℝ) =
      s^(a+1/2)+t^(2*n-1)*s^(-(3/2) : ℝ) := by
    rw [uIcc_of_le hTU] at hs
    rw [add_mul,← Real.rpow_add (hT.trans_le hs.1)]
    congr 2
    ring
  have he := intervalIntegral.integral_congr (μ := volume) hpow
  rw [he,intervalIntegral.integral_add
    ((power_continuous hT _).intervalIntegrable_of_Icc hTU)
    (((power_continuous hT _).const_mul _).intervalIntegrable_of_Icc hTU),
    intervalIntegral.integral_const_mul]
  have hI1 := positive_power_upper hT hTU (show -1 < a+1/2 by linarith)
  have hI2 := positive_power_lower hT hTU (by norm_num : -(3/2 : ℝ) < -1)
  norm_num only [show a+1/2+1 = a+3/2 by ring] at hI1
  norm_num at hI2
  have hI1' : (∫ s in T..U, s^(a+1/2)) ≤ U^(a+3/2) := by
    apply hI1.trans
    exact div_le_self (by positivity) (by linarith)
  have hcoord : t^(2*n-1) ≤ t^(n-1)*W^n := by
    have he : t^(2*n-1) = t^(n-1)*t^n := by
      rw [← Real.rpow_add' ht (by linarith : n-1+n ≠ 0)]
      congr 1
      ring
    rw [he]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht htW (by linarith))
      (Real.rpow_nonneg ht _)
  have hTpow : T^((a+2)/2)*T^(-(1/2) : ℝ) ≤ 1 := by
    rw [← Real.rpow_add hT]
    exact Real.rpow_le_one hT.le hT1 (by linarith)
  have htail : t^(2*n-1)*T^(-(1/2) : ℝ) ≤ K*t^(n-1) := by
    calc
      _ ≤ (t^(n-1)*W^n)*T^(-(1/2) : ℝ) :=
        mul_le_mul_of_nonneg_right hcoord (by positivity)
      _ ≤ (t^(n-1)*(K*T^((a+2)/2)))*T^(-(1/2) : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwidth
          (by positivity)) (by positivity)
      _ = K*t^(n-1)*(T^((a+2)/2)*T^(-(1/2) : ℝ)) := by ring
      _ ≤ K*t^(n-1) := mul_le_of_le_one_right (by positivity) hTpow
  have hI2' := mul_le_mul_of_nonneg_left hI2
    (Real.rpow_nonneg ht (2*n-1))
  nlinarith [Real.rpow_nonneg hU0.le (a+3/2),Real.rpow_nonneg ht (n-1)]

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.2), coupled
scalar transport kernel. Keeping t^(n-1) in the target weight absorbs
the singular lower-endpoint monomial. This proves a uniform contraction
power (a+1)/2 for every real a>=0 and n>=1, without a numerical grid. -/
theorem first_scalar_feedback_kernel {T U Umax W t a n K : ℝ}
    (hT : 0 < T) (hTU : T ≤ U) (hUm : U ≤ Umax) (hUmax : Umax ≤ 1)
    (ht : 0 ≤ t) (htW : t ≤ W) (hW1 : W ≤ 1)
    (ha : 0 ≤ a) (hn : 1 ≤ n) (hK : 1 ≤ K)
    (hwidth : W^n ≤ K*T^((a+2)/2)) :
    (∫ s in T..U,
      W*(s^(a+2)+t^(2*n-1))*s^(-(2 : ℝ))*(s^(a+3/2)+W^(n-1))) ≤
      (1+K+3*K^2)*Umax^((a+1)/2)*(U^(a+3/2)+t^(n-1)) := by
  have hU : 0 < U := hT.trans_le hTU
  have hM : 0 < Umax := hU.trans_le hUm
  have hW : 0 ≤ W := ht.trans htW
  have hU1 := hUm.trans hUmax
  have hT1 := hTU.trans hU1
  have hp (p : ℝ) : IntervalIntegrable (fun s : ℝ => s^p) volume T U :=
    (power_continuous (U := U) hT p).intervalIntegrable_of_Icc hTU
  have hexp (s : ℝ) (hs : s ∈ uIcc T U) :
      W*(s^(a+2)+t^(2*n-1))*s^(-(2 : ℝ))*(s^(a+3/2)+W^(n-1)) =
      W*s^(2*a+3/2)+W^n*s^a+
        W*t^(2*n-1)*s^(a-1/2)+W^n*t^(2*n-1)*s^(-(2 : ℝ)) := by
    rw [uIcc_of_le hTU] at hs
    have hs0 := hT.trans_le hs.1
    have he1 : s^(a+2)*s^(-(2 : ℝ))*s^(a+3/2) = s^(2*a+3/2) := by
      rw [← Real.rpow_add hs0,← Real.rpow_add hs0]; congr 1; ring
    have he2 : s^(a+2)*s^(-(2 : ℝ)) = s^a := by
      rw [← Real.rpow_add hs0]; congr 1; ring
    have he3 : s^(-(2 : ℝ))*s^(a+3/2) = s^(a-1/2) := by
      rw [← Real.rpow_add hs0]; congr 1; ring
    have heW : W*W^(n-1) = W^n := by
      nth_rw 1 [← Real.rpow_one W]
      rw [← Real.rpow_add' hW (by linarith : (1 : ℝ)+(n-1) ≠ 0)]
      congr 1; ring
    calc
      _ = W*(s^(a+2)*s^(-(2 : ℝ))*s^(a+3/2))+
          (W*W^(n-1))*(s^(a+2)*s^(-(2 : ℝ)))+
          W*t^(2*n-1)*(s^(-(2 : ℝ))*s^(a+3/2))+
          (W*W^(n-1))*t^(2*n-1)*s^(-(2 : ℝ)) := by ring
      _ = _ := by rw [he1,he2,he3,heW]
  rw [intervalIntegral.integral_congr hexp,
    intervalIntegral.integral_add
      (((hp _).const_mul _).add ((hp _).const_mul _) |>.add ((hp _).const_mul _))
      ((hp _).const_mul _),
    intervalIntegral.integral_add
      (((hp _).const_mul _).add ((hp _).const_mul _)) ((hp _).const_mul _),
    intervalIntegral.integral_add ((hp _).const_mul _) ((hp _).const_mul _)]
  simp only [intervalIntegral.integral_const_mul]
  have i1 := positive_power_upper hT hTU (show -1 < 2*a+3/2 by linarith)
  have i2 := positive_power_upper hT hTU (show -1 < a by linarith)
  have i3 := positive_power_upper hT hTU (show -1 < a-1/2 by linarith)
  have i4 : (∫ s in T..U, s^(-(2 : ℝ))) ≤ T^(-(1 : ℝ)) := by
    convert positive_power_lower hT hTU (by norm_num : -(2 : ℝ) < -1) using 1 <;> norm_num
  have i1' : (∫ s in T..U, s^(2*a+3/2)) ≤ U^(2*a+5/2) := by
    apply i1.trans
    rw [show 2*a+3/2+1 = 2*a+5/2 by ring]
    exact div_le_self (by positivity) (by linarith)
  have i2' : (∫ s in T..U, s^a) ≤ U^(a+1) :=
    i2.trans (div_le_self (by positivity) (by linarith))
  have i3' : (∫ s in T..U, s^(a-1/2)) ≤ 2*U^(a+1/2) := by
    apply i3.trans
    rw [show a-1/2+1 = a+1/2 by ring]
    apply (div_le_iff₀ (by linarith : 0 < a+1/2)).mpr
    nlinarith [Real.rpow_nonneg hU.le (a+1/2)]
  have hpower (p : ℝ) (hp : (a+1)/2 ≤ p) : U^p ≤ Umax^((a+1)/2) :=
    (Real.rpow_le_rpow_of_exponent_ge hU hU1 hp).trans
      (Real.rpow_le_rpow hU.le hUm (by linarith))
  have hwidthU : W^n ≤ K*U^((a+2)/2) := hwidth.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hT.le hTU (by linarith)) (by linarith))
  have hW2 : W^(2*n) ≤ K^2*T^(a+2) := by
    have he : W^(2*n) = (W^n)^2 := by
      rw [← Real.rpow_natCast,← Real.rpow_mul hW]; congr 1; ring
    have heT : (T^((a+2)/2))^2 = T^(a+2) := by
      rw [← Real.rpow_natCast,← Real.rpow_mul hT.le]; congr 1; ring
    rw [he]
    have hh := pow_le_pow_left₀ (Real.rpow_nonneg hW n) hwidth 2
    simpa only [mul_pow,heT] using hh
  have hW2U : W^(2*n) ≤ K^2*U^(a+2) := hW2.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hT.le hTU (by linarith)) (sq_nonneg K))
  have hWt : W*t^(2*n-1) ≤ W^(2*n) := by
    calc
      _ ≤ W*W^(2*n-1) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow ht htW (by linarith)) hW
      _ = _ := by
        nth_rw 1 [← Real.rpow_one W]
        rw [← Real.rpow_add' hW (by linarith : (1 : ℝ)+(2*n-1) ≠ 0)]
        congr 1; ring
  have htn : t^(2*n-1) ≤ t^(n-1)*W^n := by
    calc
      _ = t^(n-1)*t^n := by
        rw [← Real.rpow_add' ht (by linarith : n-1+n ≠ 0)]
        congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow ht htW (by linarith)) (by positivity)
  have term1 : W*(∫ s in T..U, s^(2*a+3/2)) ≤
      Umax^((a+1)/2)*U^(a+3/2) := by
    calc
      _ ≤ W*U^(2*a+5/2) := mul_le_mul_of_nonneg_left i1' hW
      _ ≤ U^(2*a+5/2) := mul_le_of_le_one_left (by positivity) hW1
      _ = U^(a+1)*U^(a+3/2) := by rw [← Real.rpow_add hU]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hpower _ (by linarith)) (by positivity)
  have term2 : W^n*(∫ s in T..U, s^a) ≤
      K*Umax^((a+1)/2)*U^(a+3/2) := by
    calc
      _ ≤ (K*U^((a+2)/2))*U^(a+1) := mul_le_mul hwidthU i2'
        (intervalIntegral.integral_nonneg hTU (fun _ hs => Real.rpow_nonneg (hT.le.trans hs.1) _))
        (by positivity)
      _ = K*(U^((a+1)/2)*U^(a+3/2)) := by
        rw [mul_assoc,← Real.rpow_add hU,← Real.rpow_add hU]; congr 2; ring
      _ ≤ _ := by
        nlinarith [mul_le_mul_of_nonneg_right (hpower ((a+1)/2) le_rfl)
          (by positivity : 0 ≤ U^(a+3/2))]
  have term3 : W*t^(2*n-1)*(∫ s in T..U, s^(a-1/2)) ≤
      2*K^2*Umax^((a+1)/2)*U^(a+3/2) := by
    calc
      _ ≤ (K^2*U^(a+2))*(2*U^(a+1/2)) := mul_le_mul (hWt.trans hW2U) i3'
        (intervalIntegral.integral_nonneg hTU (fun _ hs => Real.rpow_nonneg (hT.le.trans hs.1) _))
        (by positivity)
      _ = 2*K^2*(U^(a+1)*U^(a+3/2)) := by
        calc
          _ = 2*K^2*(U^(a+2)*U^(a+1/2)) := by ring
          _ = _ := by rw [← Real.rpow_add hU,← Real.rpow_add hU]; congr 2; ring
      _ ≤ _ := by
        nlinarith [mul_le_mul_of_nonneg_right (hpower (a+1) (by linarith))
          (by positivity : 0 ≤ U^(a+3/2))]
  have term4 : W^n*t^(2*n-1)*(∫ s in T..U, s^(-(2 : ℝ))) ≤
      K^2*Umax^((a+1)/2)*t^(n-1) := by
    have hcoeff : W^n*t^(2*n-1) ≤ K^2*T^(a+2)*t^(n-1) := by
      calc
        _ ≤ W^n*(t^(n-1)*W^n) := mul_le_mul_of_nonneg_left htn (by positivity)
        _ = W^(2*n)*t^(n-1) := by rw [show W^(2*n) = W^n*W^n by
          rw [← Real.rpow_add' hW (by linarith : n+n ≠ 0)]; congr 1; ring]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hW2 (by positivity)
    calc
      _ ≤ (K^2*T^(a+2)*t^(n-1))*T^(-(1 : ℝ)) := mul_le_mul hcoeff i4
        (intervalIntegral.integral_nonneg hTU (fun _ hs => Real.rpow_nonneg (hT.le.trans hs.1) _))
        (by positivity)
      _ = K^2*t^(n-1)*T^(a+1) := by
        rw [show K^2*T^(a+2)*t^(n-1)*T^(-(1 : ℝ)) =
          K^2*t^(n-1)*(T^(a+2)*T^(-(1 : ℝ))) by ring,← Real.rpow_add hT]
        congr 2; ring
      _ ≤ _ := by
        have hTM : T^(a+1) ≤ Umax^((a+1)/2) :=
          (Real.rpow_le_rpow hT.le hTU (by linarith)).trans (hpower _ (by linarith))
        have hh := mul_le_mul_of_nonneg_left hTM (by positivity : 0 ≤ K^2*t^(n-1))
        convert hh using 1 <;> ring
  have hrest : 0 ≤ K^2*Umax^((a+1)/2)*U^(a+3/2)+
      (1+K+2*K^2)*Umax^((a+1)/2)*t^(n-1) := by positivity
  nlinarith only [term1,term2,term3,term4,hrest]

end CriticalCollapse.RiiEps

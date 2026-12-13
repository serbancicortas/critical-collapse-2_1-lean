module

public import Mathlib

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set MeasureTheory

private theorem second_unit_power {x p q : ℝ}
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (hq : 0 < q) (hqp : q ≤ p) : x^p ≤ x^q := by
  by_cases hz : x = 0
  · subst x
    rw [Real.zero_rpow (by linarith : p ≠ 0),Real.zero_rpow hq.ne']
  · exact Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne hx (Ne.symm hz)) hx1 hqp

/-- Graph node STRIP2-G, G3 (STRIP2-CLOSE section 4.4): the
mixed lapse/radius monomial fits the second scalar weight by a square
inequality, for every real a>=0,n>=3, including the closed zero seam. -/
theorem second_scalar_cross_weight {U t a n : ℝ}
    (hU : 0 < U) (hU1 : U ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : 0 ≤ a) (hn : 3 ≤ n) :
    t^(n-1-n/(a+2))*U^(a+3/2) ≤ U^(2*a+5/2)+t^(n-2) := by
  have hf : n/(a+2) ≤ n/2 := (div_le_iff₀ (by linarith : 0 < a+2)).mpr (by
    nlinarith [mul_nonneg ha (show 0 ≤ n by linarith)])
  have htP := second_unit_power ht ht1 (by linarith : 0 < (n-2)/2)
    (by linarith : (n-2)/2 ≤ n-1-n/(a+2))
  have hUP := Real.rpow_le_rpow_of_exponent_ge hU hU1
    (by linarith : a+5/4 ≤ a+3/2)
  have hh := mul_le_mul htP hUP (Real.rpow_nonneg hU.le _)
    (Real.rpow_nonneg ht _)
  have hx : (U^(a+5/4))^2 = U^(2*a+5/2) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hU.le]; congr 1; ring
  have hy : (t^((n-2)/2))^2 = t^(n-2) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul ht]; congr 1; ring
  nlinarith only [hh,sq_nonneg (U^(a+5/4)-t^((n-2)/2)),
    sq_nonneg (U^(a+5/4)),sq_nonneg (t^((n-2)/2)),hx,hy]

private theorem second_integral_upper {T U p : ℝ}
    (hT : 0 < T) (hTU : T ≤ U) (hp : 0 ≤ p) :
    (∫ s in T..U, s^p) ≤ U^(p+1) := by
  have hU := hT.trans_le hTU
  rw [integral_rpow (Or.inl (show -1 < p by linarith))]
  exact (div_le_div_of_nonneg_right
    (sub_le_self _ (Real.rpow_nonneg hT.le _)) (by linarith)).trans
      (div_le_self (by positivity) (by linarith))

private theorem second_integral_lower {T U p : ℝ}
    (hT : 0 < T) (hTU : T ≤ U) (hp : p < -1) :
    (∫ s in T..U, s^p) ≤ T^(p+1)/(-p-1) := by
  rw [integral_rpow (Or.inr ⟨ne_of_lt hp,by
    rw [uIcc_of_le hTU]; intro hz; linarith [hz.1]⟩)]
  have he : (U^(p+1)-T^(p+1))/(p+1) =
      (T^(p+1)-U^(p+1))/(-p-1) := by
    field_simp [show p+1 ≠ 0 by linarith,show -p-1 ≠ 0 by linarith]; ring
  rw [he]
  exact div_le_div_of_nonneg_right
    (sub_le_self _ (Real.rpow_nonneg (hT.trans_le hTU).le _)) (by linarith)

/-- Graph node STRIP2-G, G3 (STRIP2-CLOSE section 4.4): the
entire differentiated scalar transport kernel fits the weighted second
scalar numerator. The standing width constant K controls every singular
lower-endpoint term; the estimate includes T=U and t=0. -/
theorem second_scalar_transport_kernel {T U t a n K : ℝ}
    (hT : 0 < T) (hTU : T ≤ U) (hU1 : U ≤ 1)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (ha : 0 ≤ a) (hn : 3 ≤ n)
    (hK : 1 ≤ K) (hwidth : t^n ≤ K*T^((a+2)/2)) :
    (∫ s in T..U,
      (s^(2*a+3)+s^(a+2)*t^(n-1-n/(a+2))+t^(2*n-2))*s^(-(3/2) : ℝ)+
      (s^(a+2)+t^(2*n-1))*(s^(a+1)+t^(n-1)*s^(-(1/2) : ℝ))*s^(-(3/2) : ℝ)+
      (s^(a+2)+t^(2*n-1))^2*s^(-(5/2) : ℝ)) ≤
      (12+2*K+K^2+K^3)*(U^(2*a+5/2)+t^(n-2)) := by
  have hU := hT.trans_le hTU
  have hT1 := hTU.trans hU1
  have hK0 : 0 ≤ K := by linarith
  have hp (p : ℝ) : IntervalIntegrable (fun s : ℝ => s^p) volume T U :=
    (continuousOn_id.rpow_const (fun _ hs => Or.inl (hT.trans_le hs.1).ne')).intervalIntegrable_of_Icc hTU
  have hexp (s : ℝ) (hs : s ∈ uIcc T U) :
      (s^(2*a+3)+s^(a+2)*t^(n-1-n/(a+2))+t^(2*n-2))*s^(-(3/2) : ℝ)+
      (s^(a+2)+t^(2*n-1))*(s^(a+1)+t^(n-1)*s^(-(1/2) : ℝ))*s^(-(3/2) : ℝ)+
      (s^(a+2)+t^(2*n-1))^2*s^(-(5/2) : ℝ) =
      3*s^(2*a+3/2)+t^(n-1-n/(a+2))*s^(a+1/2)+t^(2*n-2)*s^(-(3/2) : ℝ)+
      t^(n-1)*s^a+3*t^(2*n-1)*s^(a-1/2)+t^(3*n-2)*s^(-(2 : ℝ))+
      t^(4*n-2)*s^(-(5/2) : ℝ) := by
    rw [uIcc_of_le hTU] at hs
    have hs0 := hT.trans_le hs.1
    have hadd (x y : ℝ) : s^x*s^y = s^(x+y) := (Real.rpow_add hs0 x y).symm
    have htadd (x y : ℝ) (hxy : x+y ≠ 0) : t^x*t^y = t^(x+y) :=
      (Real.rpow_add' ht hxy).symm
    have he1 : s^(2*a+3)*s^(-(3/2) : ℝ) = s^(2*a+3/2) := by rw [hadd]; congr 1; ring
    have he2 : s^(a+2)*s^(-(3/2) : ℝ) = s^(a+1/2) := by rw [hadd]; congr 1; ring
    have he3 : s^(a+2)*s^(a+1)*s^(-(3/2) : ℝ) = s^(2*a+3/2) := by
      rw [hadd,hadd]; congr 1; ring
    have he4 : s^(a+2)*s^(-(1/2) : ℝ)*s^(-(3/2) : ℝ) = s^a := by
      rw [hadd,hadd]; congr 1; ring
    have he5 : s^(a+1)*s^(-(3/2) : ℝ) = s^(a-1/2) := by rw [hadd]; congr 1; ring
    have he6 : s^(-(1/2) : ℝ)*s^(-(3/2) : ℝ) = s^(-(2 : ℝ)) := by rw [hadd]; norm_num
    have he7 : (s^(a+2))^2*s^(-(5/2) : ℝ) = s^(2*a+3/2) := by
      rw [pow_two,hadd,hadd]; congr 1; ring
    have he8 : s^(a+2)*s^(-(5/2) : ℝ) = s^(a-1/2) := by rw [hadd]; congr 1; ring
    have he9 : t^(2*n-1)*t^(n-1) = t^(3*n-2) := by
      rw [htadd _ _ (by linarith)]; congr 1; ring
    have he10 : (t^(2*n-1))^2 = t^(4*n-2) := by
      rw [← Real.rpow_natCast,← Real.rpow_mul ht]; congr 1; ring
    calc
      _ = s^(2*a+3)*s^(-(3/2) : ℝ)+t^(n-1-n/(a+2))*(s^(a+2)*s^(-(3/2) : ℝ))+
          t^(2*n-2)*s^(-(3/2) : ℝ)+s^(a+2)*s^(a+1)*s^(-(3/2) : ℝ)+
          t^(n-1)*(s^(a+2)*s^(-(1/2) : ℝ)*s^(-(3/2) : ℝ))+
          t^(2*n-1)*(s^(a+1)*s^(-(3/2) : ℝ))+
          (t^(2*n-1)*t^(n-1))*(s^(-(1/2) : ℝ)*s^(-(3/2) : ℝ))+
          (s^(a+2))^2*s^(-(5/2) : ℝ)+
          2*t^(2*n-1)*(s^(a+2)*s^(-(5/2) : ℝ))+(t^(2*n-1))^2*s^(-(5/2) : ℝ) := by ring
      _ = _ := by rw [he1,he2,he3,he4,he5,he6,he7,he8,he9,he10]; ring
  rw [intervalIntegral.integral_congr hexp]
  rw [
    intervalIntegral.integral_add (((((((hp _).const_mul _).add ((hp _).const_mul _)).add ((hp _).const_mul _)).add ((hp _).const_mul _)).add ((hp _).const_mul _)).add ((hp _).const_mul _)) ((hp _).const_mul _),
    intervalIntegral.integral_add ((((((hp _).const_mul _).add ((hp _).const_mul _)).add ((hp _).const_mul _)).add ((hp _).const_mul _)).add ((hp _).const_mul _)) ((hp _).const_mul _),
    intervalIntegral.integral_add (((((hp _).const_mul _).add ((hp _).const_mul _)).add ((hp _).const_mul _)).add ((hp _).const_mul _)) ((hp _).const_mul _),
    intervalIntegral.integral_add ((((hp _).const_mul _).add ((hp _).const_mul _)).add ((hp _).const_mul _)) ((hp _).const_mul _),
    intervalIntegral.integral_add (((hp _).const_mul _).add ((hp _).const_mul _)) ((hp _).const_mul _),
    intervalIntegral.integral_add ((hp _).const_mul _) ((hp _).const_mul _)]
  simp only [intervalIntegral.integral_const_mul]
  have i1 : (∫ s in T..U, s^(2*a+3/2)) ≤ U^(2*a+5/2) := by
    convert second_integral_upper hT hTU (by linarith : 0 ≤ 2*a+3/2) using 1 <;> congr 1 <;> ring
  have i2 : (∫ s in T..U, s^(a+1/2)) ≤ U^(a+3/2) := by
    convert second_integral_upper hT hTU (by linarith : 0 ≤ a+1/2) using 1 <;> congr 1 <;> ring
  have i3 : (∫ s in T..U, s^(-(3/2) : ℝ)) ≤ 2*T^(-(1/2) : ℝ) := by
    convert second_integral_lower hT hTU (by norm_num : -(3/2 : ℝ) < -1) using 1 <;> norm_num <;> ring
  have i4 := second_integral_upper hT hTU ha
  have i5 : (∫ s in T..U, s^(a-1/2)) ≤ 2*U^(a+1/2) := by
    rw [integral_rpow (Or.inl (show -1 < a-1/2 by linarith))]
    apply (div_le_div_of_nonneg_right
      (sub_le_self _ (Real.rpow_nonneg hT.le _)) (by linarith)).trans
    rw [show a-1/2+1 = a+1/2 by ring]
    apply (div_le_iff₀ (by linarith : 0 < a+1/2)).mpr
    nlinarith [Real.rpow_nonneg hU.le (a+1/2)]
  have i6 : (∫ s in T..U, s^(-(2 : ℝ))) ≤ T^(-(1 : ℝ)) := by
    convert second_integral_lower hT hTU (by norm_num : -(2 : ℝ) < -1) using 1 <;> norm_num
  have i7 : (∫ s in T..U, s^(-(5/2) : ℝ)) ≤ T^(-(3/2) : ℝ) := by
    have hh := second_integral_lower hT hTU (by norm_num : -(5/2 : ℝ) < -1)
    norm_num at hh
    exact hh.trans (by nlinarith [Real.rpow_nonneg hT.le (-(3/2) : ℝ)])
  have hwidth_pow (j : ℕ) : t^((j:ℝ)*n) ≤ K^j*T^((j:ℝ)*(a+2)/2) := by
    have hh := pow_le_pow_left₀ (Real.rpow_nonneg ht n) hwidth j
    rw [mul_pow] at hh
    have he1 : (t^n)^j = t^((j:ℝ)*n) := by
      rw [← Real.rpow_natCast,← Real.rpow_mul ht]; congr 1; ring
    have he2 : (T^((a+2)/2))^j = T^((j:ℝ)*(a+2)/2) := by
      rw [← Real.rpow_natCast,← Real.rpow_mul hT.le]; congr 1; ring
    rwa [he1,he2] at hh
  have htail (j : ℕ) (hj : 1 ≤ j) :
      t^((j:ℝ)*n+n-2)*T^(-(j:ℝ)/2) ≤ K^j*t^(n-2) := by
    have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
    have he : t^((j:ℝ)*n+n-2) = t^(n-2)*t^((j:ℝ)*n) := by
      rw [← Real.rpow_add' ht (by nlinarith : n-2+(j:ℝ)*n ≠ 0)]; congr 1; ring
    calc
      _ = t^(n-2)*t^((j:ℝ)*n)*T^(-(j:ℝ)/2) := by rw [he]
      _ ≤ t^(n-2)*(K^j*T^((j:ℝ)*(a+2)/2))*T^(-(j:ℝ)/2) := by
        gcongr; exact hwidth_pow j
      _ = K^j*t^(n-2)*T^((j:ℝ)*(a+1)/2) := by
        rw [show t^(n-2)*(K^j*T^((j:ℝ)*(a+2)/2))*T^(-(j:ℝ)/2) =
          K^j*t^(n-2)*(T^((j:ℝ)*(a+2)/2)*T^(-(j:ℝ)/2)) by ring,
          ← Real.rpow_add hT]; congr 2; ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity)
        (Real.rpow_le_one hT.le hT1 (by positivity))
  have term2 := (mul_le_mul_of_nonneg_left i2 (Real.rpow_nonneg ht _)).trans
    (second_scalar_cross_weight hU hU1 ht ht1 ha hn)
  have term3 : t^(2*n-2)*(∫ s in T..U, s^(-(3/2) : ℝ)) ≤ 2*K*t^(n-2) := by
    have hh := mul_le_mul_of_nonneg_left i3 (Real.rpow_nonneg ht (2*n-2))
    have ht' := htail 1 (by omega)
    norm_num at ht'
    rw [show n+n-2 = 2*n-2 by ring] at ht'
    nlinarith only [hh,ht']
  have term4 : t^(n-1)*(∫ s in T..U, s^a) ≤ t^(n-2) := by
    exact (mul_le_mul_of_nonneg_left i4 (Real.rpow_nonneg ht _)).trans
      ((mul_le_of_le_one_right (by positivity)
        (Real.rpow_le_one hU.le hU1 (by linarith))).trans
        (second_unit_power ht ht1 (by linarith) (by linarith)))
  have term5 : 3*t^(2*n-1)*(∫ s in T..U, s^(a-1/2)) ≤ 6*t^(n-2) := by
    have hh := mul_le_mul_of_nonneg_left i5 (show 0 ≤ 3*t^(2*n-1) by positivity)
    have hb : t^(2*n-1)*U^(a+1/2) ≤ t^(n-2) :=
      (mul_le_of_le_one_right (by positivity)
        (Real.rpow_le_one hU.le hU1 (by linarith))).trans
        (second_unit_power ht ht1 (by linarith) (by linarith))
    nlinarith only [hh,hb]
  have term6 : t^(3*n-2)*(∫ s in T..U, s^(-(2 : ℝ))) ≤ K^2*t^(n-2) := by
    have hh := mul_le_mul_of_nonneg_left i6 (Real.rpow_nonneg ht (3*n-2))
    have ht' := htail 2 (by omega)
    norm_num at ht'
    rw [show 2*n+n-2 = 3*n-2 by ring] at ht'
    exact hh.trans ht'
  have term7 : t^(4*n-2)*(∫ s in T..U, s^(-(5/2) : ℝ)) ≤ K^3*t^(n-2) := by
    have hh := mul_le_mul_of_nonneg_left i7 (Real.rpow_nonneg ht (4*n-2))
    have ht' := htail 3 (by omega)
    norm_num at ht'
    rw [show 3*n+n-2 = 4*n-2 by ring] at ht'
    exact hh.trans ht'
  have hrest : 0 ≤ (8+2*K+K^2+K^3)*U^(2*a+5/2)+4*t^(n-2) := by positivity
  nlinarith only [i1,term2,term3,term4,term5,term6,term7,hrest]

/-- Graph node STRIP2-G, G3 (STRIP2-CLOSE section 4.4): the
radius correction in the weighted scalar second derivative fits the
same numerator weight, at both the initial edge and any strip point.
The width coefficient is standing and the closed seam is included. -/
theorem second_scalar_boundary_product {U t a n K : ℝ}
    (hU : 0 < U) (hU1 : U ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : 0 ≤ a) (hn : 3 ≤ n) (hK : 1 ≤ K)
    (hwidth : t^n ≤ K*U^((a+2)/2)) :
    (U^(a+2)+t^(2*n-1))*(U^(a+1)+t^(n-1)*U^(-(1/2) : ℝ))*U^(-(1/2) : ℝ) ≤
      (3+K^2)*(U^(2*a+5/2)+t^(n-2)) := by
  have he1 : U^(a+2)*U^(a+1)*U^(-(1/2) : ℝ) = U^(2*a+5/2) := by
    rw [← Real.rpow_add hU,← Real.rpow_add hU]; congr 1; ring
  have he2 : U^(a+2)*U^(-(1/2) : ℝ)*U^(-(1/2) : ℝ) = U^(a+1) := by
    rw [← Real.rpow_add hU,← Real.rpow_add hU]; congr 1; ring
  have he3 : U^(a+1)*U^(-(1/2) : ℝ) = U^(a+1/2) := by
    rw [← Real.rpow_add hU]; congr 1; ring
  have he4 : U^(-(1/2) : ℝ)*U^(-(1/2) : ℝ) = U^(-(1 : ℝ)) := by
    rw [← Real.rpow_add hU]; norm_num
  have he5 : t^(2*n-1)*t^(n-1) = t^(3*n-2) := by
    rw [← Real.rpow_add' ht (by linarith : 2*n-1+(n-1) ≠ 0)]; congr 1; ring
  have hexp : (U^(a+2)+t^(2*n-1))*(U^(a+1)+t^(n-1)*U^(-(1/2) : ℝ))*U^(-(1/2) : ℝ) =
      U^(2*a+5/2)+t^(n-1)*U^(a+1)+t^(2*n-1)*U^(a+1/2)+t^(3*n-2)*U^(-(1 : ℝ)) := by
    calc
      _ = U^(a+2)*U^(a+1)*U^(-(1/2) : ℝ)+
          t^(n-1)*(U^(a+2)*U^(-(1/2) : ℝ)*U^(-(1/2) : ℝ))+
          t^(2*n-1)*(U^(a+1)*U^(-(1/2) : ℝ))+
          (t^(2*n-1)*t^(n-1))*(U^(-(1/2) : ℝ)*U^(-(1/2) : ℝ)) := by ring
      _ = _ := by rw [he1,he2,he3,he4,he5]
  have h2 : t^(n-1)*U^(a+1) ≤ t^(n-2) :=
    (mul_le_of_le_one_right (Real.rpow_nonneg ht _)
      (Real.rpow_le_one hU.le hU1 (by linarith))).trans
      (second_unit_power ht ht1 (by linarith) (by linarith))
  have h3 : t^(2*n-1)*U^(a+1/2) ≤ t^(n-2) :=
    (mul_le_of_le_one_right (Real.rpow_nonneg ht _)
      (Real.rpow_le_one hU.le hU1 (by linarith))).trans
      (second_unit_power ht ht1 (by linarith) (by linarith))
  have hwidth2 : t^(2*n) ≤ K^2*U^(a+2) := by
    have hh := pow_le_pow_left₀ (Real.rpow_nonneg ht n) hwidth 2
    have het : (t^n)^2 = t^(2*n) := by
      rw [← Real.rpow_natCast,← Real.rpow_mul ht]; congr 1; ring
    have heU : (U^((a+2)/2))^2 = U^(a+2) := by
      rw [← Real.rpow_natCast,← Real.rpow_mul hU.le]; congr 1; ring
    simpa only [mul_pow,het,heU] using hh
  have h4 : t^(3*n-2)*U^(-(1 : ℝ)) ≤ K^2*t^(n-2) := by
    have het : t^(3*n-2) = t^(n-2)*t^(2*n) := by
      rw [← Real.rpow_add' ht (by linarith : n-2+2*n ≠ 0)]; congr 1; ring
    calc
      _ = t^(n-2)*t^(2*n)*U^(-(1 : ℝ)) := by rw [het]
      _ ≤ t^(n-2)*(K^2*U^(a+2))*U^(-(1 : ℝ)) := by gcongr
      _ = K^2*t^(n-2)*U^(a+1) := by
        rw [show t^(n-2)*(K^2*U^(a+2))*U^(-(1 : ℝ)) =
          K^2*t^(n-2)*(U^(a+2)*U^(-(1 : ℝ))) by ring,← Real.rpow_add hU]
        congr 2; ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity)
        (Real.rpow_le_one hU.le hU1 (by linarith))
  rw [hexp]
  have hrest : 0 ≤ (2+K^2)*U^(2*a+5/2)+t^(n-2) := by positivity
  nlinarith only [h2,h3,h4,hrest]

end CriticalCollapse.RiiEps

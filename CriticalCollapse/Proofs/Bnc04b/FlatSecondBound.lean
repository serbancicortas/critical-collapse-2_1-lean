module

public import Mathlib

@[expose] public section

namespace CriticalCollapse.Bnc04b

open Set Real

/-- Cubic and quintic lower Taylor terms for arcsin, used to bound the
second flat loop factor in without numerical quadrature. -/
noncomputable def arcsinLower (s : ℝ) : ℝ := s+s^3/6+3*s^5/40

/-- Graph node BNC09-04: a rigorous lower Taylor bound
for arcsin on [0,1], proved from the derivative rather than a numerical oracle. -/
theorem bnc0904_arcsin_lower {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    arcsinLower s ≤ arcsin s := by
  have hd (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (fun x => arcsin x-arcsinLower x)
        (1/sqrt (1-x^2)-(1+x^2/2+3*x^4/8)) x := by
    have hp : HasDerivAt arcsinLower (1+x^2/2+3*x^4/8) x := by
      have hraw := ((hasDerivAt_id x).fun_add ((hasDerivAt_pow 3 x).div_const 6)).fun_add
        (((hasDerivAt_pow 5 x).const_mul 3).div_const 40)
      have hfun : (fun i : ℝ => id i+i^3/6+3*i^5/40) = arcsinLower := by
        funext t
        rfl
      change HasDerivAt (fun i : ℝ => id i+i^3/6+3*i^5/40) _ x at hraw
      rw [hfun] at hraw
      convert hraw using 1
      ring
    exact (hasDerivAt_arcsin (by linarith [hx.1]) (by linarith [hx.2])).sub hp
  have hb (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      0 ≤ 1/sqrt (1-x^2)-(1+x^2/2+3*x^4/8) := by
    have hpos : 0 < 1-x^2 := by nlinarith [hx.1,hx.2]
    have hsq := sq_sqrt hpos.le
    have hroot := sqrt_pos.mpr hpos
    have hcert : (1-x^2)*(1+x^2/2+3*x^4/8)^2 ≤ 1 := by
      have he : 1-(1-x^2)*(1+x^2/2+3*x^4/8)^2 =
          (5/8 : ℝ)*x^6+(15/64 : ℝ)*x^8+(9/64 : ℝ)*x^10 := by ring
      have hn : 0 ≤ (5/8 : ℝ)*x^6+(15/64 : ℝ)*x^8+(9/64 : ℝ)*x^10 := by positivity
      linarith
    have hsquare : (sqrt (1-x^2)*(1+x^2/2+3*x^4/8))^2 ≤ (1 : ℝ)^2 := by
      rw [mul_pow,hsq]
      simpa only [one_pow] using hcert
    have hm := le_of_sq_le_sq hsquare (by norm_num)
    have hh : 1+x^2/2+3*x^4/8 ≤ 1/sqrt (1-x^2) :=
      (le_div_iff₀ hroot).mpr (by nlinarith only [hm])
    linarith
  have hm : MonotoneOn (fun x => arcsin x-arcsinLower x) (Icc (0 : ℝ) 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x =>
      1/sqrt (1-x^2)-(1+x^2/2+3*x^4/8)) (convex_Icc 0 1)
    · apply continuous_arcsin.continuousOn.sub
      unfold arcsinLower
      fun_prop
    · intro x hx
      exact (hd x (by simpa only [interior_Icc] using hx)).hasDerivWithinAt
    · intro x hx
      exact hb x (by simpa only [interior_Icc] using hx)
  have h := hm (show (0 : ℝ) ∈ Icc 0 1 by norm_num) ⟨hs,hs1⟩ hs
  norm_num [arcsinLower] at h
  dsimp only [arcsinLower]
  linarith

/-- Graph node BNC09-04: complementary angle identity
for the positive-quadrant normalization of the two-step kernel. -/
theorem bnc0904_arcsin_complement {s z : ℝ} (hs : 0 ≤ s) (hz : 0 ≤ z)
    (hc : s^2+z^2=1) : arcsin z = Real.pi/2-arcsin s := by
  have hs1 : s ≤ 1 := by nlinarith [sq_nonneg z]
  have he : z = sqrt (1-s^2) := by
    apply (sq_eq_sq₀ hz (sqrt_nonneg _)).mp
    rw [sq_sqrt (by nlinarith [sq_nonneg z])]
    linarith
  have ha : arccos z = arcsin s := by
    apply arccos_eq_of_eq_cos (arcsin_nonneg.mpr hs)
    · linarith [arcsin_le_pi_div_two s,pi_pos]
    · rw [cos_arcsin]; exact he
  rw [arcsin_eq_pi_div_two_sub_arccos,ha]

/-- Graph node BNC09-04: the elementary tangent upper
bound for arcsin, used on the remaining short interval near s=1. -/
theorem bnc0904_arcsin_upper_tangent {s z : ℝ} (hs : 0 < s) (hz : 0 ≤ z)
    (hc : s^2+z^2=1) : arcsin z ≤ z/s := by
  have hz1 : z < 1 := by nlinarith [sq_nonneg s]
  have he : sqrt (1-z^2) = s := by
    rw [show 1-z^2=s^2 by linarith,sqrt_sq hs.le]
  have h := le_tan (arcsin_nonneg.mpr hz) (arcsin_lt_pi_div_two.mpr hz1)
  simpa only [tan_arcsin,he] using h

/-- Positive coefficient in the normalized second flat loop expression,
obtained by s^2+z^2=1,. -/
noncomputable def flatSecondCoeff (s : ℝ) : ℝ := 1+(9/8)*s^2-(1/4)*s^4

/-- Polynomial remainder after the rigorous arcsin and pi bounds in the
second flat loop estimate,. -/
noncomputable def flatSecondRemainder (s : ℝ) : ℝ :=
  151/250+((15/16)*(3927/1250)-1)*s-(15/8)*s*arcsinLower s

/-- Squared exact certificate for the second flat loop factor,. -/
noncomputable def flatSecondPolynomial (s : ℝ) : ℝ :=
  (1-s^2)*(flatSecondCoeff s)^2-(flatSecondRemainder s)^2

/-- Graph node BNC09-04: exact rational certificate
for the second flat loop factor on [0,2/5]. -/
theorem bnc0904_flatSecond_certificate0 {s : ℝ} (ha : 0 ≤ s) (hb : s ≤ (2/5 : ℝ)) :
    0 ≤ flatSecondPolynomial s := by
  have hleft : 0 ≤ s-0 := sub_nonneg.mpr ha
  have hright : 0 ≤ (2/5 : ℝ)-s := sub_nonneg.mpr hb
  have heq : flatSecondPolynomial s = (620296875/16384 : ℝ)*((2/5 : ℝ)-s)^12 +
      (26102590625/65536 : ℝ)*(s-0)^1*((2/5 : ℝ)-s)^11 +
      (1971231974375/1048576 : ℝ)*(s-0)^2*((2/5 : ℝ)-s)^10 +
      (2752499371875/524288 : ℝ)*(s-0)^3*((2/5 : ℝ)-s)^9 +
      (10091988096875/1048576 : ℝ)*(s-0)^4*((2/5 : ℝ)-s)^8 +
      (1590561815625/131072 : ℝ)*(s-0)^5*((2/5 : ℝ)-s)^7 +
      (5612426103375/524288 : ℝ)*(s-0)^6*((2/5 : ℝ)-s)^6 +
      (1724497898425/262144 : ℝ)*(s-0)^7*((2/5 : ℝ)-s)^5 +
      (1438558527375/524288 : ℝ)*(s-0)^8*((2/5 : ℝ)-s)^4 +
      (96313083375/131072 : ℝ)*(s-0)^9*((2/5 : ℝ)-s)^3 +
      (119323513275/1048576 : ℝ)*(s-0)^10*((2/5 : ℝ)-s)^2 +
      (4431358275/524288 : ℝ)*(s-0)^11*((2/5 : ℝ)-s)^1 +
      (281829239/1048576 : ℝ)*(s-0)^12 := by
    dsimp only [flatSecondPolynomial,flatSecondCoeff,flatSecondRemainder,arcsinLower]
    ring
  rw [heq]
  positivity

/-- Graph node BNC09-04: exact rational certificate
for the second flat loop factor on [2/5,1/2]. -/
theorem bnc0904_flatSecond_certificate1 {s : ℝ} (ha : (2/5 : ℝ) ≤ s) (hb : s ≤ (1/2 : ℝ)) :
    0 ≤ flatSecondPolynomial s := by
  have hleft : 0 ≤ s-(2/5 : ℝ) := sub_nonneg.mpr ha
  have hright : 0 ≤ (1/2 : ℝ)-s := sub_nonneg.mpr hb
  have heq : flatSecondPolynomial s = 4509267824*((1/2 : ℝ)-s)^12 +
      32188151160*(s-(2/5 : ℝ))^1*((1/2 : ℝ)-s)^11 +
      96892347375*(s-(2/5 : ℝ))^2*((1/2 : ℝ)-s)^10 +
      189934953250*(s-(2/5 : ℝ))^3*((1/2 : ℝ)-s)^9 +
      427546965375*(s-(2/5 : ℝ))^4*((1/2 : ℝ)-s)^8 +
      1159019804825*(s-(2/5 : ℝ))^5*((1/2 : ℝ)-s)^7 +
      (19626619299875/8 : ℝ)*(s-(2/5 : ℝ))^6*((1/2 : ℝ)-s)^6 +
      (112277128558125/32 : ℝ)*(s-(2/5 : ℝ))^7*((1/2 : ℝ)-s)^5 +
      (107366694396875/32 : ℝ)*(s-(2/5 : ℝ))^8*((1/2 : ℝ)-s)^4 +
      (34100141728125/16 : ℝ)*(s-(2/5 : ℝ))^9*((1/2 : ℝ)-s)^3 +
      (55523395525625/64 : ℝ)*(s-(2/5 : ℝ))^10*((1/2 : ℝ)-s)^2 +
      (52637954128125/256 : ℝ)*(s-(2/5 : ℝ))^11*((1/2 : ℝ)-s)^1 +
      (88640696109375/4096 : ℝ)*(s-(2/5 : ℝ))^12 := by
    dsimp only [flatSecondPolynomial,flatSecondCoeff,flatSecondRemainder,arcsinLower]
    ring
  rw [heq]
  positivity

/-- Graph node BNC09-04: exact rational certificate
for the second flat loop factor on [1/2,3/5]. -/
theorem bnc0904_flatSecond_certificate2 {s : ℝ} (ha : (1/2 : ℝ) ≤ s) (hb : s ≤ (3/5 : ℝ)) :
    0 ≤ flatSecondPolynomial s := by
  have hleft : 0 ≤ s-(1/2 : ℝ) := sub_nonneg.mpr ha
  have hright : 0 ≤ (3/5 : ℝ)-s := sub_nonneg.mpr hb
  have heq : flatSecondPolynomial s = (88640696109375/4096 : ℝ)*((3/5 : ℝ)-s)^12 +
      (160646180071875/512 : ℝ)*(s-(1/2 : ℝ))^1*((3/5 : ℝ)-s)^11 +
      (1053260154176875/512 : ℝ)*(s-(1/2 : ℝ))^2*((3/5 : ℝ)-s)^10 +
      (1033198019121875/128 : ℝ)*(s-(1/2 : ℝ))^3*((3/5 : ℝ)-s)^9 +
      (5409982640940625/256 : ℝ)*(s-(1/2 : ℝ))^4*((3/5 : ℝ)-s)^8 +
      (1245787121485625/32 : ℝ)*(s-(1/2 : ℝ))^5*((3/5 : ℝ)-s)^7 +
      (103592051502625/2 : ℝ)*(s-(1/2 : ℝ))^6*((3/5 : ℝ)-s)^6 +
      (401525389038025/8 : ℝ)*(s-(1/2 : ℝ))^7*((3/5 : ℝ)-s)^5 +
      (562925956962125/16 : ℝ)*(s-(1/2 : ℝ))^8*((3/5 : ℝ)-s)^4 +
      17411188399250*(s-(1/2 : ℝ))^9*((3/5 : ℝ)-s)^3 +
      (11554999069875/2 : ℝ)*(s-(1/2 : ℝ))^10*((3/5 : ℝ)-s)^2 +
      1154792607340*(s-(1/2 : ℝ))^11*((3/5 : ℝ)-s)^1 +
      105191956479*(s-(1/2 : ℝ))^12 := by
    dsimp only [flatSecondPolynomial,flatSecondCoeff,flatSecondRemainder,arcsinLower]
    ring
  rw [heq]
  positivity

/-- Graph node BNC09-04: exact rational certificate
for the second flat loop factor on [3/5,4/5]. -/
theorem bnc0904_flatSecond_certificate3 {s : ℝ} (ha : (3/5 : ℝ) ≤ s) (hb : s ≤ (4/5 : ℝ)) :
    0 ≤ flatSecondPolynomial s := by
  have hleft : 0 ≤ s-(3/5 : ℝ) := sub_nonneg.mpr ha
  have hright : 0 ≤ (4/5 : ℝ)-s := sub_nonneg.mpr hb
  have heq : flatSecondPolynomial s = (105191956479/4096 : ℝ)*((4/5 : ℝ)-s)^12 +
      (369331304641/1024 : ℝ)*(s-(3/5 : ℝ))^1*((4/5 : ℝ)-s)^11 +
      (2344427050959/1024 : ℝ)*(s-(3/5 : ℝ))^2*((4/5 : ℝ)-s)^10 +
      (4450747152145/512 : ℝ)*(s-(3/5 : ℝ))^3*((4/5 : ℝ)-s)^9 +
      (22531968237245/1024 : ℝ)*(s-(3/5 : ℝ))^4*((4/5 : ℝ)-s)^8 +
      (40081360149731/1024 : ℝ)*(s-(3/5 : ℝ))^5*((4/5 : ℝ)-s)^7 +
      (25700946208063/512 : ℝ)*(s-(3/5 : ℝ))^6*((4/5 : ℝ)-s)^6 +
      (11974319289361/256 : ℝ)*(s-(3/5 : ℝ))^7*((4/5 : ℝ)-s)^5 +
      (32188253363995/1024 : ℝ)*(s-(3/5 : ℝ))^8*((4/5 : ℝ)-s)^4 +
      (7606161454355/512 : ℝ)*(s-(3/5 : ℝ))^9*((4/5 : ℝ)-s)^3 +
      (4797418494959/1024 : ℝ)*(s-(3/5 : ℝ))^10*((4/5 : ℝ)-s)^2 +
      (113228570973/128 : ℝ)*(s-(3/5 : ℝ))^11*((4/5 : ℝ)-s)^1 +
      (4834802511/64 : ℝ)*(s-(3/5 : ℝ))^12 := by
    dsimp only [flatSecondPolynomial,flatSecondCoeff,flatSecondRemainder,arcsinLower]
    ring
  rw [heq]
  positivity

/-- Graph node BNC09-04: global polynomial
certificate on the part of the second loop profile containing its maximum. -/
theorem bnc0904_flatSecond_polynomial {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 4/5) :
    0 ≤ flatSecondPolynomial s := by
  by_cases h0 : s ≤ 2/5
  · exact bnc0904_flatSecond_certificate0 hs h0
  · by_cases h1 : s ≤ 1/2
    · exact bnc0904_flatSecond_certificate1 (le_of_not_ge h0) h1
    · by_cases h2 : s ≤ 3/5
      · exact bnc0904_flatSecond_certificate2 (le_of_not_ge h1) h2
      · exact bnc0904_flatSecond_certificate3 (le_of_not_ge h2) hs1

/-- The normalized second flat two-step factor from.
Integrating its flat composition after z=sqrt(x/(x+y)), s=sqrt(y/(x+y))
gives this expression (the integral identification is a separate lemma). -/
noncomputable def flatSecondProfile (s z : ℝ) : ℝ :=
  1-s-z^5+(15/8)*s*arcsin z-(5/8)*z*s^2*(3+2*z^2)

/-- Graph node BNC09-04: a rigorous 0.396 upper bound
for the normalized second flat loop profile, replacing the quoted 0.395188
numerical quadrature by a polynomial certificate and elementary angle bounds. -/
theorem bnc0904_flatSecond_bound {s z : ℝ} (hs : 0 ≤ s) (hz : 0 ≤ z)
    (hc : s^2+z^2=1) : flatSecondProfile s z ≤ 396/1000 := by
  have hs1 : s ≤ 1 := by nlinarith [sq_nonneg z]
  have hzs : z^2=1-s^2 := by linarith
  have hC : 0 ≤ flatSecondCoeff s := by
    have hp := mul_nonneg (sq_nonneg s) (show 0 ≤ 1-s^2 by nlinarith [sq_nonneg z])
    dsimp only [flatSecondCoeff]
    nlinarith [sq_nonneg s]
  have hid : flatSecondProfile s z = 1-s+(15/8)*s*arcsin z-z*flatSecondCoeff s := by
    unfold flatSecondProfile flatSecondCoeff
    have he : z^5=z*(z^2)^2 := by ring
    rw [he,hzs]
    ring
  by_cases hsmall : s ≤ 4/5
  · have hangle : arcsin z ≤ 3927/2500-arcsinLower s := by
      rw [bnc0904_arcsin_complement hs hz hc]
      have hp := Real.pi_lt_d4
      have ht := bnc0904_arcsin_lower hs hs1
      linarith
    have hupper : flatSecondProfile s z ≤ 396/1000+flatSecondRemainder s-z*flatSecondCoeff s := by
      rw [hid]
      dsimp only [flatSecondRemainder]
      nlinarith [mul_le_mul_of_nonneg_left hangle (show 0 ≤ (15/8 : ℝ)*s by positivity)]
    have hp := bnc0904_flatSecond_polynomial hs hsmall
    have hsq : (flatSecondRemainder s)^2 ≤ (z*flatSecondCoeff s)^2 := by
      rw [mul_pow,hzs]
      exact sub_nonneg.mp hp
    have hrem := le_of_sq_le_sq hsq (mul_nonneg hz hC)
    linarith
  · have hslo : 4/5 ≤ s := le_of_not_ge hsmall
    have hspos : 0 < s := by linarith
    have hangle := bnc0904_arcsin_upper_tangent hspos hz hc
    have hs2 : (16/25 : ℝ) ≤ s^2 := by nlinarith
    have hzlo : z ≤ 3/5 := by nlinarith
    have hq0 : 0 ≤ (15/8 : ℝ)-flatSecondCoeff s := by
      have he : (15/8 : ℝ)-flatSecondCoeff s = (1-s^2)*(7/8-s^2/4) := by
        dsimp only [flatSecondCoeff]; ring
      rw [he]
      exact mul_nonneg (by nlinarith [sq_nonneg z]) (by nlinarith [sq_nonneg z])
    have hq : (15/8 : ℝ)-flatSecondCoeff s ≤ 1287/5000 := by
      have hprod := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ s^2-16/25 by linarith)
        (show (1/4 : ℝ)*(s^2+16/25)-9/8 ≤ 0 by nlinarith [sq_nonneg z])
      dsimp only [flatSecondCoeff]
      nlinarith only [hprod]
    have hupper : flatSecondProfile s z ≤ 1-s+z*((15/8 : ℝ)-flatSecondCoeff s) := by
      rw [hid]
      have he : (15/8 : ℝ)*s*(z/s) = (15/8 : ℝ)*z := by field_simp
      have h := mul_le_mul_of_nonneg_left hangle (show 0 ≤ (15/8 : ℝ)*s by positivity)
      rw [he] at h
      nlinarith only [h]
    have hmul := mul_le_mul hzlo hq hq0 (by norm_num : (0 : ℝ) ≤ 3/5)
    linarith

/-- Antiderivative after z=sqrt(x/(x+y)) in the second flat loop
composition of. The substitution gives integrand
2 z^6/(sqrt(1-z^2))^3. -/
noncomputable def flatSecondPrimitive (z : ℝ) : ℝ :=
  2*z^5/sqrt (1-z^2)-(15/4)*arcsin z+(5/4)*z*sqrt (1-z^2)*(3+2*z^2)

/-- Graph node BNC09-04: exact differentiation of the
normalized second-loop antiderivative; no numerical quadrature is used. -/
theorem bnc0904_flatSecond_primitive {z : ℝ} (hz : 0 ≤ z) (hz1 : z < 1) :
    HasDerivAt flatSecondPrimitive (2*z^6/(sqrt (1-z^2))^3) z := by
  let R := sqrt (1-z^2)
  have hp : 0 < 1-z^2 := by nlinarith
  have hr : 0 < R := sqrt_pos.mpr hp
  have hR2 : R^2=1-z^2 := sq_sqrt hp.le
  have hd : HasDerivAt (fun u => sqrt (1-u^2)) (-z/R) z := by
    convert ((hasDerivAt_pow 2 z).const_sub 1).sqrt hp.ne' using 1
    field_simp
    ring
  have hraw := ((((hasDerivAt_pow 5 z).const_mul 2).div hd hr.ne').fun_sub
    ((hasDerivAt_arcsin (by linarith) (by linarith)).const_mul (15/4))).fun_add
    ((((hasDerivAt_id z).const_mul (5/4)).fun_mul hd).fun_mul
      (((hasDerivAt_pow 2 z).const_mul 2).const_add 3))
  change HasDerivAt flatSecondPrimitive _ z at hraw
  convert hraw using 1
  dsimp only [id_eq,R]
  generalize hq : sqrt (1-z^2) = q
  have hqpos : 0 < q := by rw [← hq]; exact hr
  have hq2 : q^2=1-z^2 := by rw [← hq]; exact hR2
  have hq4 : q^4=(1-z^2)^2 := by
    calc q^4=(q^2)^2 := by ring
         _ = (1-z^2)^2 := by rw [hq2]
  field_simp [hqpos.ne']
  ring_nf
  rw [hq4,hq2]
  ring

/-- Graph node BNC09-04: integration of the exact
normalized flat-loop kernel yields the closed arcsin profile used in the
0.396 estimate. This handles 0<=z<1, i.e. positive y in the flat quadrant. -/
theorem bnc0904_flatSecond_integral {z : ℝ} (hz : 0 ≤ z) (hz1 : z < 1) :
    1-sqrt (1-z^2)-(sqrt (1-z^2)/2)*
      (∫ u in (0 : ℝ)..z, 2*u^6/(sqrt (1-u^2))^3) =
    1-sqrt (1-z^2)-z^5+(15/8)*sqrt (1-z^2)*arcsin z-
      (5/8)*z*(1-z^2)*(3+2*z^2) := by
  have hpos : ∀ u ∈ Icc (0 : ℝ) z, 0 < 1-u^2 := by
    intro u hu
    nlinarith [hu.1,hu.2]
  have hcont : ContinuousOn flatSecondPrimitive (Icc (0 : ℝ) z) := by
    intro u hu
    exact (bnc0904_flatSecond_primitive hu.1 (hu.2.trans_lt hz1)).continuousAt.continuousWithinAt
  have hsource : ContinuousOn (fun u => 2*u^6/(sqrt (1-u^2))^3) (Icc (0 : ℝ) z) := by
    apply ContinuousOn.div
    · fun_prop
    · exact ((continuousOn_const.sub (continuousOn_id.pow 2)).sqrt).pow 3
    · intro u hu
      exact pow_ne_zero 3 (sqrt_pos.mpr (hpos u hu)).ne'
  have hi : IntervalIntegrable (fun u => 2*u^6/(sqrt (1-u^2))^3)
      MeasureTheory.volume 0 z := hsource.intervalIntegrable_of_Icc hz
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hz hcont
    (fun u hu => bnc0904_flatSecond_primitive hu.1.le (hu.2.le.trans_lt hz1)) hi
  have h0 : flatSecondPrimitive 0 = 0 := by norm_num [flatSecondPrimitive]
  rw [h0,sub_zero] at hftc
  rw [hftc]
  unfold flatSecondPrimitive
  have hp := hpos z ⟨hz,le_rfl⟩
  have hr : 0 < sqrt (1-z^2) := sqrt_pos.mpr hp
  have hs := sq_sqrt hp.le
  field_simp
  ring_nf
  rw [hs]
  ring


/-- Graph node BNC09-04: the normalized second flat
integral itself is at most 0.396, with the profile identification and all
analytic inequalities proved in Lean. -/
theorem bnc0904_flatSecond_integral_bound {z : ℝ} (hz : 0 ≤ z) (hz1 : z < 1) :
    1-sqrt (1-z^2)-(sqrt (1-z^2)/2)*
      (∫ u in (0 : ℝ)..z, 2*u^6/(sqrt (1-u^2))^3) ≤ 396/1000 := by
  have hp : 0 ≤ 1-z^2 := by nlinarith
  have hc : (sqrt (1-z^2))^2+z^2=1 := by rw [sq_sqrt hp]; ring
  have hb := bnc0904_flatSecond_bound (sqrt_nonneg _) hz hc
  rw [bnc0904_flatSecond_integral hz hz1]
  simpa only [flatSecondProfile,sq_sqrt hp] using hb

/-- Graph node BNC09-04: normalization of the flat
aspect ratio t=x/y into the positive unit circle. -/
theorem bnc0904_flat_parameter_circle {t : ℝ} (ht : 0 ≤ t) :
    (sqrt t/sqrt (1+t))^2+(1/sqrt (1+t))^2=1 := by
  have hT := sq_sqrt ht
  have hR := sq_sqrt (show 0 ≤ 1+t by linarith)
  field_simp
  nlinarith only [hT,hR]

/-- Graph node BNC09-04: the flat substitution gives
an antiderivative of t^(5/2)/(1+t)^3 in the original aspect-ratio variable. -/
theorem bnc0904_flatSecond_parameter_derivative {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u => flatSecondPrimitive (sqrt u/sqrt (1+u)))
      (t^2*sqrt t/(1+t)^3) t := by
  let T := sqrt t
  let R := sqrt (1+t)
  let z := T/R
  have hT : 0 < T := sqrt_pos.mpr ht
  have hR : 0 < R := sqrt_pos.mpr (by linarith)
  have hT2 : T^2=t := sq_sqrt ht.le
  have hR2 : R^2=1+t := sq_sqrt (by linarith)
  have hT4 : T^4=t^2 := by
    calc T^4=(T^2)^2 := by ring
         _ = t^2 := by rw [hT2]
  have hR6 : R^6=(1+t)^3 := by
    calc R^6=(R^2)^3 := by ring
         _ = (1+t)^3 := by rw [hR2]
  have hz : 0 ≤ z := div_nonneg hT.le hR.le
  have hc : z^2+(1/R)^2=1 := bnc0904_flat_parameter_circle ht.le
  have hz1 : z < 1 := by
    have hpos : 0 < 1/R := one_div_pos.mpr hR
    nlinarith [sq_nonneg z]
  have hsqrt : sqrt (1-z^2)=1/R := by
    rw [show 1-z^2=(1/R)^2 by linarith,sqrt_sq (one_div_pos.mpr hR).le]
  have hdT : HasDerivAt sqrt (1/(2*T)) t := hasDerivAt_sqrt ht.ne'
  have hdR : HasDerivAt (fun u => sqrt (1+u)) (1/(2*R)) t :=
    ((hasDerivAt_id t).const_add 1).sqrt (by change 1+t ≠ 0; linarith)
  have hdz : HasDerivAt (fun u => sqrt u/sqrt (1+u)) (1/(2*T*R^3)) t := by
    convert hdT.div hdR hR.ne' using 1
    field_simp
    nlinarith only [hT2,hR2]
  have hraw := (bnc0904_flatSecond_primitive hz hz1).comp t hdz
  change HasDerivAt (fun u => flatSecondPrimitive (sqrt u/sqrt (1+u))) _ t at hraw
  convert hraw using 1
  rw [hsqrt]
  change t^2*T/(1+t)^3 = (2*(T/R)^6/(1/R)^3)*(1/(2*T*R^3))
  field_simp
  rw [hT4,hR6]

/-- Graph node BNC09-04: the primitive integral
identity in the original aspect-ratio variable, including its zero endpoint. -/
theorem bnc0904_flatSecond_parameter_integral {t : ℝ} (ht : 0 ≤ t) :
    (∫ u in (0 : ℝ)..t, u^2*sqrt u/(1+u)^3) =
      flatSecondPrimitive (sqrt t/sqrt (1+t)) := by
  let F := fun u => flatSecondPrimitive (sqrt u/sqrt (1+u))
  have hQ : ContinuousOn (fun u => sqrt u/sqrt (1+u)) (Icc (0 : ℝ) t) := by
    apply ContinuousOn.div
    · exact continuous_sqrt.continuousOn
    · exact (continuousOn_const.add continuousOn_id).sqrt
    · intro u hu
      exact (sqrt_pos.mpr (show 0 < 1+u by linarith [hu.1])).ne'
  have hF : ContinuousOn F (Icc (0 : ℝ) t) := by
    intro u hu
    let z := sqrt u/sqrt (1+u)
    have hz : 0 ≤ z := div_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
    have hc := bnc0904_flat_parameter_circle hu.1
    have hR : 0 < sqrt (1+u) := sqrt_pos.mpr (by linarith [hu.1])
    have hz1 : z < 1 := by
      have hp : 0 < 1/sqrt (1+u) := one_div_pos.mpr hR
      change z^2+(1/sqrt (1+u))^2=1 at hc
      nlinarith
    exact ContinuousAt.comp_continuousWithinAt
      (f := fun v : ℝ => sqrt v/sqrt (1+v)) (g := flatSecondPrimitive)
      (bnc0904_flatSecond_primitive hz hz1).continuousAt (hQ u hu)
  have hsource : ContinuousOn (fun u => u^2*sqrt u/(1+u)^3) (Icc (0 : ℝ) t) := by
    apply ContinuousOn.div
    · exact (continuousOn_id.pow 2).mul continuous_sqrt.continuousOn
    · exact (continuousOn_const.add continuousOn_id).pow 3
    · intro u hu
      exact pow_ne_zero 3 (show 1+u ≠ 0 by linarith [hu.1])
  have hi : IntervalIntegrable (fun u => u^2*sqrt u/(1+u)^3) MeasureTheory.volume 0 t :=
    hsource.intervalIntegrable_of_Icc ht
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hF
    (fun u hu => bnc0904_flatSecond_parameter_derivative hu.1) hi
  have h0 : F 0=0 := by dsimp only [F]; norm_num [flatSecondPrimitive]
  rw [h0,sub_zero] at hftc
  exact hftc

/-- Graph node BNC09-04: algebraic identification of
the primitive with the normalized two-step profile. -/
theorem bnc0904_flatSecond_primitive_profile {s z : ℝ} (hs : 0 < s) (_hz : 0 ≤ z)
    (hc : s^2+z^2=1) : 1-s-s/2*flatSecondPrimitive z = flatSecondProfile s z := by
  have hroot : sqrt (1-z^2)=s := by
    rw [show 1-z^2=s^2 by linarith,sqrt_sq hs.le]
  unfold flatSecondPrimitive flatSecondProfile
  rw [hroot]
  field_simp
  ring

/-- Graph node BNC09-04: the original-aspect-ratio
second flat loop integral is uniformly bounded by 0.396. This is a rigorous
replacement for the source's 0.395188 quadrature, at the upper-bound precision
used by the node contract. -/
theorem bnc0904_flatSecond_bound_t {t : ℝ} (ht : 0 ≤ t) :
    1-1/sqrt (1+t)-1/(2*sqrt (1+t))*
      (∫ u in (0 : ℝ)..t, u^2*sqrt u/(1+u)^3) ≤ 396/1000 := by
  let R := sqrt (1+t)
  let s := 1/R
  let z := sqrt t/R
  have hR : 0 < R := sqrt_pos.mpr (by linarith)
  have hs : 0 < s := one_div_pos.mpr hR
  have hz : 0 ≤ z := div_nonneg (sqrt_nonneg _) hR.le
  have hc : s^2+z^2=1 := by
    have h := bnc0904_flat_parameter_circle ht
    change z^2+s^2=1 at h
    linarith
  have he := bnc0904_flatSecond_primitive_profile hs hz hc
  have hb := bnc0904_flatSecond_bound hs.le hz hc
  rw [bnc0904_flatSecond_parameter_integral ht]
  change 1-s-1/(2*R)*flatSecondPrimitive z ≤ 396/1000
  have hf : 1/(2*R)=s/2 := by dsimp only [s]; field_simp
  rw [hf,he]
  exact hb

end CriticalCollapse.Bnc04b

module

public import Mathlib

@[expose] public section

namespace CriticalCollapse.Bnc04b

/-- After z=sqrt(t/(1+t)), w=1/sqrt(1+t), the flat loop factor g(t)
of is 1-w^5-(5/3)z^3+(2/3)z^5. The desired bound 0.367
is equivalent to w^5 being at least this polynomial remainder. -/
noncomputable def flatLoopRemainder (z : ℝ) : ℝ := 633/1000-(5/3)*z^3+(2/3)*z^5

/-- Squared polynomial certificate for the first flat loop factor,: w^2=1-z^2 gives w^10=(1-z^2)^5. -/
noncomputable def flatLoopPolynomial (z : ℝ) : ℝ := (1-z^2)^5-(flatLoopRemainder z)^2

/-- Graph node BNC09-04: exact polynomial
certificate on the rational subinterval [0,2/5]. -/
theorem bnc0904_flatLoop_certificate0 {z : ℝ} (ha : 0 ≤ z) (hb : z ≤ (2/5 : ℝ)) :
    0 ≤ flatLoopPolynomial z := by
  have hleft : 0 ≤ z-0 := sub_nonneg.mpr ha
  have hright : 0 ≤ (2/5 : ℝ)-z := sub_nonneg.mpr hb
  have heq : flatLoopPolynomial z = (374569375/65536 : ℝ)*((2/5 : ℝ)-z)^10 +
      (1872846875/32768 : ℝ)*(z-0)^1*((2/5 : ℝ)-z)^9 +
      (16355621875/65536 : ℝ)*(z-0)^2*((2/5 : ℝ)-z)^8 +
      (5129090625/8192 : ℝ)*(z-0)^3*((2/5 : ℝ)-z)^7 +
      (32705184375/32768 : ℝ)*(z-0)^4*((2/5 : ℝ)-z)^6 +
      (17279620225/16384 : ℝ)*(z-0)^5*((2/5 : ℝ)-z)^5 +
      (220292323375/294912 : ℝ)*(z-0)^6*((2/5 : ℝ)-z)^4 +
      (25782147625/73728 : ℝ)*(z-0)^7*((2/5 : ℝ)-z)^3 +
      (61026276875/589824 : ℝ)*(z-0)^8*((2/5 : ℝ)-z)^2 +
      (572278875/32768 : ℝ)*(z-0)^9*((2/5 : ℝ)-z)^1 +
      (83720223/65536 : ℝ)*(z-0)^10 := by
    dsimp only [flatLoopPolynomial,flatLoopRemainder]
    ring
  rw [heq]
  positivity

/-- Graph node BNC09-04: exact polynomial
certificate on the rational subinterval [2/5,3/5]. -/
theorem bnc0904_flatLoop_certificate1 {z : ℝ} (ha : (2/5 : ℝ) ≤ z) (hb : z ≤ (3/5 : ℝ)) :
    0 ≤ flatLoopPolynomial z := by
  have hleft : 0 ≤ z-(2/5 : ℝ) := sub_nonneg.mpr ha
  have hright : 0 ≤ (3/5 : ℝ)-z := sub_nonneg.mpr hb
  have heq : flatLoopPolynomial z = (83720223/64 : ℝ)*((3/5 : ℝ)-z)^10 +
      (341762235/32 : ℝ)*(z-(2/5 : ℝ))^1*((3/5 : ℝ)-z)^9 +
      (22014739115/576 : ℝ)*(z-(2/5 : ℝ))^2*((3/5 : ℝ)-z)^8 +
      (5658199495/72 : ℝ)*(z-(2/5 : ℝ))^3*((3/5 : ℝ)-z)^7 +
      (29431930135/288 : ℝ)*(z-(2/5 : ℝ))^4*((3/5 : ℝ)-z)^6 +
      (1393747701/16 : ℝ)*(z-(2/5 : ℝ))^5*((3/5 : ℝ)-z)^5 +
      (1559476815/32 : ℝ)*(z-(2/5 : ℝ))^6*((3/5 : ℝ)-z)^4 +
      (139084755/8 : ℝ)*(z-(2/5 : ℝ))^7*((3/5 : ℝ)-z)^3 +
      (236676835/64 : ℝ)*(z-(2/5 : ℝ))^8*((3/5 : ℝ)-z)^2 +
      (13158035/32 : ℝ)*(z-(2/5 : ℝ))^9*((3/5 : ℝ)-z)^1 +
      (1158223/64 : ℝ)*(z-(2/5 : ℝ))^10 := by
    dsimp only [flatLoopPolynomial,flatLoopRemainder]
    ring
  rw [heq]
  positivity

/-- Graph node BNC09-04: exact polynomial
certificate on the rational subinterval [3/5,5/8]. -/
theorem bnc0904_flatLoop_certificate2 {z : ℝ} (ha : (3/5 : ℝ) ≤ z) (hb : z ≤ (5/8 : ℝ)) :
    0 ≤ flatLoopPolynomial z := by
  have hleft : 0 ≤ z-(3/5 : ℝ) := sub_nonneg.mpr ha
  have hright : 0 ≤ (5/8 : ℝ)-z := sub_nonneg.mpr hb
  have heq : flatLoopPolynomial z = 19431757447168*((5/8 : ℝ)-z)^10 +
      163418472448000*(z-(3/5 : ℝ))^1*((5/8 : ℝ)-z)^9 +
      609956134912000*(z-(3/5 : ℝ))^2*((5/8 : ℝ)-z)^8 +
      1327488761856000*(z-(3/5 : ℝ))^3*((5/8 : ℝ)-z)^7 +
      1860090544128000*(z-(3/5 : ℝ))^4*((5/8 : ℝ)-z)^6 +
      1746899419545600*(z-(3/5 : ℝ))^5*((5/8 : ℝ)-z)^5 +
      (9975372070400000/9 : ℝ)*(z-(3/5 : ℝ))^6*((5/8 : ℝ)-z)^4 +
      (4197703347200000/9 : ℝ)*(z-(3/5 : ℝ))^7*((5/8 : ℝ)-z)^3 +
      (1113755220800000/9 : ℝ)*(z-(3/5 : ℝ))^8*((5/8 : ℝ)-z)^2 +
      18590644850000*(z-(3/5 : ℝ))^9*((5/8 : ℝ)-z)^1 +
      1205090656875*(z-(3/5 : ℝ))^10 := by
    dsimp only [flatLoopPolynomial,flatLoopRemainder]
    ring
  rw [heq]
  positivity

/-- Graph node BNC09-04: exact polynomial
certificate on the rational subinterval [5/8,51/80]. -/
theorem bnc0904_flatLoop_certificate3 {z : ℝ} (ha : (5/8 : ℝ) ≤ z) (hb : z ≤ (51/80 : ℝ)) :
    0 ≤ flatLoopPolynomial z := by
  have hleft : 0 ≤ z-(5/8 : ℝ) := sub_nonneg.mpr ha
  have hright : 0 ≤ (51/80 : ℝ)-z := sub_nonneg.mpr hb
  have heq : flatLoopPolynomial z = 1234012832640000*((51/80 : ℝ)-z)^10 +
      8991782326400000*(z-(5/8 : ℝ))^1*((51/80 : ℝ)-z)^9 +
      (253128695439200000/9 : ℝ)*(z-(5/8 : ℝ))^2*((51/80 : ℝ)-z)^8 +
      (443205775856000000/9 : ℝ)*(z-(5/8 : ℝ))^3*((51/80 : ℝ)-z)^7 +
      (480320217830000000/9 : ℝ)*(z-(5/8 : ℝ))^4*((51/80 : ℝ)-z)^6 +
      39096372792060800*(z-(5/8 : ℝ))^5*((51/80 : ℝ)-z)^5 +
      23569321578204000*(z-(5/8 : ℝ))^6*((51/80 : ℝ)-z)^4 +
      14908621358808000*(z-(5/8 : ℝ))^7*((51/80 : ℝ)-z)^3 +
      8548865834669500*(z-(5/8 : ℝ))^8*((51/80 : ℝ)-z)^2 +
      3082537278848500*(z-(5/8 : ℝ))^9*((51/80 : ℝ)-z)^1 +
      477876020248243*(z-(5/8 : ℝ))^10 := by
    dsimp only [flatLoopPolynomial,flatLoopRemainder]
    ring
  rw [heq]
  positivity

/-- Graph node BNC09-04: exact polynomial
certificate on the rational subinterval [51/80,13/20]. -/
theorem bnc0904_flatLoop_certificate4 {z : ℝ} (ha : (51/80 : ℝ) ≤ z) (hb : z ≤ (13/20 : ℝ)) :
    0 ≤ flatLoopPolynomial z := by
  have hleft : 0 ≤ z-(51/80 : ℝ) := sub_nonneg.mpr ha
  have hright : 0 ≤ (13/20 : ℝ)-z := sub_nonneg.mpr hb
  have heq : flatLoopPolynomial z = 477876020248243*((13/20 : ℝ)-z)^10 +
      6474983126116360*(z-(51/80 : ℝ))^1*((13/20 : ℝ)-z)^9 +
      39080878460080240*(z-(51/80 : ℝ))^2*((13/20 : ℝ)-z)^8 +
      136748843280033280*(z-(51/80 : ℝ))^3*((13/20 : ℝ)-z)^7 +
      306519972685780480*(z-(51/80 : ℝ))^4*((13/20 : ℝ)-z)^6 +
      460500259061706752*(z-(51/80 : ℝ))^5*((13/20 : ℝ)-z)^5 +
      (4236692742420193280/9 : ℝ)*(z-(51/80 : ℝ))^6*((13/20 : ℝ)-z)^4 +
      (2917238706724536320/9 : ℝ)*(z-(51/80 : ℝ))^7*((13/20 : ℝ)-z)^3 +
      (1297891421271818240/9 : ℝ)*(z-(51/80 : ℝ))^8*((13/20 : ℝ)-z)^2 +
      (112528630132244480/3 : ℝ)*(z-(51/80 : ℝ))^9*((13/20 : ℝ)-z)^1 +
      4338739793887232*(z-(51/80 : ℝ))^10 := by
    dsimp only [flatLoopPolynomial,flatLoopRemainder]
    ring
  rw [heq]
  positivity

/-- Graph node BNC09-04: exact polynomial
certificate on the rational subinterval [13/20,7/10]. -/
theorem bnc0904_flatLoop_certificate5 {z : ℝ} (ha : (13/20 : ℝ) ≤ z) (hb : z ≤ (7/10 : ℝ)) :
    0 ≤ flatLoopPolynomial z := by
  have hleft : 0 ≤ z-(13/20 : ℝ) := sub_nonneg.mpr ha
  have hright : 0 ≤ (7/10 : ℝ)-z := sub_nonneg.mpr hb
  have heq : flatLoopPolynomial z = 4137744707*((7/10 : ℝ)-z)^10 +
      (191399048380/3 : ℝ)*(z-(13/20 : ℝ))^1*((7/10 : ℝ)-z)^9 +
      (3748457796140/9 : ℝ)*(z-(13/20 : ℝ))^2*((7/10 : ℝ)-z)^8 +
      1522477375680*(z-(13/20 : ℝ))^3*((7/10 : ℝ)-z)^7 +
      (10455939644960/3 : ℝ)*(z-(13/20 : ℝ))^4*((7/10 : ℝ)-z)^6 +
      (47408413866368/9 : ℝ)*(z-(13/20 : ℝ))^5*((7/10 : ℝ)-z)^5 +
      (16080547456640/3 : ℝ)*(z-(13/20 : ℝ))^6*((7/10 : ℝ)-z)^4 +
      3645364014080*(z-(13/20 : ℝ))^7*((7/10 : ℝ)-z)^3 +
      (14328545058560/9 : ℝ)*(z-(13/20 : ℝ))^8*((7/10 : ℝ)-z)^2 +
      (1213295303680/3 : ℝ)*(z-(13/20 : ℝ))^9*((7/10 : ℝ)-z)^1 +
      45485063168*(z-(13/20 : ℝ))^10 := by
    dsimp only [flatLoopPolynomial,flatLoopRemainder]
    ring
  rw [heq]
  positivity

/-- Graph node BNC09-04: exact polynomial
certificate on the rational subinterval [7/10,4/5]. -/
theorem bnc0904_flatLoop_certificate6 {z : ℝ} (ha : (7/10 : ℝ) ≤ z) (hb : z ≤ (4/5 : ℝ)) :
    0 ≤ flatLoopPolynomial z := by
  have hleft : 0 ≤ z-(7/10 : ℝ) := sub_nonneg.mpr ha
  have hright : 0 ≤ (4/5 : ℝ)-z := sub_nonneg.mpr hb
  have heq : flatLoopPolynomial z = 44419007*((4/5 : ℝ)-z)^10 +
      (1627993240/3 : ℝ)*(z-(7/10 : ℝ))^1*((4/5 : ℝ)-z)^9 +
      (25931051060/9 : ℝ)*(z-(7/10 : ℝ))^2*((4/5 : ℝ)-z)^8 +
      (26293127680/3 : ℝ)*(z-(7/10 : ℝ))^3*((4/5 : ℝ)-z)^7 +
      (50792687360/3 : ℝ)*(z-(7/10 : ℝ))^4*((4/5 : ℝ)-z)^6 +
      (195321783824/9 : ℝ)*(z-(7/10 : ℝ))^5*((4/5 : ℝ)-z)^5 +
      18663728320*(z-(7/10 : ℝ))^6*((4/5 : ℝ)-z)^4 +
      10590681760*(z-(7/10 : ℝ))^7*((4/5 : ℝ)-z)^3 +
      (33885149360/9 : ℝ)*(z-(7/10 : ℝ))^8*((4/5 : ℝ)-z)^2 +
      (2236727840/3 : ℝ)*(z-(7/10 : ℝ))^9*((4/5 : ℝ)-z)^1 +
      60430832*(z-(7/10 : ℝ))^10 := by
    dsimp only [flatLoopPolynomial,flatLoopRemainder]
    ring
  rw [heq]
  positivity

/-- Graph node BNC09-04: exact polynomial
certificate on the rational subinterval [4/5,1]. -/
theorem bnc0904_flatLoop_negativeRemainder0 {z : ℝ} (ha : (4/5 : ℝ) ≤ z) (hb : z ≤ 1) :
    0 ≤ -flatLoopRemainder z := by
  have hleft : 0 ≤ z-(4/5 : ℝ) := sub_nonneg.mpr ha
  have hright : 0 ≤ 1-z := sub_nonneg.mpr hb
  have heq : -flatLoopRemainder z = (47/8 : ℝ)*(1-z)^5 +
      (28225/24 : ℝ)*(z-(4/5 : ℝ))^1*(1-z)^4 +
      (18875/4 : ℝ)*(z-(4/5 : ℝ))^2*(1-z)^3 +
      (28375/4 : ℝ)*(z-(4/5 : ℝ))^3*(1-z)^2 +
      (112625/24 : ℝ)*(z-(4/5 : ℝ))^4*(1-z)^1 +
      (9175/8 : ℝ)*(z-(4/5 : ℝ))^5 := by
    dsimp only [flatLoopPolynomial,flatLoopRemainder]
    ring
  rw [heq]
  positivity

/-- Graph node BNC09-04: the exact polynomial certificate
is nonnegative on the entire interval where the remainder can be positive. -/
theorem bnc0904_flatLoop_polynomial {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 4/5) :
    0 ≤ flatLoopPolynomial z := by
  by_cases h0 : z ≤ (2/5 : ℝ)
  · exact bnc0904_flatLoop_certificate0 hz h0
  · by_cases h1 : z ≤ (3/5 : ℝ)
    · exact bnc0904_flatLoop_certificate1 (le_of_not_ge h0) h1
    · by_cases h2 : z ≤ (5/8 : ℝ)
      · exact bnc0904_flatLoop_certificate2 (le_of_not_ge h1) h2
      · by_cases h3 : z ≤ (51/80 : ℝ)
        · exact bnc0904_flatLoop_certificate3 (le_of_not_ge h2) h3
        · by_cases h4 : z ≤ (13/20 : ℝ)
          · exact bnc0904_flatLoop_certificate4 (le_of_not_ge h3) h4
          · by_cases h5 : z ≤ (7/10 : ℝ)
            · exact bnc0904_flatLoop_certificate5 (le_of_not_ge h4) h5
            · exact bnc0904_flatLoop_certificate6 (le_of_not_ge h5) hz1

/-- Graph node BNC09-04: a rigorous 0.367 upper bound
for the normalized first flat two-step factor. The circle relation is exactly
the substitution z=sqrt(t/(1+t)), w=1/sqrt(1+t), t>=0. -/
theorem bnc0904_flatLoop_bound {z w : ℝ} (hz : 0 ≤ z) (hw : 0 ≤ w)
    (hcircle : z^2+w^2=1) :
    1-w^5-(5/3)*z^3+(2/3)*z^5 ≤ 367/1000 := by
  have hz1 : z ≤ 1 := by nlinarith [sq_nonneg w]
  have hw5 : 0 ≤ w^5 := pow_nonneg hw _
  have hrem : flatLoopRemainder z ≤ w^5 := by
    by_cases h : z ≤ 4/5
    · have hp := bnc0904_flatLoop_polynomial hz h
      have hw10 : w^10=(1-z^2)^5 := by
        calc w^10 = (w^2)^5 := by ring
             _ = (1-z^2)^5 := by rw [show w^2=1-z^2 by linarith]
      have hsq : (flatLoopRemainder z)^2 ≤ (w^5)^2 := by
        dsimp only [flatLoopPolynomial] at hp
        nlinarith only [hp,hw10]
      exact le_of_sq_le_sq hsq hw5
    · have hn := bnc0904_flatLoop_negativeRemainder0 (le_of_not_ge h) hz1
      linarith
  dsimp only [flatLoopRemainder] at hrem
  linarith

/-- Graph node BNC09-04: the first flat profile g(t),
written with radicals (t^(3/2)=t sqrt t and t^(5/2)=t^2 sqrt t), is at
most 0.367 for every t>=0. -/
theorem bnc0904_flatLoop_bound_t {t : ℝ} (ht : 0 ≤ t) :
    1-(1+(5/3)*t*Real.sqrt t+t^2*Real.sqrt t)/
      ((1+t)^2*Real.sqrt (1+t)) ≤ 367/1000 := by
  let R := Real.sqrt (1+t)
  let T := Real.sqrt t
  have hR : 0 < R := Real.sqrt_pos.mpr (by linarith)
  have hR2 : R^2=1+t := Real.sq_sqrt (by linarith)
  have hT2 : T^2=t := Real.sq_sqrt ht
  have hc : (T/R)^2+(1/R)^2=1 := by
    field_simp
    nlinarith only [hR2,hT2]
  have hb := bnc0904_flatLoop_bound (div_nonneg (Real.sqrt_nonneg _) hR.le)
    (div_nonneg (by norm_num : (0 : ℝ) ≤ 1) hR.le) hc
  have hT3 : T^3=t*T := by
    calc T^3=T^2*T := by ring
         _ = t*T := by rw [hT2]
  have hT5 : T^5=t^2*T := by
    calc T^5=(T^2)^2*T := by ring
         _ = t^2*T := by rw [hT2]
  have hR4 : R^4=(1+t)^2 := by
    calc R^4=(R^2)^2 := by ring
         _ = (1+t)^2 := by rw [hR2]
  have hR5 : R^5=(1+t)^2*R := by
    calc R^5=(R^2)^2*R := by ring
         _ = (1+t)^2*R := by rw [hR2]
  have heq : 1-(1/R)^5-(5/3)*(T/R)^3+(2/3)*(T/R)^5 =
      1-(1+(5/3)*t*T+t^2*T)/((1+t)^2*R) := by
    field_simp
    rw [hT3,hT5,hR5,hR4,hR2]
    ring
  change 1-(1/R)^5-(5/3)*(T/R)^3+(2/3)*(T/R)^5 ≤ 367/1000 at hb
  rw [heq] at hb
  exact hb

/-- Graph node BNC09-04: primitive of the
first flat composed kernel after its inner integration and x=1 scaling. -/
theorem bnc0904_flatLoop_primitive {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u => (2/5 : ℝ)*(1+u)^2*Real.sqrt (1+u)-
      (2/3 : ℝ)*u*Real.sqrt u-(2/5 : ℝ)*u^2*Real.sqrt u)
      ((1+t)*(Real.sqrt (1+t)-Real.sqrt t)) t := by
  have hT : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hR : Real.sqrt (1+t) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hdT := Real.hasDerivAt_sqrt ht.ne'
  have hdR : HasDerivAt (fun u => Real.sqrt (1+u)) (1/(2*Real.sqrt (1+t))) t :=
    ((hasDerivAt_id t).const_add 1).sqrt (by change 1+t ≠ 0; linarith)
  have hdA := ((((hasDerivAt_id t).const_add 1).pow 2).const_mul (2/5 : ℝ)).mul hdR
  have hdB := ((hasDerivAt_id t).const_mul (2/3 : ℝ)).mul hdT
  have hdC := (((hasDerivAt_id t).pow 2).const_mul (2/5 : ℝ)).mul hdT
  convert (hdA.sub hdB).sub hdC using 1
  · rfl
  · simp only [id_eq,Pi.pow_apply]
    norm_num only [Nat.cast_ofNat,Nat.reduceSub,pow_one,one_mul,mul_one]
    field_simp [hT,hR]
    ring_nf
    simp only [Real.sq_sqrt ht.le,Real.sq_sqrt (show 0 ≤ 1+t by linarith)]
    ring

/-- Graph node BNC09-04: the first flat composed
kernel integral equals the explicit source profile g(t). The formula includes
t=0 and uses endpoint FTC, without a numerical integration oracle. -/
theorem bnc0904_flatLoop_integral {t : ℝ} (ht : 0 ≤ t) :
    (5/(2*(1+t)^2*Real.sqrt (1+t))) *
      (∫ u in (0 : ℝ)..t, (1+u)*(Real.sqrt (1+u)-Real.sqrt u)) =
      1-(1+(5/3)*t*Real.sqrt t+t^2*Real.sqrt t)/
        ((1+t)^2*Real.sqrt (1+t)) := by
  let F : ℝ → ℝ := fun u => (2/5 : ℝ)*(1+u)^2*Real.sqrt (1+u)-
      (2/3 : ℝ)*u*Real.sqrt u-(2/5 : ℝ)*u^2*Real.sqrt u
  have hc : ContinuousOn F (Set.Icc 0 t) := by dsimp only [F]; fun_prop
  have hd : ∀ u ∈ Set.Ioo 0 t, HasDerivAt F
      ((1+u)*(Real.sqrt (1+u)-Real.sqrt u)) u :=
    fun u hu => bnc0904_flatLoop_primitive hu.1
  have hi : IntervalIntegrable (fun u => (1+u)*(Real.sqrt (1+u)-Real.sqrt u))
      MeasureTheory.volume 0 t := by
    have hcG : ContinuousOn (fun u : ℝ => (1+u)*(Real.sqrt (1+u)-Real.sqrt u)) (Set.Icc 0 t) := by fun_prop
    exact hcG.intervalIntegrable_of_Icc ht
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hc hd hi
  rw [he]
  dsimp only [F]
  have hR : Real.sqrt (1+t) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have ht1 : 1+t ≠ 0 := by linarith
  simp only [add_zero,one_pow,Real.sqrt_one,Real.sqrt_zero,mul_zero,sub_zero]
  field_simp
  ring

/-- Graph node BNC09-04: rigorous 0.367 bound
for the integrated first flat composed kernel in its aspect-ratio variable. -/
theorem bnc0904_flatLoop_integral_bound {t : ℝ} (ht : 0 ≤ t) :
    (5/(2*(1+t)^2*Real.sqrt (1+t))) *
      (∫ u in (0 : ℝ)..t, (1+u)*(Real.sqrt (1+u)-Real.sqrt u)) ≤ 367/1000 := by
  rw [bnc0904_flatLoop_integral ht]
  exact bnc0904_flatLoop_bound_t ht

/-- Graph node BNC09-04: exact inner integral
of the first normalized flat composed kernel, including its integrable
square-root singularity when the outer variable is zero. -/
theorem bnc0904_flatLoop_inner_integral {u : ℝ} (hu : 0 ≤ u) :
    (∫ s in (0 : ℝ)..1, (1+u)/Real.sqrt (s+u)) =
      2*(1+u)*(Real.sqrt (1+u)-Real.sqrt u) := by
  have hc : ContinuousOn (fun s : ℝ => 2*Real.sqrt (s+u)) (Set.Icc 0 1) := by fun_prop
  have hd : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun s => 2*Real.sqrt (s+u))
      (1/Real.sqrt (s+u)) s := by
    intro s hs
    have hsu : 0 < s+u := by linarith [hs.1]
    have hsn : Real.sqrt (s+u) ≠ 0 := (Real.sqrt_pos.mpr hsu).ne'
    convert (((hasDerivAt_id s).add_const u).sqrt
      (by change s+u ≠ 0; exact hsu.ne')).const_mul 2 using 1
    · rfl
    · simp only [id_eq]
      field_simp [hsn]
  have hi : IntervalIntegrable (fun s => 1/Real.sqrt (s+u)) MeasureTheory.volume 0 1 := by
    apply intervalIntegral.intervalIntegrable_deriv_of_nonneg
    · simpa only [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hc
    · simpa only [min_eq_left (by norm_num : (0 : ℝ) ≤ 1),
        max_eq_right (by norm_num : (0 : ℝ) ≤ 1)] using hd
    · intro s hs
      positivity
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (by norm_num : (0 : ℝ) ≤ 1) hc hd hi
  have hf : (fun s : ℝ => (1+u)/Real.sqrt (s+u)) =
      fun s => (1+u)*(1/Real.sqrt (s+u)) := by funext s; ring
  rw [hf,intervalIntegral.integral_const_mul,he]
  simp only [zero_add]
  ring

/-- Graph node BNC09-04: the first normalized
flat double kernel has operator row integral at most 0.367, with both
integrals evaluated analytically and the profile bounded by certificates. -/
theorem bnc0904_flatLoop_doubleIntegral_bound {t : ℝ} (ht : 0 ≤ t) :
    (5/(4*(1+t)^2*Real.sqrt (1+t))) *
      (∫ u in (0 : ℝ)..t, ∫ s in (0 : ℝ)..1, (1+u)/Real.sqrt (s+u)) ≤ 367/1000 := by
  have he : (∫ u in (0 : ℝ)..t, ∫ s in (0 : ℝ)..1, (1+u)/Real.sqrt (s+u)) =
      2*(∫ u in (0 : ℝ)..t, (1+u)*(Real.sqrt (1+u)-Real.sqrt u)) := by
    calc
      _ = ∫ u in (0 : ℝ)..t, 2*((1+u)*(Real.sqrt (1+u)-Real.sqrt u)) := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [Set.uIcc_of_le ht] at hu
        change (∫ s in (0 : ℝ)..1, (1+u)/Real.sqrt (s+u)) =
          2*((1+u)*(Real.sqrt (1+u)-Real.sqrt u))
        rw [bnc0904_flatLoop_inner_integral hu.1]
        ring
      _ = _ := intervalIntegral.integral_const_mul _ _
  rw [he]
  have hR : Real.sqrt (1+t) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hs : 1+t ≠ 0 := by linarith
  convert bnc0904_flatLoop_integral_bound ht using 1
  field_simp
  ring

end CriticalCollapse.Bnc04b

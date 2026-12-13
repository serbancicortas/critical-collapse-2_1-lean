module

public import CriticalCollapse.Proofs.RrChainE.FirstStripRegularBulk
public import CriticalCollapse.Proofs.RrChainE.FirstStripBulkPowers

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set MeasureTheory

private theorem forcingSquare {w C g t₁ t₂ t₃ t₄ : ℝ}
    (hw : 0 ≤ w) (hg : |g| ≤ C*(t₁+t₂+t₃+t₄)) :
    w*g^2 ≤ 4*C^2*(w*t₁^2+w*t₂^2+w*t₃^2+w*t₄^2) := by
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hg 2
  rw [sq_abs, mul_pow] at hsq
  have hsum : (t₁+t₂+t₃+t₄)^2 ≤ 4*(t₁^2+t₂^2+t₃^2+t₄^2) := by
    nlinarith only [sq_nonneg (t₁-t₂),sq_nonneg (t₁-t₃),sq_nonneg (t₁-t₄),
      sq_nonneg (t₂-t₃),sq_nonneg (t₂-t₄),sq_nonneg (t₃-t₄)]
  calc
    _ ≤ w*(C^2*(t₁+t₂+t₃+t₄)^2) := mul_le_mul_of_nonneg_left hsq hw
    _ ≤ _ := (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hsum (sq_nonneg C)) hw).trans_eq (by ring)

/-- Graph node RR-64-C1 (RR-63D-64C1 §2.7, (b3)).
The squared outgoing forcing envelope reduces to the four kernel
weights on the positive coordinate magnitudes. -/
theorem rr64c1_outgoingForcingSquare {x y a n theta C g : ℝ}
    (hx : 0 < x) (hy : 0 < y)
    (hg : |g| ≤ C*(x^(a-theta)*(y^(n-1)*x^(-1/2 : ℝ)+x^(a+1))+
        x^(-2-theta)*(y^(2*n-1)+x^(a+2)))) :
    x*g^2 ≤ 4*C^2*(y^(2*n-2)*x^(2*a-2*theta)+x^(4*a+3-2*theta)+
        y^(4*n-2)*x^(-3-2*theta)+x^(2*a+1-2*theta)) := by
  have hs (p : ℝ) : (x^p)^2 = x^(2*p) := by
    rw [pow_two, ← Real.rpow_add hx, show p+p = 2*p by ring]
  have ht (p : ℝ) : (y^p)^2 = y^(2*p) := by
    rw [pow_two, ← Real.rpow_add hy, show p+p = 2*p by ring]
  have hw (p q : ℝ) : x*(x^p*x^q)^2 = x^(1+2*(p+q)) := by
    rw [← Real.rpow_add hx, hs, Real.rpow_add hx, Real.rpow_one]
  have hw' (p : ℝ) : x*x^(2*p) = x^(1+2*p) := by
    rw [Real.rpow_add hx, Real.rpow_one]
  have h := forcingSquare (C := C) hx.le (t₁ := y^(n-1)*(x^(a-theta)*x^(-1/2 : ℝ)))
    (t₂ := x^(a-theta)*x^(a+1)) (t₃ := y^(2*n-1)*x^(-2-theta))
    (t₄ := x^(-2-theta)*x^(a+2)) (by convert hg using 1; ring)
  rw [mul_pow, mul_pow (y^(2*n-1)), ht, ht, mul_left_comm x (y^(2*(n-1))),
    mul_left_comm x (y^(2*(2*n-1))), hw, hw, hw, hs, hw',
    show 2*(n-1) = 2*n-2 by ring,
    show 2*(2*n-1) = 4*n-2 by ring,
    show 1+2*(a-theta+ -1/2) = 2*a-2*theta by ring,
    show 1+2*(a-theta+(a+1)) = 4*a+3-2*theta by ring,
    show 1+2*(-2-theta) = -3-2*theta by ring,
    show 1+2*(-2-theta+(a+2)) = 2*a+1-2*theta by ring] at h
  exact h

/-- Graph node RR-64-C1 (RR-63D-64C1 §2.7, (b3)).
The four outgoing forcing kernels jointly give one full power beyond
the dissipative energy exponent on every positive-magnitude triangle. -/
theorem rr64c1_outgoingForcingIntegral {n : ℕ} (hn : 4 ≤ n)
    {a eta K k : ℝ} (ha : a = 1-1/(2*(n : ℝ)))
    (hEta : 0 < eta) (hEta1 : eta ≤ 1) (hK : 0 < K) (hk : 0 < k) :
    let theta := eta/(40*(n : ℝ))
    let beta := (a+2)*(1-a)
    let d := a^2+2*a-1-4*theta
    ∃ B > 0, ∀ {X Y Z C : ℝ} {s : ℝ → ℝ} {G : ℝ → ℝ → ℝ},
      X ∈ Ioc 0 1 → 0 < Y → Y ≤ Z → Z ≤ K*X^beta →
      ContinuousOn s (Icc Y Z) →
      (∀ y ∈ Icc Y Z, k*y^(1/beta) ≤ s y ∧ s y ≤ X) →
      (∀ y ∈ Icc Y Z, ContinuousOn (G y) (Icc (s y) X)) →
      (∀ y ∈ Icc Y Z, ∀ x ∈ Icc (s y) X,
        |G y x| ≤ C*(x^(a-theta)*(y^((n:ℝ)-1)*x^(-1/2 : ℝ)+x^(a+1))+
          x^(-2-theta)*(y^(2*(n:ℝ)-1)+x^(a+2)))) →
      IntervalIntegrable (fun y => ∫ x in s y..X, x*(G y x)^2) volume Y Z →
      (∫ y in Y..Z, ∫ x in s y..X, x*(G y x)^2) ≤ B*C^2*X^(d+1) := by
  intro theta beta d
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have haLo : 0 ≤ a := by
    rw [ha]
    exact sub_nonneg.mpr ((div_le_iff₀ (by positivity)).2 (by linarith))
  have haHi : a ≤ 1 := by rw [ha]; exact sub_le_self _ (by positivity)
  have hTheta : 0 ≤ theta := by dsimp [theta]; positivity
  have hBeta : 0 ≤ beta := mul_nonneg (by linarith) (sub_nonneg.mpr haHi)
  obtain ⟨R,hR,HR⟩ := rr64c1_regularBulkPowers hn ha hEta hEta1 hK hk
  obtain ⟨S,hS,HS⟩ := rr64c1_singularBulkPowers hn ha hEta hEta1 hK hk
  refine ⟨4*(3*R+S), by positivity, ?_⟩
  intro X Y Z C s G hX hY hYZ hZ hs hSlice hG hEnvelope hBulk
  let δ := k*Y^(1/beta)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hMap (y : ℝ) (hy : y ∈ Icc Y Z) : s y ∈ Icc δ X :=
    ⟨(mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hY.le hy.1 (one_div_nonneg.mpr hBeta)) hk.le).trans
      (hSlice y hy).1,(hSlice y hy).2⟩
  have hδX := (hMap Y ⟨le_rfl,hYZ⟩).1.trans (hMap Y ⟨le_rfl,hYZ⟩).2
  let T (b e : ℝ) (y : ℝ) := y^b*(∫ x in s y..X, x^e)
  have hT (b e : ℝ) : IntervalIntegrable (T b e) volume Y Z :=
    ((continuousOn_id.rpow_const (fun y hy => Or.inl (hY.trans_le hy.1).ne')).mul
      (RiiX2.l94K_innerContinuous hδ hδX hs hMap)).intervalIntegrable_of_Icc hYZ
  have hCompare (y : ℝ) (hy : y ∈ Icc Y Z) :
      (∫ x in s y..X, x*(G y x)^2) ≤ 4*C^2*
        (T (2*(n:ℝ)-2) (2*a-2*theta) y + T 0 (4*a+3-2*theta) y +
          T (4*(n:ℝ)-2) (-3-2*theta) y + T 0 (2*a+1-2*theta) y) := by
    have hsy := hMap y hy
    have hy0 := hY.trans_le hy.1
    have hP (e : ℝ) : ContinuousOn (fun x : ℝ => x^e) (Icc (s y) X) :=
      continuousOn_id.rpow_const (fun x hx => Or.inl (hδ.trans_le (hsy.1.trans hx.1)).ne')
    have h1 := ((hP (2*a-2*theta)).const_mul (y^(2*(n:ℝ)-2))).intervalIntegrable_of_Icc (μ := volume) hsy.2
    have h2 := (hP (4*a+3-2*theta)).intervalIntegrable_of_Icc (μ := volume) hsy.2
    have h3 := ((hP (-3-2*theta)).const_mul (y^(4*(n:ℝ)-2))).intervalIntegrable_of_Icc (μ := volume) hsy.2
    have h4 := (hP (2*a+1-2*theta)).intervalIntegrable_of_Icc (μ := volume) hsy.2
    have hInt := intervalIntegral.integral_mono_on hsy.2
      ((continuousOn_id.mul ((hG y hy).pow 2)).intervalIntegrable_of_Icc (μ := volume) hsy.2)
      ((((h1.add h2).add h3).add h4).const_mul (4*C^2))
      (fun x hx => rr64c1_outgoingForcingSquare (hδ.trans_le (hsy.1.trans hx.1)) hy0
        (hEnvelope y hy x hx))
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add ((h1.add h2).add h3) h4,
      intervalIntegral.integral_add (h1.add h2) h3,
      intervalIntegral.integral_add h1 h2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hInt
    simpa only [T, Pi.mul_apply, Pi.pow_apply, id_eq, Real.rpow_zero, one_mul] using hInt
  have hI1 := hT (2*(n:ℝ)-2) (2*a-2*theta)
  have hI2 := hT 0 (4*a+3-2*theta)
  have hI3 := hT (4*(n:ℝ)-2) (-3-2*theta)
  have hI4 := hT 0 (2*a+1-2*theta)
  have hCompareBulk := intervalIntegral.integral_mono_on hYZ hBulk
    ((((hI1.add hI2).add hI3).add hI4).const_mul (4*C^2)) hCompare
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((hI1.add hI2).add hI3) hI4,
    intervalIntegral.integral_add (hI1.add hI2) hI3,
    intervalIntegral.integral_add hI1 hI2] at hCompareBulk
  obtain ⟨h1,h2,h4,_⟩ := HR X Y Z s hX.1 hY hYZ hZ hs hSlice
  have h3 := (HS X Y Z s hX.1 hY hYZ hZ hs hSlice).1
  have hScale {b p : ℝ} (hb : 0 ≤ b) (hp : d+1 ≤ p) : b*X^p ≤ b*X^(d+1) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hX.1 hX.2 hp) hb
  have h1' := h1.trans (hScale hR.le (by dsimp [d]; linarith))
  have h2' := h2.trans (hScale hR.le (by
    dsimp [d]
    nlinarith only [hBeta,hTheta,haLo,mul_nonneg haLo (sub_nonneg.mpr haHi)]))
  have h3' := h3.trans (hScale hS.le (by dsimp [d]; linarith))
  have h4' := h4.trans (hScale hR.le (by
    dsimp [d]
    nlinarith only [hBeta,hTheta,mul_nonneg haLo (sub_nonneg.mpr haHi),haHi]))
  have hSum : (∫ y in Y..Z, T (2*(n:ℝ)-2) (2*a-2*theta) y) +
      (∫ y in Y..Z, T 0 (4*a+3-2*theta) y) +
      (∫ y in Y..Z, T (4*(n:ℝ)-2) (-3-2*theta) y) +
      (∫ y in Y..Z, T 0 (2*a+1-2*theta) y) ≤ (3*R+S)*X^(d+1) := by
    simp only [T,Real.rpow_zero,one_mul]
    linarith only [h1',h2',h3',h4']
  exact hCompareBulk.trans ((mul_le_mul_of_nonneg_left hSum (by positivity)).trans_eq (by ring))

/-- Graph node RR-64-C1 (RR-63D-64C1 §2.8, (q2) and (q3)).
The incoming forcing slice norm is bounded by the sum of the singular
and regular power kernels, with the outgoing weight kept outside the norm. -/
theorem rr64c1_incomingForcingNormOnSlice {l X y a b p q t C : ℝ}
    {F : ℝ → ℝ} (hl : 0 < l) (hlX : l ≤ X) (hy : 0 < y) (hC : 0 ≤ C)
    (hF : ContinuousOn F (Icc l X))
    (hEnvelope : ∀ x ∈ Icc l X, |F x| ≤ C*y^t*(y^b*x^p+x^q)) :
    Real.sqrt (∫ x in l..X, x^a*(F x)^2) ≤
      2*C*(y^(t+b)*Real.sqrt (∫ x in l..X, x^(a+2*p))+
        y^t*Real.sqrt (∫ x in l..X, x^(a+2*q))) := by
  let A := ∫ x in l..X, x^(a+2*p)
  let B := ∫ x in l..X, x^(a+2*q)
  have hPower (e : ℝ) : ContinuousOn (fun x : ℝ => x^e) (Icc l X) :=
    continuousOn_id.rpow_const (fun _ hx => Or.inl (hl.trans_le hx.1).ne')
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg hlX
    (fun _ hx => Real.rpow_nonneg (hl.trans_le hx.1).le _)
  have hB : 0 ≤ B := intervalIntegral.integral_nonneg hlX
    (fun _ hx => Real.rpow_nonneg (hl.trans_le hx.1).le _)
  have hP (x e : ℝ) (hx : 0 < x) : x^a*(x^e)^2 = x^(a+2*e) := by
    rw [pow_two, ← Real.rpow_add hx, ← Real.rpow_add hx]
    congr 1
    ring
  have hI1 := ((hPower (a+2*p)).const_mul ((y^b)^2)).intervalIntegrable_of_Icc
    (μ := volume) hlX
  have hI2 := (hPower (a+2*q)).intervalIntegrable_of_Icc (μ := volume) hlX
  have hInt : (∫ x in l..X, x^a*(F x)^2) ≤
      ∫ x in l..X, 2*(C*y^t)^2*((y^b)^2*x^(a+2*p)+x^(a+2*q)) := by
    refine intervalIntegral.integral_mono_on hlX
      (((hPower a).mul (hF.pow 2)).intervalIntegrable_of_Icc hlX)
      ((hI1.add hI2).const_mul _) ?_
    intro x hx
    have hx0 := hl.trans_le hx.1
    have hsq := pow_le_pow_left₀ (abs_nonneg _) (hEnvelope x hx) 2
    rw [sq_abs, mul_pow (C*y^t)] at hsq
    have hsplit : (y^b*x^p+x^q)^2 ≤ 2*((y^b*x^p)^2+(x^q)^2) := by
      nlinarith only [sq_nonneg (y^b*x^p-x^q)]
    calc
      _ ≤ x^a*((C*y^t)^2*(y^b*x^p+x^q)^2) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      _ ≤ x^a*((C*y^t)^2*(2*((y^b*x^p)^2+(x^q)^2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsplit (sq_nonneg _))
          (by positivity)
      _ = _ := by
        rw [mul_pow (y^b)]
        linear_combination
          (2*(C*y^t)^2*(y^b)^2)*hP x p hx0 + (2*(C*y^t)^2)*hP x q hx0
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hI1 hI2,
    intervalIntegral.integral_const_mul] at hInt
  change (∫ x in l..X, x^a*(F x)^2) ≤ 2*(C*y^t)^2*((y^b)^2*A+B) at hInt
  let S := 2*(C*y^t)*(y^b*Real.sqrt A+Real.sqrt B)
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hBound : 2*((y^b)^2*A+B) ≤ (2*(y^b*Real.sqrt A+Real.sqrt B))^2 := by
    have ha := Real.sq_sqrt hA
    have hb := Real.sq_sqrt hB
    have hcross : 0 ≤ (y^b*Real.sqrt A)*Real.sqrt B := by positivity
    have hsum : (y^b)^2*A+B ≤ (y^b*Real.sqrt A+Real.sqrt B)^2 := by
      calc
        _ = (y^b*Real.sqrt A)^2+(Real.sqrt B)^2 := by
          linear_combination -(y^b)^2*ha-hb
        _ ≤ _ := by nlinarith only [hcross]
    nlinarith only [hsum,sq_nonneg (y^b*Real.sqrt A+Real.sqrt B)]
  have hSq : (∫ x in l..X, x^a*(F x)^2) ≤ S^2 := by
    refine hInt.trans ?_
    calc
      _ = (C*y^t)^2*(2*((y^b)^2*A+B)) := by ring
      _ ≤ (C*y^t)^2*(2*(y^b*Real.sqrt A+Real.sqrt B))^2 :=
        mul_le_mul_of_nonneg_left hBound (sq_nonneg _)
      _ = S^2 := by dsimp [S]; ring
  calc
    _ ≤ Real.sqrt (S^2) := Real.sqrt_le_sqrt hSq
    _ = S := Real.sqrt_sq hS
    _ = _ := by rw [Real.rpow_add hy]; dsimp [S,A,B]; ring

/-- Graph node RR-64-C1 (RR-63D-64C1 §2.8, (q2) and (q3)).
The two actual forcing envelopes have uniform integrated slice-norm
bounds, with the exact incoming losses from the two singular kernels. -/
theorem rr64c1_incomingForcingIntegrals {n : ℕ} (hn : 4 ≤ n)
    {a eta K k : ℝ} (ha : a = 1-1/(2*(n : ℝ)))
    (hEta : 0 < eta) (hEta1 : eta ≤ 1) (hK : 0 < K) (hk : 0 < k) :
    let theta := eta/(40*(n : ℝ))
    let beta := (a+2)*(1-a)
    let t := -2*(n:ℝ)*theta
    ∃ B > 0, ∀ {X Y Z C : ℝ} {s : ℝ → ℝ} {F₂ F₃ : ℝ → ℝ → ℝ},
      X ∈ Ioc 0 1 → 0 < Y → Y ≤ Z → Z ≤ K*X^beta → 0 ≤ C →
      ContinuousOn s (Icc Y Z) →
      (∀ y ∈ Icc Y Z, k*y^(1/beta) ≤ s y ∧ s y ≤ X) →
      (∀ y ∈ Icc Y Z, ContinuousOn (F₂ y) (Icc (s y) X) ∧
        ContinuousOn (F₃ y) (Icc (s y) X)) →
      (∀ y ∈ Icc Y Z, ∀ x ∈ Icc (s y) X,
        |F₂ y x| ≤ C*y^t*(y^(2*(n:ℝ)-1)*x^(-2-theta)+x^(a-theta)) ∧
        |F₃ y x| ≤ C*y^t*(y^((n:ℝ)-1)*x^(-3/2-theta)+x^(a-theta))) →
      IntervalIntegrable (fun y => Real.sqrt (∫ x in s y..X, x^a*(F₂ y x)^2)) volume Y Z →
      IntervalIntegrable (fun y => Real.sqrt (∫ x in s y..X, x^a*(F₃ y x)^2)) volume Y Z →
      (∫ y in Y..Z, Real.sqrt (∫ x in s y..X, x^a*(F₂ y x)^2)) ≤
        B*C*X^((3*a+1)/2-(a+3)*theta) ∧
      (∫ y in Y..Z, Real.sqrt (∫ x in s y..X, x^a*(F₃ y x)^2)) ≤
        B*C*X^(a-(a+3)*theta) := by
  intro theta beta t
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have ha0 : 0 ≤ a := by
    rw [ha]
    exact sub_nonneg.mpr ((div_le_iff₀ (by positivity)).2 (by linarith))
  have ha1 : a ≤ 1 := by rw [ha]; exact sub_le_self _ (by positivity)
  have hBeta : 0 ≤ beta := mul_nonneg (by linarith) (sub_nonneg.mpr ha1)
  have hScaled : 2*(n:ℝ)*theta = eta/20 := by
    dsimp [theta]
    field_simp
    ring
  have hTheta : 0 ≤ theta := by dsimp [theta]; positivity
  have hRegularGap : (3*a+1)/2-(a+3)*theta ≤ (3*a+1)/2-theta+beta*(1-2*(n:ℝ)*theta) := by
    rw [hScaled]
    nlinarith only [mul_nonneg hBeta (show 0 ≤ 1-eta/20 by linarith),
      mul_nonneg (show 0 ≤ a+2 by linarith) hTheta]
  have hGap : a-(a+3)*theta ≤ (3*a+1)/2-(a+3)*theta := by linarith
  obtain ⟨R,hR,HR⟩ := rr64c1_regularBulkPowers hn ha hEta hEta1 hK hk
  obtain ⟨S,hS,HS⟩ := rr64c1_singularBulkPowers hn ha hEta hEta1 hK hk
  refine ⟨2*(R+S),by positivity,?_⟩
  intro X Y Z C s F₂ F₃ hX hY hYZ hZ hC hs hSlice hCont hEnvelope hF₂ hF₃
  let δ := k*Y^(1/beta)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hMap (y : ℝ) (hy : y ∈ Icc Y Z) : s y ∈ Icc δ X :=
    ⟨(mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hY.le hy.1 (one_div_nonneg.mpr hBeta)) hk.le).trans
      (hSlice y hy).1,(hSlice y hy).2⟩
  have hδX := (hMap Y ⟨le_rfl,hYZ⟩).1.trans (hMap Y ⟨le_rfl,hYZ⟩).2
  let T (b e : ℝ) (y : ℝ) := y^b*Real.sqrt (∫ x in s y..X, x^e)
  have hT (b e : ℝ) : IntervalIntegrable (T b e) volume Y Z :=
    ((continuousOn_id.rpow_const (fun y hy => Or.inl (hY.trans_le hy.1).ne')).mul
      (Real.continuous_sqrt.comp_continuousOn
        (RiiX2.l94K_innerContinuous hδ hδX hs hMap))).intervalIntegrable_of_Icc hYZ
  have hCompare {F : ℝ → ℝ → ℝ} {b p d : ℝ}
      (hF : IntervalIntegrable (fun y => Real.sqrt (∫ x in s y..X, x^a*(F y x)^2)) volume Y Z)
      (hc : ∀ y ∈ Icc Y Z, ContinuousOn (F y) (Icc (s y) X))
      (hf : ∀ y ∈ Icc Y Z, ∀ x ∈ Icc (s y) X,
        |F y x| ≤ C*y^t*(y^b*x^p+x^(a-theta)))
      (hSing : (∫ y in Y..Z, T (t+b) (a+2*p) y) ≤ S*X^d)
      (hReg : (∫ y in Y..Z, T t (a+2*(a-theta)) y) ≤ R*X^d) :
      (∫ y in Y..Z, Real.sqrt (∫ x in s y..X, x^a*(F y x)^2)) ≤ 2*(R+S)*C*X^d := by
    have hI₁ := hT (t+b) (a+2*p)
    have hI₂ := hT t (a+2*(a-theta))
    have hI := intervalIntegral.integral_mono_on hYZ hF ((hI₁.add hI₂).const_mul (2*C))
      (fun y hy => rr64c1_incomingForcingNormOnSlice (hδ.trans_le (hMap y hy).1)
        (hMap y hy).2 (hY.trans_le hy.1) hC (hc y hy) (hf y hy))
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hI₁ hI₂] at hI
    exact hI.trans ((mul_le_mul_of_nonneg_left (add_le_add hSing hReg)
      (by positivity)).trans_eq (by ring))
  have hR0 := (HR X Y Z s hX.1 hY hYZ hZ hs hSlice).2.2.2
  have hR1 : (∫ y in Y..Z, T t (a+2*(a-theta)) y) ≤
      R*X^((3*a+1)/2-theta+beta*(1-2*(n:ℝ)*theta)) := by
    simpa only [T,t,Real.sqrt_eq_rpow,show a+2*(a-theta) = 3*a-2*theta by ring] using hR0
  obtain ⟨_,hS₂,hS₃⟩ := HS X Y Z s hX.1 hY hYZ hZ hs hSlice
  constructor
  · apply hCompare (b := 2*(n:ℝ)-1) (p := -2-theta) hF₂
      (fun y hy => (hCont y hy).1) (fun y hy x hx => (hEnvelope y hy x hx).1)
    · simpa only [T,Real.sqrt_eq_rpow,show t+(2*(n:ℝ)-1) = 2*(n:ℝ)-1-2*(n:ℝ)*theta by
        dsimp [t]; ring,show a+2*(-2-theta) = a-4-2*theta by ring] using hS₂
    · exact hR1.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hX.1 hX.2 hRegularGap) hR.le)
  · apply hCompare (b := (n:ℝ)-1) (p := -3/2-theta) hF₃
      (fun y hy => (hCont y hy).2) (fun y hy x hx => (hEnvelope y hy x hx).2)
    · simpa only [T,Real.sqrt_eq_rpow,show t+((n:ℝ)-1) = (n:ℝ)-1-2*(n:ℝ)*theta by
        dsimp [t]; ring,show a+2*(-3/2-theta) = a-3-2*theta by ring] using hS₃
    · exact hR1.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hX.1 hX.2 (hGap.trans hRegularGap)) hR.le)

/-- Graph node RR-64-C1 (RR-63D-64C1 §§2.7–2.8).
Reflect the two negative strip coordinates into positive magnitudes.
The slice transformation also applies when a square root follows the
inner integral, as in the incoming forcing terms. -/
theorem rr64c1_reflectMatchingSlices {u A B : ℝ} {s : ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    {weight : ℝ → ℝ} :
    (∫ y in -B..-A, weight (∫ x in -s (-y)..-u, f (-x,-y))) =
      ∫ y in A..B, weight (∫ x in u..s y, f (x,y)) := by
  calc
    _ = ∫ y in -B..-A, weight (∫ x in u..s (-y), f (x,-y)) := by
      apply intervalIntegral.integral_congr
      intro y _
      apply congrArg weight
      simpa only [neg_neg] using
        (intervalIntegral.integral_comp_neg (a := -s (-y)) (b := -u) (fun x => f (x,-y)))
    _ = _ := by
      simpa only [neg_neg] using
        (intervalIntegral.integral_comp_neg (a := -B) (b := -A)
          (fun y => weight (∫ x in u..s y, f (x,y))))

/-- Graph node RR-64-C1 (RR-63D-64C1 §2.7, (b3)).
The outgoing forcing estimate in the signed coordinates of the strip.
The uniform coefficient is chosen before the curve and both endpoints. -/
theorem rr64c1_signedOutgoingForcingIntegral {n : ℕ} (hn : 4 ≤ n)
    {a eta K k : ℝ} (ha : a = 1-1/(2*(n:ℝ)))
    (hEta : 0 < eta) (hEta1 : eta ≤ 1) (hK : 0 < K) (hk : 0 < k) :
    let theta := eta/(40*(n:ℝ))
    let beta := (a+2)*(1-a)
    let d := a^2+2*a-1-4*theta
    ∃ Cstar > 0, ∀ {u A B C : ℝ} {s : ℝ → ℝ} {G : ℝ × ℝ → ℝ},
      -u ∈ Ioc 0 1 → A ≤ B → B < 0 → |A| ≤ K*|u|^beta →
      ContinuousOn s (Icc A B) →
      (∀ y ∈ Icc A B, u ≤ s y ∧ k*|y|^(1/beta) ≤ -s y) →
      (∀ y ∈ Icc A B, ContinuousOn (fun x => G (x,y)) (Icc u (s y))) →
      (∀ y ∈ Icc A B, ∀ x ∈ Icc u (s y),
        |G (x,y)| ≤ C*(|x|^(a-theta)*(|y|^((n:ℝ)-1)*|x|^(-1/2 : ℝ)+|x|^(a+1))+
          |x|^(-2-theta)*(|y|^(2*(n:ℝ)-1)+|x|^(a+2)))) →
      IntervalIntegrable (fun y => ∫ x in u..s y, |x| *(G (x,y))^2) volume A B →
      (∫ y in A..B, ∫ x in u..s y, |x| *(G (x,y))^2) ≤ Cstar*C^2*|u|^(d+1) := by
  intro theta beta d
  obtain ⟨Cstar,hCstar,H⟩ := rr64c1_outgoingForcingIntegral hn ha hEta hEta1 hK hk
  refine ⟨Cstar,hCstar,?_⟩
  intro u A B C s G hu hAB hB hWidth hsc hSlice hG hEnv hInt
  have hu0 : u < 0 := neg_pos.mp hu.1
  have hA := hAB.trans_lt hB
  let s' : ℝ → ℝ := fun y => -s (-y)
  have hY (y : ℝ) (hy : y ∈ Icc (-B) (-A)) : -y ∈ Icc A B :=
    ⟨by linarith [hy.2],by linarith [hy.1]⟩
  have hYpos (y : ℝ) (hy : y ∈ Icc (-B) (-A)) : 0 < y :=
    (neg_pos.mpr hB).trans_le hy.1
  have hSlice' (y : ℝ) (hy : y ∈ Icc (-B) (-A)) : k*y^(1/beta) ≤ s' y ∧ s' y ≤ -u := by
    obtain ⟨hlo,hhi⟩ := hSlice (-y) (hY y hy)
    rw [abs_neg, abs_of_pos (hYpos y hy)] at hhi
    exact ⟨hhi,neg_le_neg hlo⟩
  have hX (y x : ℝ) (hx : x ∈ Icc (s' y) (-u)) : -x ∈ Icc u (s (-y)) := by
    dsimp only [s'] at hx
    exact ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have hXpos (y x : ℝ) (hy : y ∈ Icc (-B) (-A)) (hx : x ∈ Icc (s' y) (-u)) :
      0 < x := (mul_pos hk (Real.rpow_pos_of_pos (hYpos y hy) _)).trans_le
        ((hSlice' y hy).1.trans hx.1)
  have hs' : ContinuousOn s' (Icc (-B) (-A)) :=
    (hsc.comp continuous_neg.continuousOn hY).neg
  have hG' (y : ℝ) (hy : y ∈ Icc (-B) (-A)) :
      ContinuousOn (fun x => G (-x,-y)) (Icc (s' y) (-u)) :=
    (hG (-y) (hY y hy)).comp continuous_neg.continuousOn (hX y)
  have hEnv' (y : ℝ) (hy : y ∈ Icc (-B) (-A)) (x : ℝ) (hx : x ∈ Icc (s' y) (-u)) :=
    hEnv (-y) (hY y hy) (-x) (hX y x hx)
  let bulk : ℝ → ℝ := fun y => ∫ x in u..s y, |x| *(G (x,y))^2
  have hInt' : IntervalIntegrable (fun y => ∫ x in s' y..-u, x*(G (-x,-y))^2)
      volume (-B) (-A) := by
    have h := (IntervalIntegrable.iff_comp_neg (f := bulk)).mp hInt.symm
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (neg_le_neg hAB)] at h ⊢
    refine (integrableOn_congr_fun ?_ measurableSet_Icc).2 h
    intro y hy
    dsimp only [bulk]
    have hSwap : (∫ x in s' y..-u, |x| *(G (-x,-y))^2) =
        ∫ x in u..s (-y), |x| *(G (x,-y))^2 := by
      simpa only [s',abs_neg,neg_neg] using
        (intervalIntegral.integral_comp_neg (a := -s (-y)) (b := -u)
          (fun x => |x| *(G (x,-y))^2))
    refine Eq.trans ?_ hSwap
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (hSlice' y hy).2] at hx
    simp only [abs_of_pos (hXpos y x hy hx)]
  have hOut := H (s := s') (G := fun y x => G (-x,-y)) hu (neg_pos.mpr hB)
    (neg_le_neg hAB) (by simpa only [abs_of_neg hA,abs_of_neg hu0] using hWidth)
    hs' hSlice' hG' (fun y hy x hx => by
      simpa only [abs_neg,abs_of_pos (hXpos y x hy hx),abs_of_pos (hYpos y hy)]
        using hEnv' y hy x hx) hInt'
  calc
    _ = ∫ y in -B..-A, ∫ x in s' y..-u, |x| *(G (-x,-y))^2 := by
      simpa only [id_eq,abs_neg,s'] using
        (rr64c1_reflectMatchingSlices (u := u) (A := A) (B := B) (s := s)
          (f := fun p => |p.1| *(G p)^2) (weight := id)).symm
    _ = ∫ y in -B..-A, ∫ x in s' y..-u, x*(G (-x,-y))^2 := by
      apply intervalIntegral.integral_congr
      intro y hy
      rw [uIcc_of_le (neg_le_neg hAB)] at hy
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le (hSlice' y hy).2] at hx
      simp only [abs_of_pos (hXpos y x hy hx)]
    _ ≤ _ := by simpa only [abs_of_neg hu0] using hOut

end CriticalCollapse.RrChainE

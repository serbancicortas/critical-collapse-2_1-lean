module

public import CriticalCollapse.Proofs.RiiEps.ScalarMajorants
public import CriticalCollapse.Proofs.RiiEps.ScalarExponentTable

@[expose] public section

namespace CriticalCollapse.RiiEps

/-- Graph node RIIE2-M (review C4): the pure incoming-coordinate term
in each scalar quotient has precisely the homogeneous radial weight. -/
theorem pure_scalar_monomial_bound {U t h q j : ℝ} {k : ℕ}
    (hU : 0 < U) (hU1 : U ≤ 1) (ht : 0 ≤ t) (hq : -j ≤ q-k*h) :
    U^q / (U^h+t) ^ k ≤ U^(-j) := by
  have hpow : 0 < U^h := Real.rpow_pos_of_pos hU _
  calc
    _ ≤ U^q / (U^h)^k := by gcongr; exact le_add_of_nonneg_right ht
    _ = U^(q-k*h) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hU.le,
        ← Real.rpow_sub hU]
      congr 1
      ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hU hU1 hq


/-- Graph node RIIE2-M (source L.2699–2718; review C4): complete scalar
quotient majorant at radial order 1, with every mixed radius term retained. -/
theorem scalar_majorant_1 {n U t : ℝ} (hn : 4 ≤ n)
    (hU : 0 < U) (hU1 : U ≤ 1) (ht : 0 < t) (ht1 : t ≤ 1) :
    let D := U^(3-1/(2*n))+t^(2*n-1)
    stripScalarWeight n U t 1 / D ≤ 1*U^(-(1 : ℝ)) + 1*t^((1 : ℝ)/2)*U^(-radialCost n 1) := by
  dsimp only
  let a := 1-1/(2*n)
  let h := 3-1/(2*n)
  let D := U^h+t^(2*n-1)
  have e0 : ((U^((1 + a) : ℝ)))/D^1 ≤ U^(-(1 : ℝ)) := by
    calc
      _ = t^((0) : ℝ)*U^(((1 + a)) : ℝ)/D^1 := by
        simp only [Real.rpow_add ht, Real.rpow_add hU, Real.rpow_zero] <;> ring
      _ = t^(0 : ℝ)*U^((1 + a) : ℝ)/D^1 := by
        congr 2 <;> ring
      _ ≤ _ := by
        simp only [Real.rpow_zero, one_mul]
        apply pure_scalar_monomial_bound hU hU1 (show 0 ≤ t^(2*n-1) by positivity)
        dsimp [a, h]
        ring_nf
        norm_num
  have e1 : (((t^((-1 + n) : ℝ)*U^((-1/2) : ℝ))))/D^1 ≤ t^((1 : ℝ)/2)*U^(-radialCost n 1) := by
    obtain ⟨hp, hcap, hcost⟩ := scalar_quotient_exponents hn
      (1, (-1 + n), (-1/2), 1) (by simp [a, h])
    have hm := scalar_monomial_bound hn hU hU1 ht.le ht1 hp hcap hcost
    calc
      _ = t^(((-1 + n)) : ℝ)*U^(((-1/2)) : ℝ)/D^1 := by
        simp only [Real.rpow_add ht, Real.rpow_add hU, Real.rpow_zero] <;> ring
      _ = t^((-1 + n) : ℝ)*U^((-1/2) : ℝ)/D^1 := by
        congr 2 <;> ring
      _ ≤ _ := by simpa only [D, h, Real.rpow_ofNat, Real.rpow_one, pow_one] using hm
  have w1 : stripScalarWeight n U t 1 = (U^((1 + a) : ℝ) + (t^((-1 + n) : ℝ)*U^((-1/2) : ℝ))) := by
    dsimp [stripScalarWeight, stripRadiusWeight, a, h]
    norm_num only [Nat.cast_ofNat, ↓reduceIte, mul_one, one_mul, add_zero]
    ring_nf
  have hexpand : stripScalarWeight n U t 1 / D =
      (((U^((1 + a) : ℝ)))/D^1) + ((((t^((-1 + n) : ℝ)*U^((-1/2) : ℝ))))/D^1) := by
    rw [w1]
    ring
  change stripScalarWeight n U t 1 / D ≤ 1*U^(-(1 : ℝ)) + 1*t^((1 : ℝ)/2)*U^(-radialCost n 1)
  rw [hexpand]
  linarith [e0, e1]

/-- Graph node RIIE2-M (source L.2699–2718; review C4): complete scalar
quotient majorant at radial order 2, with every mixed radius term retained. -/
theorem scalar_majorant_2 {n U t : ℝ} (hn : 4 ≤ n)
    (hU : 0 < U) (hU1 : U ≤ 1) (ht : 0 < t) (ht1 : t ≤ 1) :
    let D := U^(3-1/(2*n))+t^(2*n-1)
    stripScalarWeight n U t 2 / D^2 + stripRadiusWeight n U t 2 * stripScalarWeight n U t 1 / D^3 ≤ 2*U^(-(2 : ℝ)) + 6*t^((1 : ℝ)/2)*U^(-radialCost n 2) := by
  dsimp only
  let a := 1-1/(2*n)
  let h := 3-1/(2*n)
  let D := U^h+t^(2*n-1)
  have e0 : ((U^((2 + (2*a)) : ℝ)))/D^2 ≤ U^(-(2 : ℝ)) := by
    calc
      _ = t^((0) : ℝ)*U^(((2 + (2*a))) : ℝ)/D^2 := by
        simp only [Real.rpow_add ht, Real.rpow_add hU, Real.rpow_zero] <;> ring
      _ = t^(0 : ℝ)*U^((2 + (2*a)) : ℝ)/D^2 := by
        congr 2 <;> ring
      _ ≤ _ := by
        simp only [Real.rpow_zero, one_mul]
        apply pure_scalar_monomial_bound hU hU1 (show 0 ≤ t^(2*n-1) by positivity)
        dsimp [a, h]
        ring_nf
        norm_num
  have e1 : (((t^((-2 + n) : ℝ)*U^((-1/2) : ℝ))))/D^2 ≤ t^((1 : ℝ)/2)*U^(-radialCost n 2) := by
    obtain ⟨hp, hcap, hcost⟩ := scalar_quotient_exponents hn
      (2, (-2 + n), (-1/2), 2) (by simp [a, h])
    have hm := scalar_monomial_bound hn hU hU1 ht.le ht1 hp hcap hcost
    calc
      _ = t^(((-2 + n)) : ℝ)*U^(((-1/2)) : ℝ)/D^2 := by
        simp only [Real.rpow_add ht, Real.rpow_add hU, Real.rpow_zero] <;> ring
      _ = t^((-2 + n) : ℝ)*U^((-1/2) : ℝ)/D^2 := by
        congr 2 <;> ring
      _ ≤ _ := by simpa only [D, h, Real.rpow_ofNat, Real.rpow_one, pow_one] using hm
  have e2 : ((U^((3 + (2*a)) : ℝ))*(U^((1 + a) : ℝ)))/D^3 ≤ U^(-(2 : ℝ)) := by
    calc
      _ = t^((0 + 0) : ℝ)*U^(((3 + (2*a)) + (1 + a)) : ℝ)/D^3 := by
        simp only [Real.rpow_add ht, Real.rpow_add hU, Real.rpow_zero] <;> ring
      _ = t^(0 : ℝ)*U^((4 + (3*a)) : ℝ)/D^3 := by
        congr 2 <;> ring
      _ ≤ _ := by
        simp only [Real.rpow_zero, one_mul]
        apply pure_scalar_monomial_bound hU hU1 (show 0 ≤ t^(2*n-1) by positivity)
        dsimp [a, h]
        ring_nf
        norm_num
  have e3 : ((U^((3 + (2*a)) : ℝ))*((t^((-1 + n) : ℝ)*U^((-1/2) : ℝ))))/D^3 ≤ t^((1 : ℝ)/2)*U^(-radialCost n 2) := by
    obtain ⟨hp, hcap, hcost⟩ := scalar_quotient_exponents hn
      (2, (-1 + n), ((5/2) + (2*a)), 3) (by simp [a, h])
    have hm := scalar_monomial_bound hn hU hU1 ht.le ht1 hp hcap hcost
    calc
      _ = t^((0 + (-1 + n)) : ℝ)*U^(((3 + (2*a)) + (-1/2)) : ℝ)/D^3 := by
        simp only [Real.rpow_add ht, Real.rpow_add hU, Real.rpow_zero] <;> ring
      _ = t^((-1 + n) : ℝ)*U^(((5/2) + (2*a)) : ℝ)/D^3 := by
        congr 2 <;> ring
      _ ≤ _ := by simpa only [D, h, Real.rpow_ofNat, Real.rpow_one, pow_one] using hm
  have e4 : (((t^((-1 + n + (-1*n*(1/h))) : ℝ)*U^(h : ℝ)))*(U^((1 + a) : ℝ)))/D^3 ≤ t^((1 : ℝ)/2)*U^(-radialCost n 2) := by
    obtain ⟨hp, hcap, hcost⟩ := scalar_quotient_exponents hn
      (2, (-1 + n + (-1*n*(1/h))), (1 + a + h), 3) (by simp [a, h])
    have hm := scalar_monomial_bound hn hU hU1 ht.le ht1 hp hcap hcost
    calc
      _ = t^(((-1 + n + (-1*n*(1/h))) + 0) : ℝ)*U^((h + (1 + a)) : ℝ)/D^3 := by
        simp only [Real.rpow_add ht, Real.rpow_add hU, Real.rpow_zero] <;> ring
      _ = t^((-1 + n + (-1*n*(1/h))) : ℝ)*U^((1 + a + h) : ℝ)/D^3 := by
        congr 2 <;> ring
      _ ≤ _ := by simpa only [D, h, Real.rpow_ofNat, Real.rpow_one, pow_one] using hm
  have e5 : (((t^((-1 + n + (-1*n*(1/h))) : ℝ)*U^(h : ℝ)))*((t^((-1 + n) : ℝ)*U^((-1/2) : ℝ))))/D^3 ≤ t^((1 : ℝ)/2)*U^(-radialCost n 2) := by
    obtain ⟨hp, hcap, hcost⟩ := scalar_quotient_exponents hn
      (2, (-2 + (2*n) + (-1*n*(1/h))), ((-1/2) + h), 3) (by simp [a, h])
    have hm := scalar_monomial_bound hn hU hU1 ht.le ht1 hp hcap hcost
    calc
      _ = t^(((-1 + n + (-1*n*(1/h))) + (-1 + n)) : ℝ)*U^((h + (-1/2)) : ℝ)/D^3 := by
        simp only [Real.rpow_add ht, Real.rpow_add hU, Real.rpow_zero] <;> ring
      _ = t^((-2 + (2*n) + (-1*n*(1/h))) : ℝ)*U^(((-1/2) + h) : ℝ)/D^3 := by
        congr 2 <;> ring
      _ ≤ _ := by simpa only [D, h, Real.rpow_ofNat, Real.rpow_one, pow_one] using hm
  have e6 : ((t^((-2 + (2*n)) : ℝ))*(U^((1 + a) : ℝ)))/D^3 ≤ t^((1 : ℝ)/2)*U^(-radialCost n 2) := by
    obtain ⟨hp, hcap, hcost⟩ := scalar_quotient_exponents hn
      (2, (-2 + (2*n)), (1 + a), 3) (by simp [a, h])
    have hm := scalar_monomial_bound hn hU hU1 ht.le ht1 hp hcap hcost
    calc
      _ = t^(((-2 + (2*n)) + 0) : ℝ)*U^((0 + (1 + a)) : ℝ)/D^3 := by
        simp only [Real.rpow_add ht, Real.rpow_add hU, Real.rpow_zero] <;> ring
      _ = t^((-2 + (2*n)) : ℝ)*U^((1 + a) : ℝ)/D^3 := by
        congr 2 <;> ring
      _ ≤ _ := by simpa only [D, h, Real.rpow_ofNat, Real.rpow_one, pow_one] using hm
  have e7 : ((t^((-2 + (2*n)) : ℝ))*((t^((-1 + n) : ℝ)*U^((-1/2) : ℝ))))/D^3 ≤ t^((1 : ℝ)/2)*U^(-radialCost n 2) := by
    obtain ⟨hp, hcap, hcost⟩ := scalar_quotient_exponents hn
      (2, (-3 + (3*n)), (-1/2), 3) (by simp [a, h])
    have hm := scalar_monomial_bound hn hU hU1 ht.le ht1 hp hcap hcost
    calc
      _ = t^(((-2 + (2*n)) + (-1 + n)) : ℝ)*U^((0 + (-1/2)) : ℝ)/D^3 := by
        simp only [Real.rpow_add ht, Real.rpow_add hU, Real.rpow_zero] <;> ring
      _ = t^((-3 + (3*n)) : ℝ)*U^((-1/2) : ℝ)/D^3 := by
        congr 2 <;> ring
      _ ≤ _ := by simpa only [D, h, Real.rpow_ofNat, Real.rpow_one, pow_one] using hm
  have w1 : stripScalarWeight n U t 1 = (U^((1 + a) : ℝ) + (t^((-1 + n) : ℝ)*U^((-1/2) : ℝ))) := by
    dsimp [stripScalarWeight, stripRadiusWeight, a, h]
    norm_num only [Nat.cast_ofNat, ↓reduceIte, mul_one, one_mul, add_zero]
    ring_nf
  have w2 : stripScalarWeight n U t 2 = (U^((2 + (2*a)) : ℝ) + (t^((-2 + n) : ℝ)*U^((-1/2) : ℝ))) := by
    dsimp [stripScalarWeight, stripRadiusWeight, a, h]
    norm_num only [Nat.cast_ofNat, ↓reduceIte, mul_one, one_mul, add_zero]
    ring_nf
  have z2 : stripRadiusWeight n U t 2 = (U^((3 + (2*a)) : ℝ) + (t^((-1 + n + (-1*n*(1/h))) : ℝ)*U^(h : ℝ)) + t^((-2 + (2*n)) : ℝ)) := by
    dsimp [stripScalarWeight, stripRadiusWeight, a, h]
    norm_num only [Nat.cast_ofNat, ↓reduceIte, mul_one, one_mul, add_zero]
    ring_nf
  have hexpand : stripScalarWeight n U t 2 / D^2 + stripRadiusWeight n U t 2 * stripScalarWeight n U t 1 / D^3 =
      (((U^((2 + (2*a)) : ℝ)))/D^2) + ((((t^((-2 + n) : ℝ)*U^((-1/2) : ℝ))))/D^2) + (((U^((3 + (2*a)) : ℝ))*(U^((1 + a) : ℝ)))/D^3) + (((U^((3 + (2*a)) : ℝ))*((t^((-1 + n) : ℝ)*U^((-1/2) : ℝ))))/D^3) + ((((t^((-1 + n + (-1*n*(1/h))) : ℝ)*U^(h : ℝ)))*(U^((1 + a) : ℝ)))/D^3) + ((((t^((-1 + n + (-1*n*(1/h))) : ℝ)*U^(h : ℝ)))*((t^((-1 + n) : ℝ)*U^((-1/2) : ℝ))))/D^3) + (((t^((-2 + (2*n)) : ℝ))*(U^((1 + a) : ℝ)))/D^3) + (((t^((-2 + (2*n)) : ℝ))*((t^((-1 + n) : ℝ)*U^((-1/2) : ℝ))))/D^3) := by
    rw [w1, w2, z2]
    ring
  change stripScalarWeight n U t 2 / D^2 + stripRadiusWeight n U t 2 * stripScalarWeight n U t 1 / D^3 ≤ 2*U^(-(2 : ℝ)) + 6*t^((1 : ℝ)/2)*U^(-radialCost n 2)
  rw [hexpand]
  linarith [e0, e1, e2, e3, e4, e5, e6, e7]

/-- Graph node RIIE2-M (review C4): scalar order-three quotient group 1. -/
private theorem scalar_majorant3_group0 {n U t : ℝ} (hn : 4 ≤ n)
    (hU : 0 < U) (hU1 : U ≤ 1) (ht : 0 < t) (ht1 : t ≤ 1) :
    let D := U^(3-1/(2*n))+t^(2*n-1)
    stripScalarWeight n U t 3 / D^3 ≤ U^(-(3 : ℝ)) + 2*t^((1 : ℝ)/2)*U^(-radialCost n 3) := by
  dsimp only
  let a := 1-1/(2*n)
  let h := 3-1/(2*n)
  let D := U^h+t^(2*n-1)
  have e0 : ((U^((3 + (3*a)) : ℝ)))/D^3 ≤ U^(-(3 : ℝ)) := by
    calc
      _ = t^((0) : ℝ)*U^(((3 + (3*a))) : ℝ)/D^3 := by
        simp only [Real.rpow_add ht, Real.rpow_add hU, Real.rpow_zero] <;> ring
      _ = t^(0 : ℝ)*U^((3 + (3*a)) : ℝ)/D^3 := by
        congr 2 <;> ring
      _ ≤ _ := by
        simp only [Real.rpow_zero, one_mul]
        apply pure_scalar_monomial_bound hU hU1 (show 0 ≤ t^(2*n-1) by positivity)
        dsimp [a, h]
        ring_nf
        norm_num
  have e1 : (((t^((-3 + n) : ℝ)*U^((-1/2) : ℝ))))/D^3 ≤ t^((1 : ℝ)/2)*U^(-radialCost n 3) := by
    obtain ⟨hp, hcap, hcost⟩ := scalar_quotient_exponents hn
      (3, (-3 + n), (-1/2), 3) (by simp [a, h])
    have hm := scalar_monomial_bound hn hU hU1 ht.le ht1 hp hcap hcost
    calc
      _ = t^(((-3 + n)) : ℝ)*U^(((-1/2)) : ℝ)/D^3 := by
        simp only [Real.rpow_add ht, Real.rpow_add hU, Real.rpow_zero] <;> ring
      _ = t^((-3 + n) : ℝ)*U^((-1/2) : ℝ)/D^3 := by
        congr 2 <;> ring
      _ ≤ _ := by simpa only [D, h, Real.rpow_ofNat, Real.rpow_one, pow_one] using hm
  have e2 : (((t^((-2 + n + (-1*n*(1/h))) : ℝ)*U^((1 + a) : ℝ))))/D^3 ≤ t^((1 : ℝ)/2)*U^(-radialCost n 3) := by
    obtain ⟨hp, hcap, hcost⟩ := scalar_quotient_exponents hn
      (3, (-2 + n + (-1*n*(1/h))), (1 + a), 3) (by simp [a, h])
    have hm := scalar_monomial_bound hn hU hU1 ht.le ht1 hp hcap hcost
    calc
      _ = t^(((-2 + n + (-1*n*(1/h)))) : ℝ)*U^(((1 + a)) : ℝ)/D^3 := by
        simp only [Real.rpow_add ht, Real.rpow_add hU, Real.rpow_zero] <;> ring
      _ = t^((-2 + n + (-1*n*(1/h))) : ℝ)*U^((1 + a) : ℝ)/D^3 := by
        congr 2 <;> ring
      _ ≤ _ := by simpa only [D, h, Real.rpow_ofNat, Real.rpow_one, pow_one] using hm
  have w3 : stripScalarWeight n U t 3 = (U^((3 + (3*a)) : ℝ) + (t^((-3 + n) : ℝ)*U^((-1/2) : ℝ)) + (t^((-2 + n + (-1*n*(1/h))) : ℝ)*U^((1 + a) : ℝ))) := by
    dsimp [stripScalarWeight, stripRadiusWeight, a, h]
    norm_num only [Nat.cast_ofNat, ↓reduceIte, mul_one, one_mul, add_zero]
    ring_nf
  have hexpand : stripScalarWeight n U t 3 / D^3 =
      (((U^((3 + (3*a)) : ℝ)))/D^3) + ((((t^((-3 + n) : ℝ)*U^((-1/2) : ℝ))))/D^3) + ((((t^((-2 + n + (-1*n*(1/h))) : ℝ)*U^((1 + a) : ℝ))))/D^3) := by
    rw [w3]
    ring
  change stripScalarWeight n U t 3 / D^3 ≤ U^(-(3 : ℝ)) + 2*t^((1 : ℝ)/2)*U^(-radialCost n 3)
  rw [hexpand]
  linarith [e0, e1, e2]

/-- Graph node RIIE2-M (review C4): scalar order-three quotient group 2. -/
private theorem scalar_majorant3_group1 {n U t : ℝ} (hn : 4 ≤ n)
    (hU : 0 < U) (hU1 : U ≤ 1) (ht : 0 < t) (ht1 : t ≤ 1) :
    let D := U^(3-1/(2*n))+t^(2*n-1)
    stripRadiusWeight n U t 2 * stripScalarWeight n U t 2 / D^4 ≤ U^(-(3 : ℝ)) + 5*t^((1 : ℝ)/2)*U^(-radialCost n 3) := by
  dsimp only
  let a := 1-1/(2*n)
  let h := 3-1/(2*n)
  let D := U^h+t^(2*n-1)
  have e3 : ((U^((3 + (2*a)) : ℝ))*(U^((2 + (2*a)) : ℝ)))/D^4 ≤ U^(-(3 : ℝ)) := by
    calc
      _ = t^((0 + 0) : ℝ)*U^(((3 + (2*a)) + (2 + (2*a))) : ℝ)/D^4 := by
        simp only [Real.rpow_add ht, Real.rpow_add hU, Real.rpow_zero] <;> ring
      _ = t^(0 : ℝ)*U^((5 + (4*a)) : ℝ)/D^4 := by
        congr 2 <;> ring
      _ ≤ _ := by
        simp only [Real.rpow_zero, one_mul]
        apply pure_scalar_monomial_bound hU hU1 (show 0 ≤ t^(2*n-1) by positivity)
        dsimp [a, h]
        ring_nf
        norm_num
  have e4 : ((U^((3 + (2*a)) : ℝ))*((t^((-2 + n) : ℝ)*U^((-1/2) : ℝ))))/D^4 ≤ t^((1 : ℝ)/2)*U^(-radialCost n 3) := by
    obtain ⟨hp, hcap, hcost⟩ := scalar_quotient_exponents hn
      (3, (-2 + n), ((5/2) + (2*a)), 4) (by simp [a, h])
    have hm := scalar_monomial_bound hn hU hU1 ht.le ht1 hp hcap hcost
    calc
      _ = t^((0 + (-2 + n)) : ℝ)*U^(((3 + (2*a)) + (-1/2)) : ℝ)/D^4 := by
        simp only [Real.rpow_add ht, Real.rpow_add hU, Real.rpow_zero] <;> ring
      _ = t^((-2 + n) : ℝ)*U^(((5/2) + (2*a)) : ℝ)/D^4 := by
        congr 2 <;> ring
      _ ≤ _ := by simpa only [D, h, Real.rpow_ofNat, Real.rpow_one, pow_one] using hm
  have e5 : (((t^((-1 + n + (-1*n*(1/h))) : ℝ)*U^(h : ℝ)))*(U^((2 + (2*a)) : ℝ)))/D^4 ≤ t^((1 : ℝ)/2)*U^(-radialCost n 3) := by
    obtain ⟨hp, hcap, hcost⟩ := scalar_quotient_exponents hn
      (3, (-1 + n + (-1*n*(1/h))), (2 + h + (2*a)), 4) (by simp [a, h])
    have hm := scalar_monomial_bound hn hU hU1 ht.le ht1 hp hcap hcost
    calc
      _ = t^(((-1 + n + (-1*n*(1/h))) + 0) : ℝ)*U^((h + (2 + (2*a))) : ℝ)/D^4 := by
        simp only [Real.rpow_add ht, Real.rpow_add hU, Real.rpow_zero] <;> ring
      _ = t^((-1 + n + (-1*n*(1/h))) : ℝ)*U^((2 + h + (2*a)) : ℝ)/D^4 := by
        congr 2 <;> ring
      _ ≤ _ := by simpa only [D, h, Real.rpow_ofNat, Real.rpow_one, pow_one] using hm
  have e6 : (((t^((-1 + n + (-1*n*(1/h))) : ℝ)*U^(h : ℝ)))*((t^((-2 + n) : ℝ)*U^((-1/2) : ℝ))))/D^4 ≤ t^((1 : ℝ)/2)*U^(-radialCost n 3) := by
    obtain ⟨hp, hcap, hcost⟩ := scalar_quotient_exponents hn
      (3, (-3 + (2*n) + (-1*n*(1/h))), ((-1/2) + h), 4) (by simp [a, h])
    have hm := scalar_monomial_bound hn hU hU1 ht.le ht1 hp hcap hcost
    calc
      _ = t^(((-1 + n + (-1*n*(1/h))) + (-2 + n)) : ℝ)*U^((h + (-1/2)) : ℝ)/D^4 := by
        simp only [Real.rpow_add ht, Real.rpow_add hU, Real.rpow_zero] <;> ring
      _ = t^((-3 + (2*n) + (-1*n*(1/h))) : ℝ)*U^(((-1/2) + h) : ℝ)/D^4 := by
        congr 2 <;> ring
      _ ≤ _ := by simpa only [D, h, Real.rpow_ofNat, Real.rpow_one, pow_one] using hm
  have e7 : ((t^((-2 + (2*n)) : ℝ))*(U^((2 + (2*a)) : ℝ)))/D^4 ≤ t^((1 : ℝ)/2)*U^(-radialCost n 3) := by
    obtain ⟨hp, hcap, hcost⟩ := scalar_quotient_exponents hn
      (3, (-2 + (2*n)), (2 + (2*a)), 4) (by simp [a, h])
    have hm := scalar_monomial_bound hn hU hU1 ht.le ht1 hp hcap hcost
    calc
      _ = t^(((-2 + (2*n)) + 0) : ℝ)*U^((0 + (2 + (2*a))) : ℝ)/D^4 := by
        simp only [Real.rpow_add ht, Real.rpow_add hU, Real.rpow_zero] <;> ring
      _ = t^((-2 + (2*n)) : ℝ)*U^((2 + (2*a)) : ℝ)/D^4 := by
        congr 2 <;> ring
      _ ≤ _ := by simpa only [D, h, Real.rpow_ofNat, Real.rpow_one, pow_one] using hm
  have e8 : ((t^((-2 + (2*n)) : ℝ))*((t^((-2 + n) : ℝ)*U^((-1/2) : ℝ))))/D^4 ≤ t^((1 : ℝ)/2)*U^(-radialCost n 3) := by
    obtain ⟨hp, hcap, hcost⟩ := scalar_quotient_exponents hn
      (3, (-4 + (3*n)), (-1/2), 4) (by simp [a, h])
    have hm := scalar_monomial_bound hn hU hU1 ht.le ht1 hp hcap hcost
    calc
      _ = t^(((-2 + (2*n)) + (-2 + n)) : ℝ)*U^((0 + (-1/2)) : ℝ)/D^4 := by
        simp only [Real.rpow_add ht, Real.rpow_add hU, Real.rpow_zero] <;> ring
      _ = t^((-4 + (3*n)) : ℝ)*U^((-1/2) : ℝ)/D^4 := by
        congr 2 <;> ring
      _ ≤ _ := by simpa only [D, h, Real.rpow_ofNat, Real.rpow_one, pow_one] using hm
  have z2 : stripRadiusWeight n U t 2 = (U^((3 + (2*a)) : ℝ) + (t^((-1 + n + (-1*n*(1/h))) : ℝ)*U^(h : ℝ)) + t^((-2 + (2*n)) : ℝ)) := by
    dsimp [stripScalarWeight, stripRadiusWeight, a, h]
    norm_num only [Nat.cast_ofNat, ↓reduceIte, mul_one, one_mul, add_zero]
    ring_nf
  have w2 : stripScalarWeight n U t 2 = (U^((2 + (2*a)) : ℝ) + (t^((-2 + n) : ℝ)*U^((-1/2) : ℝ))) := by
    dsimp [stripScalarWeight, stripRadiusWeight, a, h]
    norm_num only [Nat.cast_ofNat, ↓reduceIte, mul_one, one_mul, add_zero]
    ring_nf
  have hexpand : stripRadiusWeight n U t 2 * stripScalarWeight n U t 2 / D^4 =
      (((U^((3 + (2*a)) : ℝ))*(U^((2 + (2*a)) : ℝ)))/D^4) + (((U^((3 + (2*a)) : ℝ))*((t^((-2 + n) : ℝ)*U^((-1/2) : ℝ))))/D^4) + ((((t^((-1 + n + (-1*n*(1/h))) : ℝ)*U^(h : ℝ)))*(U^((2 + (2*a)) : ℝ)))/D^4) + ((((t^((-1 + n + (-1*n*(1/h))) : ℝ)*U^(h : ℝ)))*((t^((-2 + n) : ℝ)*U^((-1/2) : ℝ))))/D^4) + (((t^((-2 + (2*n)) : ℝ))*(U^((2 + (2*a)) : ℝ)))/D^4) + (((t^((-2 + (2*n)) : ℝ))*((t^((-2 + n) : ℝ)*U^((-1/2) : ℝ))))/D^4) := by
    rw [z2, w2]
    ring
  change stripRadiusWeight n U t 2 * stripScalarWeight n U t 2 / D^4 ≤ U^(-(3 : ℝ)) + 5*t^((1 : ℝ)/2)*U^(-radialCost n 3)
  rw [hexpand]
  linarith [e3, e4, e5, e6, e7, e8]

/-- Graph node RIIE2-M (review C4): scalar order-three quotient group 3. -/
private theorem scalar_majorant3_group2 {n U t : ℝ} (hn : 4 ≤ n)
    (hU : 0 < U) (hU1 : U ≤ 1) (ht : 0 < t) (ht1 : t ≤ 1) :
    let D := U^(3-1/(2*n))+t^(2*n-1)
    stripRadiusWeight n U t 3 * stripScalarWeight n U t 1 / D^4 ≤ U^(-(3 : ℝ)) + 5*t^((1 : ℝ)/2)*U^(-radialCost n 3) := by
  dsimp only
  let a := 1-1/(2*n)
  let h := 3-1/(2*n)
  let D := U^h+t^(2*n-1)
  have e9 : ((U^((4 + (3*a)) : ℝ))*(U^((1 + a) : ℝ)))/D^4 ≤ U^(-(3 : ℝ)) := by
    calc
      _ = t^((0 + 0) : ℝ)*U^(((4 + (3*a)) + (1 + a)) : ℝ)/D^4 := by
        simp only [Real.rpow_add ht, Real.rpow_add hU, Real.rpow_zero] <;> ring
      _ = t^(0 : ℝ)*U^((5 + (4*a)) : ℝ)/D^4 := by
        congr 2 <;> ring
      _ ≤ _ := by
        simp only [Real.rpow_zero, one_mul]
        apply pure_scalar_monomial_bound hU hU1 (show 0 ≤ t^(2*n-1) by positivity)
        dsimp [a, h]
        ring_nf
        norm_num
  have e10 : ((U^((4 + (3*a)) : ℝ))*((t^((-1 + n) : ℝ)*U^((-1/2) : ℝ))))/D^4 ≤ t^((1 : ℝ)/2)*U^(-radialCost n 3) := by
    obtain ⟨hp, hcap, hcost⟩ := scalar_quotient_exponents hn
      (3, (-1 + n), ((7/2) + (3*a)), 4) (by simp [a, h])
    have hm := scalar_monomial_bound hn hU hU1 ht.le ht1 hp hcap hcost
    calc
      _ = t^((0 + (-1 + n)) : ℝ)*U^(((4 + (3*a)) + (-1/2)) : ℝ)/D^4 := by
        simp only [Real.rpow_add ht, Real.rpow_add hU, Real.rpow_zero] <;> ring
      _ = t^((-1 + n) : ℝ)*U^(((7/2) + (3*a)) : ℝ)/D^4 := by
        congr 2 <;> ring
      _ ≤ _ := by simpa only [D, h, Real.rpow_ofNat, Real.rpow_one, pow_one] using hm
  have e11 : (((t^((-2 + n + (-1*n*(1/h))) : ℝ)*U^(h : ℝ)))*(U^((1 + a) : ℝ)))/D^4 ≤ t^((1 : ℝ)/2)*U^(-radialCost n 3) := by
    obtain ⟨hp, hcap, hcost⟩ := scalar_quotient_exponents hn
      (3, (-2 + n + (-1*n*(1/h))), (1 + a + h), 4) (by simp [a, h])
    have hm := scalar_monomial_bound hn hU hU1 ht.le ht1 hp hcap hcost
    calc
      _ = t^(((-2 + n + (-1*n*(1/h))) + 0) : ℝ)*U^((h + (1 + a)) : ℝ)/D^4 := by
        simp only [Real.rpow_add ht, Real.rpow_add hU, Real.rpow_zero] <;> ring
      _ = t^((-2 + n + (-1*n*(1/h))) : ℝ)*U^((1 + a + h) : ℝ)/D^4 := by
        congr 2 <;> ring
      _ ≤ _ := by simpa only [D, h, Real.rpow_ofNat, Real.rpow_one, pow_one] using hm
  have e12 : (((t^((-2 + n + (-1*n*(1/h))) : ℝ)*U^(h : ℝ)))*((t^((-1 + n) : ℝ)*U^((-1/2) : ℝ))))/D^4 ≤ t^((1 : ℝ)/2)*U^(-radialCost n 3) := by
    obtain ⟨hp, hcap, hcost⟩ := scalar_quotient_exponents hn
      (3, (-3 + (2*n) + (-1*n*(1/h))), ((-1/2) + h), 4) (by simp [a, h])
    have hm := scalar_monomial_bound hn hU hU1 ht.le ht1 hp hcap hcost
    calc
      _ = t^(((-2 + n + (-1*n*(1/h))) + (-1 + n)) : ℝ)*U^((h + (-1/2)) : ℝ)/D^4 := by
        simp only [Real.rpow_add ht, Real.rpow_add hU, Real.rpow_zero] <;> ring
      _ = t^((-3 + (2*n) + (-1*n*(1/h))) : ℝ)*U^(((-1/2) + h) : ℝ)/D^4 := by
        congr 2 <;> ring
      _ ≤ _ := by simpa only [D, h, Real.rpow_ofNat, Real.rpow_one, pow_one] using hm
  have e13 : ((t^((-3 + (2*n)) : ℝ))*(U^((1 + a) : ℝ)))/D^4 ≤ t^((1 : ℝ)/2)*U^(-radialCost n 3) := by
    obtain ⟨hp, hcap, hcost⟩ := scalar_quotient_exponents hn
      (3, (-3 + (2*n)), (1 + a), 4) (by simp [a, h])
    have hm := scalar_monomial_bound hn hU hU1 ht.le ht1 hp hcap hcost
    calc
      _ = t^(((-3 + (2*n)) + 0) : ℝ)*U^((0 + (1 + a)) : ℝ)/D^4 := by
        simp only [Real.rpow_add ht, Real.rpow_add hU, Real.rpow_zero] <;> ring
      _ = t^((-3 + (2*n)) : ℝ)*U^((1 + a) : ℝ)/D^4 := by
        congr 2 <;> ring
      _ ≤ _ := by simpa only [D, h, Real.rpow_ofNat, Real.rpow_one, pow_one] using hm
  have e14 : ((t^((-3 + (2*n)) : ℝ))*((t^((-1 + n) : ℝ)*U^((-1/2) : ℝ))))/D^4 ≤ t^((1 : ℝ)/2)*U^(-radialCost n 3) := by
    obtain ⟨hp, hcap, hcost⟩ := scalar_quotient_exponents hn
      (3, (-4 + (3*n)), (-1/2), 4) (by simp [a, h])
    have hm := scalar_monomial_bound hn hU hU1 ht.le ht1 hp hcap hcost
    calc
      _ = t^(((-3 + (2*n)) + (-1 + n)) : ℝ)*U^((0 + (-1/2)) : ℝ)/D^4 := by
        simp only [Real.rpow_add ht, Real.rpow_add hU, Real.rpow_zero] <;> ring
      _ = t^((-4 + (3*n)) : ℝ)*U^((-1/2) : ℝ)/D^4 := by
        congr 2 <;> ring
      _ ≤ _ := by simpa only [D, h, Real.rpow_ofNat, Real.rpow_one, pow_one] using hm
  have z3 : stripRadiusWeight n U t 3 = (U^((4 + (3*a)) : ℝ) + (t^((-2 + n + (-1*n*(1/h))) : ℝ)*U^(h : ℝ)) + t^((-3 + (2*n)) : ℝ)) := by
    dsimp [stripScalarWeight, stripRadiusWeight, a, h]
    norm_num only [Nat.cast_ofNat, ↓reduceIte, mul_one, one_mul, add_zero]
    ring_nf
  have w1 : stripScalarWeight n U t 1 = (U^((1 + a) : ℝ) + (t^((-1 + n) : ℝ)*U^((-1/2) : ℝ))) := by
    dsimp [stripScalarWeight, stripRadiusWeight, a, h]
    norm_num only [Nat.cast_ofNat, ↓reduceIte, mul_one, one_mul, add_zero]
    ring_nf
  have hexpand : stripRadiusWeight n U t 3 * stripScalarWeight n U t 1 / D^4 =
      (((U^((4 + (3*a)) : ℝ))*(U^((1 + a) : ℝ)))/D^4) + (((U^((4 + (3*a)) : ℝ))*((t^((-1 + n) : ℝ)*U^((-1/2) : ℝ))))/D^4) + ((((t^((-2 + n + (-1*n*(1/h))) : ℝ)*U^(h : ℝ)))*(U^((1 + a) : ℝ)))/D^4) + ((((t^((-2 + n + (-1*n*(1/h))) : ℝ)*U^(h : ℝ)))*((t^((-1 + n) : ℝ)*U^((-1/2) : ℝ))))/D^4) + (((t^((-3 + (2*n)) : ℝ))*(U^((1 + a) : ℝ)))/D^4) + (((t^((-3 + (2*n)) : ℝ))*((t^((-1 + n) : ℝ)*U^((-1/2) : ℝ))))/D^4) := by
    rw [z3, w1]
    ring
  change stripRadiusWeight n U t 3 * stripScalarWeight n U t 1 / D^4 ≤ U^(-(3 : ℝ)) + 5*t^((1 : ℝ)/2)*U^(-radialCost n 3)
  rw [hexpand]
  linarith [e9, e10, e11, e12, e13, e14]

/-- Graph node RIIE2-M (review C4): scalar order-three quotient group 4. -/
private theorem scalar_majorant3_group3 {n U t : ℝ} (hn : 4 ≤ n)
    (hU : 0 < U) (hU1 : U ≤ 1) (ht : 0 < t) (ht1 : t ≤ 1) :
    let D := U^(3-1/(2*n))+t^(2*n-1)
    (stripRadiusWeight n U t 2)^2 * stripScalarWeight n U t 1 / D^5 ≤ U^(-(3 : ℝ)) + 17*t^((1 : ℝ)/2)*U^(-radialCost n 3) := by
  dsimp only
  let a := 1-1/(2*n)
  let h := 3-1/(2*n)
  let D := U^h+t^(2*n-1)
  have e15 : ((U^((3 + (2*a)) : ℝ))*(U^((3 + (2*a)) : ℝ))*(U^((1 + a) : ℝ)))/D^5 ≤ U^(-(3 : ℝ)) := by
    calc
      _ = t^((0 + 0 + 0) : ℝ)*U^(((3 + (2*a)) + (3 + (2*a)) + (1 + a)) : ℝ)/D^5 := by
        simp only [Real.rpow_add ht, Real.rpow_add hU, Real.rpow_zero] <;> ring
      _ = t^(0 : ℝ)*U^((7 + (5*a)) : ℝ)/D^5 := by
        congr 2 <;> ring
      _ ≤ _ := by
        simp only [Real.rpow_zero, one_mul]
        apply pure_scalar_monomial_bound hU hU1 (show 0 ≤ t^(2*n-1) by positivity)
        dsimp [a, h]
        ring_nf
        norm_num
  have e16 : ((U^((3 + (2*a)) : ℝ))*(U^((3 + (2*a)) : ℝ))*((t^((-1 + n) : ℝ)*U^((-1/2) : ℝ))))/D^5 ≤ t^((1 : ℝ)/2)*U^(-radialCost n 3) := by
    obtain ⟨hp, hcap, hcost⟩ := scalar_quotient_exponents hn
      (3, (-1 + n), ((11/2) + (4*a)), 5) (by simp [a, h])
    have hm := scalar_monomial_bound hn hU hU1 ht.le ht1 hp hcap hcost
    calc
      _ = t^((0 + 0 + (-1 + n)) : ℝ)*U^(((3 + (2*a)) + (3 + (2*a)) + (-1/2)) : ℝ)/D^5 := by
        simp only [Real.rpow_add ht, Real.rpow_add hU, Real.rpow_zero] <;> ring
      _ = t^((-1 + n) : ℝ)*U^(((11/2) + (4*a)) : ℝ)/D^5 := by
        congr 2 <;> ring
      _ ≤ _ := by simpa only [D, h, Real.rpow_ofNat, Real.rpow_one, pow_one] using hm
  have e17 : ((U^((3 + (2*a)) : ℝ))*((t^((-1 + n + (-1*n*(1/h))) : ℝ)*U^(h : ℝ)))*(U^((1 + a) : ℝ)))/D^5 ≤ t^((1 : ℝ)/2)*U^(-radialCost n 3) := by
    obtain ⟨hp, hcap, hcost⟩ := scalar_quotient_exponents hn
      (3, (-1 + n + (-1*n*(1/h))), (4 + h + (3*a)), 5) (by simp [a, h])
    have hm := scalar_monomial_bound hn hU hU1 ht.le ht1 hp hcap hcost
    calc
      _ = t^((0 + (-1 + n + (-1*n*(1/h))) + 0) : ℝ)*U^(((3 + (2*a)) + h + (1 + a)) : ℝ)/D^5 := by
        simp only [Real.rpow_add ht, Real.rpow_add hU, Real.rpow_zero] <;> ring
      _ = t^((-1 + n + (-1*n*(1/h))) : ℝ)*U^((4 + h + (3*a)) : ℝ)/D^5 := by
        congr 2 <;> ring
      _ ≤ _ := by simpa only [D, h, Real.rpow_ofNat, Real.rpow_one, pow_one] using hm
  have e18 : ((U^((3 + (2*a)) : ℝ))*((t^((-1 + n + (-1*n*(1/h))) : ℝ)*U^(h : ℝ)))*((t^((-1 + n) : ℝ)*U^((-1/2) : ℝ))))/D^5 ≤ t^((1 : ℝ)/2)*U^(-radialCost n 3) := by
    obtain ⟨hp, hcap, hcost⟩ := scalar_quotient_exponents hn
      (3, (-2 + (2*n) + (-1*n*(1/h))), ((5/2) + h + (2*a)), 5) (by simp [a, h])
    have hm := scalar_monomial_bound hn hU hU1 ht.le ht1 hp hcap hcost
    calc
      _ = t^((0 + (-1 + n + (-1*n*(1/h))) + (-1 + n)) : ℝ)*U^(((3 + (2*a)) + h + (-1/2)) : ℝ)/D^5 := by
        simp only [Real.rpow_add ht, Real.rpow_add hU, Real.rpow_zero] <;> ring
      _ = t^((-2 + (2*n) + (-1*n*(1/h))) : ℝ)*U^(((5/2) + h + (2*a)) : ℝ)/D^5 := by
        congr 2 <;> ring
      _ ≤ _ := by simpa only [D, h, Real.rpow_ofNat, Real.rpow_one, pow_one] using hm
  have e19 : ((U^((3 + (2*a)) : ℝ))*(t^((-2 + (2*n)) : ℝ))*(U^((1 + a) : ℝ)))/D^5 ≤ t^((1 : ℝ)/2)*U^(-radialCost n 3) := by
    obtain ⟨hp, hcap, hcost⟩ := scalar_quotient_exponents hn
      (3, (-2 + (2*n)), (4 + (3*a)), 5) (by simp [a, h])
    have hm := scalar_monomial_bound hn hU hU1 ht.le ht1 hp hcap hcost
    calc
      _ = t^((0 + (-2 + (2*n)) + 0) : ℝ)*U^(((3 + (2*a)) + 0 + (1 + a)) : ℝ)/D^5 := by
        simp only [Real.rpow_add ht, Real.rpow_add hU, Real.rpow_zero] <;> ring
      _ = t^((-2 + (2*n)) : ℝ)*U^((4 + (3*a)) : ℝ)/D^5 := by
        congr 2 <;> ring
      _ ≤ _ := by simpa only [D, h, Real.rpow_ofNat, Real.rpow_one, pow_one] using hm
  have e20 : ((U^((3 + (2*a)) : ℝ))*(t^((-2 + (2*n)) : ℝ))*((t^((-1 + n) : ℝ)*U^((-1/2) : ℝ))))/D^5 ≤ t^((1 : ℝ)/2)*U^(-radialCost n 3) := by
    obtain ⟨hp, hcap, hcost⟩ := scalar_quotient_exponents hn
      (3, (-3 + (3*n)), ((5/2) + (2*a)), 5) (by simp [a, h])
    have hm := scalar_monomial_bound hn hU hU1 ht.le ht1 hp hcap hcost
    calc
      _ = t^((0 + (-2 + (2*n)) + (-1 + n)) : ℝ)*U^(((3 + (2*a)) + 0 + (-1/2)) : ℝ)/D^5 := by
        simp only [Real.rpow_add ht, Real.rpow_add hU, Real.rpow_zero] <;> ring
      _ = t^((-3 + (3*n)) : ℝ)*U^(((5/2) + (2*a)) : ℝ)/D^5 := by
        congr 2 <;> ring
      _ ≤ _ := by simpa only [D, h, Real.rpow_ofNat, Real.rpow_one, pow_one] using hm
  have e21 : (((t^((-1 + n + (-1*n*(1/h))) : ℝ)*U^(h : ℝ)))*(U^((3 + (2*a)) : ℝ))*(U^((1 + a) : ℝ)))/D^5 ≤ t^((1 : ℝ)/2)*U^(-radialCost n 3) := by
    obtain ⟨hp, hcap, hcost⟩ := scalar_quotient_exponents hn
      (3, (-1 + n + (-1*n*(1/h))), (4 + h + (3*a)), 5) (by simp [a, h])
    have hm := scalar_monomial_bound hn hU hU1 ht.le ht1 hp hcap hcost
    calc
      _ = t^(((-1 + n + (-1*n*(1/h))) + 0 + 0) : ℝ)*U^((h + (3 + (2*a)) + (1 + a)) : ℝ)/D^5 := by
        simp only [Real.rpow_add ht, Real.rpow_add hU, Real.rpow_zero] <;> ring
      _ = t^((-1 + n + (-1*n*(1/h))) : ℝ)*U^((4 + h + (3*a)) : ℝ)/D^5 := by
        congr 2 <;> ring
      _ ≤ _ := by simpa only [D, h, Real.rpow_ofNat, Real.rpow_one, pow_one] using hm
  have e22 : (((t^((-1 + n + (-1*n*(1/h))) : ℝ)*U^(h : ℝ)))*(U^((3 + (2*a)) : ℝ))*((t^((-1 + n) : ℝ)*U^((-1/2) : ℝ))))/D^5 ≤ t^((1 : ℝ)/2)*U^(-radialCost n 3) := by
    obtain ⟨hp, hcap, hcost⟩ := scalar_quotient_exponents hn
      (3, (-2 + (2*n) + (-1*n*(1/h))), ((5/2) + h + (2*a)), 5) (by simp [a, h])
    have hm := scalar_monomial_bound hn hU hU1 ht.le ht1 hp hcap hcost
    calc
      _ = t^(((-1 + n + (-1*n*(1/h))) + 0 + (-1 + n)) : ℝ)*U^((h + (3 + (2*a)) + (-1/2)) : ℝ)/D^5 := by
        simp only [Real.rpow_add ht, Real.rpow_add hU, Real.rpow_zero] <;> ring
      _ = t^((-2 + (2*n) + (-1*n*(1/h))) : ℝ)*U^(((5/2) + h + (2*a)) : ℝ)/D^5 := by
        congr 2 <;> ring
      _ ≤ _ := by simpa only [D, h, Real.rpow_ofNat, Real.rpow_one, pow_one] using hm
  have e23 : (((t^((-1 + n + (-1*n*(1/h))) : ℝ)*U^(h : ℝ)))*((t^((-1 + n + (-1*n*(1/h))) : ℝ)*U^(h : ℝ)))*(U^((1 + a) : ℝ)))/D^5 ≤ t^((1 : ℝ)/2)*U^(-radialCost n 3) := by
    obtain ⟨hp, hcap, hcost⟩ := scalar_quotient_exponents hn
      (3, (-2 + (2*n) + (-2*n*(1/h))), (1 + a + (2*h)), 5) (by simp [a, h])
    have hm := scalar_monomial_bound hn hU hU1 ht.le ht1 hp hcap hcost
    calc
      _ = t^(((-1 + n + (-1*n*(1/h))) + (-1 + n + (-1*n*(1/h))) + 0) : ℝ)*U^((h + h + (1 + a)) : ℝ)/D^5 := by
        simp only [Real.rpow_add ht, Real.rpow_add hU, Real.rpow_zero] <;> ring
      _ = t^((-2 + (2*n) + (-2*n*(1/h))) : ℝ)*U^((1 + a + (2*h)) : ℝ)/D^5 := by
        congr 2 <;> ring
      _ ≤ _ := by simpa only [D, h, Real.rpow_ofNat, Real.rpow_one, pow_one] using hm
  have e24 : (((t^((-1 + n + (-1*n*(1/h))) : ℝ)*U^(h : ℝ)))*((t^((-1 + n + (-1*n*(1/h))) : ℝ)*U^(h : ℝ)))*((t^((-1 + n) : ℝ)*U^((-1/2) : ℝ))))/D^5 ≤ t^((1 : ℝ)/2)*U^(-radialCost n 3) := by
    obtain ⟨hp, hcap, hcost⟩ := scalar_quotient_exponents hn
      (3, (-3 + (3*n) + (-2*n*(1/h))), ((-1/2) + (2*h)), 5) (by simp [a, h])
    have hm := scalar_monomial_bound hn hU hU1 ht.le ht1 hp hcap hcost
    calc
      _ = t^(((-1 + n + (-1*n*(1/h))) + (-1 + n + (-1*n*(1/h))) + (-1 + n)) : ℝ)*U^((h + h + (-1/2)) : ℝ)/D^5 := by
        simp only [Real.rpow_add ht, Real.rpow_add hU, Real.rpow_zero] <;> ring
      _ = t^((-3 + (3*n) + (-2*n*(1/h))) : ℝ)*U^(((-1/2) + (2*h)) : ℝ)/D^5 := by
        congr 2 <;> ring
      _ ≤ _ := by simpa only [D, h, Real.rpow_ofNat, Real.rpow_one, pow_one] using hm
  have e25 : (((t^((-1 + n + (-1*n*(1/h))) : ℝ)*U^(h : ℝ)))*(t^((-2 + (2*n)) : ℝ))*(U^((1 + a) : ℝ)))/D^5 ≤ t^((1 : ℝ)/2)*U^(-radialCost n 3) := by
    obtain ⟨hp, hcap, hcost⟩ := scalar_quotient_exponents hn
      (3, (-3 + (3*n) + (-1*n*(1/h))), (1 + a + h), 5) (by simp [a, h])
    have hm := scalar_monomial_bound hn hU hU1 ht.le ht1 hp hcap hcost
    calc
      _ = t^(((-1 + n + (-1*n*(1/h))) + (-2 + (2*n)) + 0) : ℝ)*U^((h + 0 + (1 + a)) : ℝ)/D^5 := by
        simp only [Real.rpow_add ht, Real.rpow_add hU, Real.rpow_zero] <;> ring
      _ = t^((-3 + (3*n) + (-1*n*(1/h))) : ℝ)*U^((1 + a + h) : ℝ)/D^5 := by
        congr 2 <;> ring
      _ ≤ _ := by simpa only [D, h, Real.rpow_ofNat, Real.rpow_one, pow_one] using hm
  have e26 : (((t^((-1 + n + (-1*n*(1/h))) : ℝ)*U^(h : ℝ)))*(t^((-2 + (2*n)) : ℝ))*((t^((-1 + n) : ℝ)*U^((-1/2) : ℝ))))/D^5 ≤ t^((1 : ℝ)/2)*U^(-radialCost n 3) := by
    obtain ⟨hp, hcap, hcost⟩ := scalar_quotient_exponents hn
      (3, (-4 + (4*n) + (-1*n*(1/h))), ((-1/2) + h), 5) (by simp [a, h])
    have hm := scalar_monomial_bound hn hU hU1 ht.le ht1 hp hcap hcost
    calc
      _ = t^(((-1 + n + (-1*n*(1/h))) + (-2 + (2*n)) + (-1 + n)) : ℝ)*U^((h + 0 + (-1/2)) : ℝ)/D^5 := by
        simp only [Real.rpow_add ht, Real.rpow_add hU, Real.rpow_zero] <;> ring
      _ = t^((-4 + (4*n) + (-1*n*(1/h))) : ℝ)*U^(((-1/2) + h) : ℝ)/D^5 := by
        congr 2 <;> ring
      _ ≤ _ := by simpa only [D, h, Real.rpow_ofNat, Real.rpow_one, pow_one] using hm
  have e27 : ((t^((-2 + (2*n)) : ℝ))*(U^((3 + (2*a)) : ℝ))*(U^((1 + a) : ℝ)))/D^5 ≤ t^((1 : ℝ)/2)*U^(-radialCost n 3) := by
    obtain ⟨hp, hcap, hcost⟩ := scalar_quotient_exponents hn
      (3, (-2 + (2*n)), (4 + (3*a)), 5) (by simp [a, h])
    have hm := scalar_monomial_bound hn hU hU1 ht.le ht1 hp hcap hcost
    calc
      _ = t^(((-2 + (2*n)) + 0 + 0) : ℝ)*U^((0 + (3 + (2*a)) + (1 + a)) : ℝ)/D^5 := by
        simp only [Real.rpow_add ht, Real.rpow_add hU, Real.rpow_zero] <;> ring
      _ = t^((-2 + (2*n)) : ℝ)*U^((4 + (3*a)) : ℝ)/D^5 := by
        congr 2 <;> ring
      _ ≤ _ := by simpa only [D, h, Real.rpow_ofNat, Real.rpow_one, pow_one] using hm
  have e28 : ((t^((-2 + (2*n)) : ℝ))*(U^((3 + (2*a)) : ℝ))*((t^((-1 + n) : ℝ)*U^((-1/2) : ℝ))))/D^5 ≤ t^((1 : ℝ)/2)*U^(-radialCost n 3) := by
    obtain ⟨hp, hcap, hcost⟩ := scalar_quotient_exponents hn
      (3, (-3 + (3*n)), ((5/2) + (2*a)), 5) (by simp [a, h])
    have hm := scalar_monomial_bound hn hU hU1 ht.le ht1 hp hcap hcost
    calc
      _ = t^(((-2 + (2*n)) + 0 + (-1 + n)) : ℝ)*U^((0 + (3 + (2*a)) + (-1/2)) : ℝ)/D^5 := by
        simp only [Real.rpow_add ht, Real.rpow_add hU, Real.rpow_zero] <;> ring
      _ = t^((-3 + (3*n)) : ℝ)*U^(((5/2) + (2*a)) : ℝ)/D^5 := by
        congr 2 <;> ring
      _ ≤ _ := by simpa only [D, h, Real.rpow_ofNat, Real.rpow_one, pow_one] using hm
  have e29 : ((t^((-2 + (2*n)) : ℝ))*((t^((-1 + n + (-1*n*(1/h))) : ℝ)*U^(h : ℝ)))*(U^((1 + a) : ℝ)))/D^5 ≤ t^((1 : ℝ)/2)*U^(-radialCost n 3) := by
    obtain ⟨hp, hcap, hcost⟩ := scalar_quotient_exponents hn
      (3, (-3 + (3*n) + (-1*n*(1/h))), (1 + a + h), 5) (by simp [a, h])
    have hm := scalar_monomial_bound hn hU hU1 ht.le ht1 hp hcap hcost
    calc
      _ = t^(((-2 + (2*n)) + (-1 + n + (-1*n*(1/h))) + 0) : ℝ)*U^((0 + h + (1 + a)) : ℝ)/D^5 := by
        simp only [Real.rpow_add ht, Real.rpow_add hU, Real.rpow_zero] <;> ring
      _ = t^((-3 + (3*n) + (-1*n*(1/h))) : ℝ)*U^((1 + a + h) : ℝ)/D^5 := by
        congr 2 <;> ring
      _ ≤ _ := by simpa only [D, h, Real.rpow_ofNat, Real.rpow_one, pow_one] using hm
  have e30 : ((t^((-2 + (2*n)) : ℝ))*((t^((-1 + n + (-1*n*(1/h))) : ℝ)*U^(h : ℝ)))*((t^((-1 + n) : ℝ)*U^((-1/2) : ℝ))))/D^5 ≤ t^((1 : ℝ)/2)*U^(-radialCost n 3) := by
    obtain ⟨hp, hcap, hcost⟩ := scalar_quotient_exponents hn
      (3, (-4 + (4*n) + (-1*n*(1/h))), ((-1/2) + h), 5) (by simp [a, h])
    have hm := scalar_monomial_bound hn hU hU1 ht.le ht1 hp hcap hcost
    calc
      _ = t^(((-2 + (2*n)) + (-1 + n + (-1*n*(1/h))) + (-1 + n)) : ℝ)*U^((0 + h + (-1/2)) : ℝ)/D^5 := by
        simp only [Real.rpow_add ht, Real.rpow_add hU, Real.rpow_zero] <;> ring
      _ = t^((-4 + (4*n) + (-1*n*(1/h))) : ℝ)*U^(((-1/2) + h) : ℝ)/D^5 := by
        congr 2 <;> ring
      _ ≤ _ := by simpa only [D, h, Real.rpow_ofNat, Real.rpow_one, pow_one] using hm
  have e31 : ((t^((-2 + (2*n)) : ℝ))*(t^((-2 + (2*n)) : ℝ))*(U^((1 + a) : ℝ)))/D^5 ≤ t^((1 : ℝ)/2)*U^(-radialCost n 3) := by
    obtain ⟨hp, hcap, hcost⟩ := scalar_quotient_exponents hn
      (3, (-4 + (4*n)), (1 + a), 5) (by simp [a, h])
    have hm := scalar_monomial_bound hn hU hU1 ht.le ht1 hp hcap hcost
    calc
      _ = t^(((-2 + (2*n)) + (-2 + (2*n)) + 0) : ℝ)*U^((0 + 0 + (1 + a)) : ℝ)/D^5 := by
        simp only [Real.rpow_add ht, Real.rpow_add hU, Real.rpow_zero] <;> ring
      _ = t^((-4 + (4*n)) : ℝ)*U^((1 + a) : ℝ)/D^5 := by
        congr 2 <;> ring
      _ ≤ _ := by simpa only [D, h, Real.rpow_ofNat, Real.rpow_one, pow_one] using hm
  have e32 : ((t^((-2 + (2*n)) : ℝ))*(t^((-2 + (2*n)) : ℝ))*((t^((-1 + n) : ℝ)*U^((-1/2) : ℝ))))/D^5 ≤ t^((1 : ℝ)/2)*U^(-radialCost n 3) := by
    obtain ⟨hp, hcap, hcost⟩ := scalar_quotient_exponents hn
      (3, (-5 + (5*n)), (-1/2), 5) (by simp [a, h])
    have hm := scalar_monomial_bound hn hU hU1 ht.le ht1 hp hcap hcost
    calc
      _ = t^(((-2 + (2*n)) + (-2 + (2*n)) + (-1 + n)) : ℝ)*U^((0 + 0 + (-1/2)) : ℝ)/D^5 := by
        simp only [Real.rpow_add ht, Real.rpow_add hU, Real.rpow_zero] <;> ring
      _ = t^((-5 + (5*n)) : ℝ)*U^((-1/2) : ℝ)/D^5 := by
        congr 2 <;> ring
      _ ≤ _ := by simpa only [D, h, Real.rpow_ofNat, Real.rpow_one, pow_one] using hm
  have z2 : stripRadiusWeight n U t 2 = (U^((3 + (2*a)) : ℝ) + (t^((-1 + n + (-1*n*(1/h))) : ℝ)*U^(h : ℝ)) + t^((-2 + (2*n)) : ℝ)) := by
    dsimp [stripScalarWeight, stripRadiusWeight, a, h]
    norm_num only [Nat.cast_ofNat, ↓reduceIte, mul_one, one_mul, add_zero]
    ring_nf
  have w1 : stripScalarWeight n U t 1 = (U^((1 + a) : ℝ) + (t^((-1 + n) : ℝ)*U^((-1/2) : ℝ))) := by
    dsimp [stripScalarWeight, stripRadiusWeight, a, h]
    norm_num only [Nat.cast_ofNat, ↓reduceIte, mul_one, one_mul, add_zero]
    ring_nf
  have hexpand : (stripRadiusWeight n U t 2)^2 * stripScalarWeight n U t 1 / D^5 =
      (((U^((3 + (2*a)) : ℝ))*(U^((3 + (2*a)) : ℝ))*(U^((1 + a) : ℝ)))/D^5) + (((U^((3 + (2*a)) : ℝ))*(U^((3 + (2*a)) : ℝ))*((t^((-1 + n) : ℝ)*U^((-1/2) : ℝ))))/D^5) + (((U^((3 + (2*a)) : ℝ))*((t^((-1 + n + (-1*n*(1/h))) : ℝ)*U^(h : ℝ)))*(U^((1 + a) : ℝ)))/D^5) + (((U^((3 + (2*a)) : ℝ))*((t^((-1 + n + (-1*n*(1/h))) : ℝ)*U^(h : ℝ)))*((t^((-1 + n) : ℝ)*U^((-1/2) : ℝ))))/D^5) + (((U^((3 + (2*a)) : ℝ))*(t^((-2 + (2*n)) : ℝ))*(U^((1 + a) : ℝ)))/D^5) + (((U^((3 + (2*a)) : ℝ))*(t^((-2 + (2*n)) : ℝ))*((t^((-1 + n) : ℝ)*U^((-1/2) : ℝ))))/D^5) + ((((t^((-1 + n + (-1*n*(1/h))) : ℝ)*U^(h : ℝ)))*(U^((3 + (2*a)) : ℝ))*(U^((1 + a) : ℝ)))/D^5) + ((((t^((-1 + n + (-1*n*(1/h))) : ℝ)*U^(h : ℝ)))*(U^((3 + (2*a)) : ℝ))*((t^((-1 + n) : ℝ)*U^((-1/2) : ℝ))))/D^5) + ((((t^((-1 + n + (-1*n*(1/h))) : ℝ)*U^(h : ℝ)))*((t^((-1 + n + (-1*n*(1/h))) : ℝ)*U^(h : ℝ)))*(U^((1 + a) : ℝ)))/D^5) + ((((t^((-1 + n + (-1*n*(1/h))) : ℝ)*U^(h : ℝ)))*((t^((-1 + n + (-1*n*(1/h))) : ℝ)*U^(h : ℝ)))*((t^((-1 + n) : ℝ)*U^((-1/2) : ℝ))))/D^5) + ((((t^((-1 + n + (-1*n*(1/h))) : ℝ)*U^(h : ℝ)))*(t^((-2 + (2*n)) : ℝ))*(U^((1 + a) : ℝ)))/D^5) + ((((t^((-1 + n + (-1*n*(1/h))) : ℝ)*U^(h : ℝ)))*(t^((-2 + (2*n)) : ℝ))*((t^((-1 + n) : ℝ)*U^((-1/2) : ℝ))))/D^5) + (((t^((-2 + (2*n)) : ℝ))*(U^((3 + (2*a)) : ℝ))*(U^((1 + a) : ℝ)))/D^5) + (((t^((-2 + (2*n)) : ℝ))*(U^((3 + (2*a)) : ℝ))*((t^((-1 + n) : ℝ)*U^((-1/2) : ℝ))))/D^5) + (((t^((-2 + (2*n)) : ℝ))*((t^((-1 + n + (-1*n*(1/h))) : ℝ)*U^(h : ℝ)))*(U^((1 + a) : ℝ)))/D^5) + (((t^((-2 + (2*n)) : ℝ))*((t^((-1 + n + (-1*n*(1/h))) : ℝ)*U^(h : ℝ)))*((t^((-1 + n) : ℝ)*U^((-1/2) : ℝ))))/D^5) + (((t^((-2 + (2*n)) : ℝ))*(t^((-2 + (2*n)) : ℝ))*(U^((1 + a) : ℝ)))/D^5) + (((t^((-2 + (2*n)) : ℝ))*(t^((-2 + (2*n)) : ℝ))*((t^((-1 + n) : ℝ)*U^((-1/2) : ℝ))))/D^5) := by
    rw [z2, w1]
    ring
  change (stripRadiusWeight n U t 2)^2 * stripScalarWeight n U t 1 / D^5 ≤ U^(-(3 : ℝ)) + 17*t^((1 : ℝ)/2)*U^(-radialCost n 3)
  rw [hexpand]
  linarith [e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30, e31, e32]

/-- Graph node RIIE2-M (source L.2699–2718; review C4): complete scalar
quotient majorant at radial order 3, with every mixed radius term retained. -/
theorem scalar_majorant_3 {n U t : ℝ} (hn : 4 ≤ n)
    (hU : 0 < U) (hU1 : U ≤ 1) (ht : 0 < t) (ht1 : t ≤ 1) :
    let D := U^(3-1/(2*n))+t^(2*n-1)
    stripScalarWeight n U t 3 / D^3 + 3*stripRadiusWeight n U t 2 * stripScalarWeight n U t 2 / D^4 + stripRadiusWeight n U t 3 * stripScalarWeight n U t 1 / D^4 + 3*(stripRadiusWeight n U t 2)^2 * stripScalarWeight n U t 1 / D^5 ≤ 8*U^(-(3 : ℝ)) + 73*t^((1 : ℝ)/2)*U^(-radialCost n 3) := by
  dsimp only
  have h0 := scalar_majorant3_group0 hn hU hU1 ht ht1
  have h1 := scalar_majorant3_group1 hn hU hU1 ht ht1
  have h2 := scalar_majorant3_group2 hn hU hU1 ht ht1
  have h3 := scalar_majorant3_group3 hn hU hU1 ht ht1
  dsimp only at h0 h1 h2 h3
  linear_combination h0 + 3*h1 + h2 + 3*h3

end CriticalCollapse.RiiEps

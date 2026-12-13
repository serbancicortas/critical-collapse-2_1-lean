module

public import CriticalCollapse.Proofs.RiiEps.ScalarRadial

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set

/-- Graph node RIIE2-M (source L.2718): every outgoing-coordinate
exponent in the endpoint scalar/radius rows is strictly positive. -/
theorem strip_endpoint_exponents {n : ℝ} (hn : 4 ≤ n) :
    0 < n-3 ∧ 0 < 2*n-3 ∧ 0 < n-2-n/(3-1/(2*n)) := by
  have hn0 : 0 < n := by linarith
  have hden : 0 < 6*n-1 := by linarith
  have hid : 3-1/(2*n) = (6*n-1)/(2*n) := by field_simp; ring
  have hd : 0 < 3-1/(2*n) := by rw [hid]; positivity
  have hgap : 0 < (n-2)*(3-1/(2*n))-n := by
    rw [hid]
    apply (sub_pos.mpr ?_)
    rw [← mul_div_assoc]
    apply (lt_div_iff₀ (by positivity : 0 < 2*n)).mpr
    nlinarith [sq_nonneg (n-4)]
  exact ⟨by linarith, by linarith,
    sub_pos.mpr ((div_lt_iff₀ hd).mpr (by nlinarith))⟩

/-- Graph node RIIE2-M (source L.2699–2718), the endpoint rows contain
only the homogeneous U terms. The radius row orders are two and three. -/
theorem strip_weights_zero {n U : ℝ} (hn : 4 ≤ n) :
    (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
      stripScalarWeight n U 0 j = U^((j : ℝ)*(2-1/(2*n)))) ∧
    (∀ j : ℕ, 2 ≤ j → j ≤ 3 →
      stripRadiusWeight n U 0 j = U^((j : ℝ)*(2-1/(2*n))+1)) := by
  obtain ⟨h1,h2,h3⟩ := strip_endpoint_exponents hn
  have he : 1-1/(2*n)+2 = 3-1/(2*n) := by ring
  constructor
  · intro j hj hj3
    have hjr : (j : ℝ) ≤ 3 := by exact_mod_cast hj3
    have hp : n-(j : ℝ) ≠ 0 := ne_of_gt (by linarith : 0 < n-(j : ℝ))
    unfold stripScalarWeight
    dsimp only
    rw [Real.zero_rpow hp, zero_mul, add_zero]
    split_ifs with hj0
    · subst j
      rw [he, Real.zero_rpow (ne_of_gt h3), zero_mul, add_zero]
      congr 1
      ring
    · rw [add_zero]
      congr 1
      ring
  · intro j hj hj3
    have hjr : (j : ℝ) ≤ 3 := by exact_mod_cast hj3
    have hp : 2*n-(j : ℝ) ≠ 0 := ne_of_gt (by linarith : 0 < 2*n-(j : ℝ))
    have hq : n+1-(j : ℝ)-n/(1-1/(2*n)+2) ≠ 0 := by
      rw [he]
      exact ne_of_gt (by linarith)
    unfold stripRadiusWeight
    dsimp only
    rw [Real.zero_rpow hp, Real.zero_rpow hq, mul_zero, add_zero, add_zero]
    congr 1
    ring

/-- Graph node RIIE2-M, scalar clause at w=0: the G rows imply all
three radial estimates without an outgoing-coordinate remainder. -/
theorem scalar_endpoint_bounds_of_rows {n U C : ℝ} {I J : Set ℝ}
    {f r : ℝ → ℝ} {v : ℝ} (hn : 4 ≤ n)
    (hU : 0 < U) (hU1 : U ≤ 1) (hC : 1 ≤ C)
    (hI : UniqueDiffOn ℝ I) (hJ : UniqueDiffOn ℝ J)
    (hv : v ∈ I) (hmap : MapsTo r I J)
    (hf : ContDiffOn ℝ 3 f J) (hr : ContDiffOn ℝ 3 r I)
    (hr1 : U^(3-1/(2*n))/C ≤ derivWithin r I v)
    (hf1 : |derivWithin (f ∘ r) I v| ≤ C*stripScalarWeight n U 0 1)
    (hf2 : |iteratedDerivWithin 2 (f ∘ r) I v| ≤ C*stripScalarWeight n U 0 2)
    (hf3 : |iteratedDerivWithin 3 (f ∘ r) I v| ≤ C*stripScalarWeight n U 0 3)
    (hr2 : |iteratedDerivWithin 2 r I v| ≤ C*stripRadiusWeight n U 0 2)
    (hr3 : |iteratedDerivWithin 3 r I v| ≤ C*stripRadiusWeight n U 0 3) :
    |iteratedDerivWithin 1 f J (r v)| ≤ C^2*U^(-(1 : ℝ)) ∧
    |iteratedDerivWithin 2 f J (r v)| ≤ 2*C^5*U^(-(2 : ℝ)) ∧
    |iteratedDerivWithin 3 f J (r v)| ≤ 8*C^8*U^(-(3 : ℝ)) := by
  obtain ⟨hs,hz⟩ := strip_weights_zero (U := U) hn
  have hd : 0 < U^(3-1/(2*n)) := by positivity
  have hc : 0 < C := by linarith
  have hne : derivWithin r I v ≠ 0 := ((div_pos hd hc).trans_le hr1).ne'
  have hs0 (j : ℕ) : 0 ≤ stripScalarWeight n U 0 j := by
    dsimp [stripScalarWeight]; split_ifs <;> positivity
  have hz0 (j : ℕ) : 0 ≤ stripRadiusWeight n U 0 j := by
    dsimp [stripRadiusWeight]; positivity
  obtain ⟨h1,h2,h3⟩ := scalar_weighted_quotients hC hd hr1
    (hs0 1) (hs0 2) (hs0 3) (hz0 2) (hz0 3) hf1 hf2 hf3 hr2 hr3
  have w1 := hs 1 (by omega) (by omega)
  have w2 := hs 2 (by omega) (by omega)
  have w3 := hs 3 (by omega) (by omega)
  have z2 := hz 2 (by omega) (by omega)
  have z3 := hz 3 (by omega) (by omega)
  rw [w1] at h1
  rw [w1,w2,z2] at h2
  rw [w1,w2,w3,z2,z3] at h3
  norm_num only [Nat.cast_ofNat] at h1 h2 h3
  have hp (j : ℝ) (k : ℕ) (q : ℝ) (hq : q-k*(3-1/(2*n)) = -j) :
      U^q/(U^(3-1/(2*n)))^k = U^(-j) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hU.le, ← Real.rpow_sub hU]
    congr 1
    linarith
  have eq1 : U^(1*(2-1/(2*n))) / U^(3-1/(2*n)) = U^(-(1 : ℝ)) := by
    simpa only [pow_one] using hp 1 1 _ (by norm_num <;> ring)
  have eq2 : U^(2*(2-1/(2*n))) / (U^(3-1/(2*n)))^2 = U^(-(2 : ℝ)) :=
    hp 2 2 _ (by norm_num <;> ring)
  have eq21 : U^(2*(2-1/(2*n))+1)*U^(1*(2-1/(2*n))) /
      (U^(3-1/(2*n)))^3 = U^(-(2 : ℝ)) := by
    rw [← Real.rpow_add hU]
    exact hp 2 3 _ (by norm_num <;> ring)
  have eq3 : U^(3*(2-1/(2*n))) / (U^(3-1/(2*n)))^3 = U^(-(3 : ℝ)) :=
    hp 3 3 _ (by norm_num <;> ring)
  have eq31 : U^(2*(2-1/(2*n))+1)*U^(2*(2-1/(2*n))) /
      (U^(3-1/(2*n)))^4 = U^(-(3 : ℝ)) := by
    rw [← Real.rpow_add hU]
    exact hp 3 4 _ (by norm_num <;> ring)
  have eq32 : U^(3*(2-1/(2*n))+1)*U^(1*(2-1/(2*n))) /
      (U^(3-1/(2*n)))^4 = U^(-(3 : ℝ)) := by
    rw [← Real.rpow_add hU]
    exact hp 3 4 _ (by norm_num <;> ring)
  have eq33 : (U^(2*(2-1/(2*n))+1))^2*U^(1*(2-1/(2*n))) /
      (U^(3-1/(2*n)))^5 = U^(-(3 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hU.le, ← Real.rpow_add hU]
    exact hp 3 5 _ (by norm_num <;> ring)
  have hfv := hf (r v) (hmap hv)
  have hrv := hr v hv
  rw [iteratedDerivWithin_one,
    BondiConv2.radialFirst (hfv.differentiableWithinAt (by norm_num))
      (hrv.differentiableWithinAt (by norm_num)) hmap hne,
    BondiConv2.radialSecond (hfv.of_le (by norm_num)) (hrv.of_le (by norm_num)) hJ hI hv hmap hne,
    BondiConv2.radialThird hfv hrv hJ hI hv hmap hne]
  rw [eq1] at h1
  rw [eq2,eq21] at h2
  have h3' : |iteratedDerivWithin 3 (f ∘ r) I v / derivWithin r I v ^ 3 -
      3*iteratedDerivWithin 2 r I v*iteratedDerivWithin 2 (f ∘ r) I v /
        derivWithin r I v ^ 4 -
      iteratedDerivWithin 3 r I v*derivWithin (f ∘ r) I v / derivWithin r I v ^ 4 +
      3*iteratedDerivWithin 2 r I v ^ 2*derivWithin (f ∘ r) I v /
        derivWithin r I v ^ 5| ≤ C^8*(U^(-(3 : ℝ))+3*U^(-(3 : ℝ))+
          U^(-(3 : ℝ))+3*U^(-(3 : ℝ))) := by
    convert h3 using 1
    rw [show 3*U^(2*(2-1/(2*n))+1)*U^(2*(2-1/(2*n))) /
        (U^(3-1/(2*n)))^4 = 3*(U^(2*(2-1/(2*n))+1)*U^(2*(2-1/(2*n))) /
        (U^(3-1/(2*n)))^4) by ring,
      show 3*(U^(2*(2-1/(2*n))+1))^2*U^(1*(2-1/(2*n))) /
        (U^(3-1/(2*n)))^5 = 3*((U^(2*(2-1/(2*n))+1))^2*U^(1*(2-1/(2*n))) /
        (U^(3-1/(2*n)))^5) by ring,
      eq3,eq31,eq32,eq33]
  exact ⟨h1, by nlinarith [h2], by nlinarith [h3']⟩

/-- Graph node RIIE2-M (source L.2726; review C4): the scalar radial
estimates from all G rows on the closed strip, including its outgoing endpoint. -/
theorem scalar_closed_bounds_of_rows {n U t C : ℝ} {I J : Set ℝ}
    {f r : ℝ → ℝ} {v : ℝ} (hn : 4 ≤ n)
    (hU : 0 < U) (hU1 : U ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hC : 1 ≤ C) (hI : UniqueDiffOn ℝ I) (hJ : UniqueDiffOn ℝ J)
    (hv : v ∈ I) (hmap : MapsTo r I J)
    (hf : ContDiffOn ℝ 3 f J) (hr : ContDiffOn ℝ 3 r I)
    (hr1 : (U^(3-1/(2*n))+t^(2*n-1))/C ≤ derivWithin r I v)
    (hf1 : |derivWithin (f ∘ r) I v| ≤ C*stripScalarWeight n U t 1)
    (hf2 : |iteratedDerivWithin 2 (f ∘ r) I v| ≤ C*stripScalarWeight n U t 2)
    (hf3 : |iteratedDerivWithin 3 (f ∘ r) I v| ≤ C*stripScalarWeight n U t 3)
    (hr2 : |iteratedDerivWithin 2 r I v| ≤ C*stripRadiusWeight n U t 2)
    (hr3 : |iteratedDerivWithin 3 r I v| ≤ C*stripRadiusWeight n U t 3) :
    ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
      |iteratedDerivWithin j f J (r v)| ≤
        74*C^8*(U^(-(j : ℝ))+t^((1 : ℝ)/2)*U^(-3*(j : ℝ))) := by
  have hC2 : C^2 ≤ C^8 := pow_le_pow_right₀ hC (by omega)
  have hC5 : C^5 ≤ C^8 := pow_le_pow_right₀ hC (by omega)
  have hC8 : 0 ≤ C^8 := by positivity
  have hcoeff (e : ℕ) (he : e ≤ 8) (A B a b X : ℝ)
      (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : 0 ≤ a) (hb : 0 ≤ b)
      (ha1 : a ≤ 74) (hb1 : b ≤ 74)
      (hX : X ≤ C^e*(a*A+b*B)) : X ≤ 74*C^8*(A+B) := by
    calc
      X ≤ C^e*(a*A+b*B) := hX
      _ ≤ C^8*(a*A+b*B) := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hC he) (by positivity)
      _ ≤ C^8*(74*(A+B)) := mul_le_mul_of_nonneg_left
        (by nlinarith [mul_le_mul_of_nonneg_right ha1 hA,
          mul_le_mul_of_nonneg_right hb1 hB]) hC8
      _ = _ := by ring
  rcases eq_or_lt_of_le ht with ht0 | ht0
  · subst t
    have hr1' : U^(3-1/(2*n))/C ≤ derivWithin r I v := by
      simpa [Real.zero_rpow (show 2*n-1 ≠ 0 by linarith)] using hr1
    obtain ⟨h1,h2,h3⟩ := scalar_endpoint_bounds_of_rows hn hU hU1 hC hI hJ
      hv hmap hf hr hr1' hf1 hf2 hf3 hr2 hr3
    intro j hj hj3
    simp only [Real.zero_rpow (by norm_num : (1 : ℝ)/2 ≠ 0), zero_mul, add_zero]
    interval_cases j <;> norm_num only [Nat.cast_ofNat]
    · exact h1.trans (mul_le_mul_of_nonneg_right (by nlinarith : C^2 ≤ 74*C^8) (by positivity))
    · exact h2.trans (mul_le_mul_of_nonneg_right (by nlinarith : 2*C^5 ≤ 74*C^8) (by positivity))
    · exact h3.trans (mul_le_mul_of_nonneg_right (by nlinarith : 8*C^8 ≤ 74*C^8) (by positivity))
  · obtain ⟨h1,h2,h3⟩ := scalar_within_bounds_of_rows hn hU hU1 ht0 ht1 hC hI hJ
      hv hmap hf hr hr1 hf1 hf2 hf3 hr2 hr3
    obtain ⟨hk1,hk2,hk3⟩ := radial_cost_bounds hn
    have hk (j : ℝ) (h : radialCost n j ≤ 3*j) :
        t^((1 : ℝ)/2)*U^(-radialCost n j) ≤ t^((1 : ℝ)/2)*U^(-3*j) := by
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hU hU1 (by linarith)) (by positivity)
    have hm1 := hk 1 (by linarith)
    have hm2 := hk 2 (by linarith)
    have hm3 := hk 3 (by linarith)
    intro j hj hj3
    interval_cases j <;> norm_num only [Nat.cast_ofNat]
    · apply hcoeff 2 (by omega) _ _ 1 1 _ (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      simpa only [one_mul, mul_one] using h1.trans
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl hm1) (by positivity))
    · apply hcoeff 5 (by omega) _ _ 2 6 _ (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hh := mul_le_mul_of_nonneg_left hm2 (by norm_num : (0 : ℝ) ≤ 6)
      exact h2.trans (mul_le_mul_of_nonneg_left (by nlinarith only [hh]) (by positivity))
    · apply hcoeff 8 (by omega) _ _ 8 73 _ (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hh := mul_le_mul_of_nonneg_left hm3 (by norm_num : (0 : ℝ) ≤ 73)
      exact h3.trans (mul_le_mul_of_nonneg_left (by nlinarith only [hh]) (by positivity))

end CriticalCollapse.RiiEps

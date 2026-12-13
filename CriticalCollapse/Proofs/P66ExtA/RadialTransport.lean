module

public import CriticalCollapse.Proofs.P66ExtA.Bondi

@[expose] public section
namespace CriticalCollapse.P66ExtA
open Set

/-- Graph node EXT-B3 (EXTE-CLOSE §4, corrected by C3):
one radial commutation of the affine transport identity. Every derivative
is taken within the radial domain, so the identity holds at its endpoints. -/
theorem radialTransport_commute {S : Set ℝ} (hS : UniqueDiffOn ℝ S)
    {f f₁ f₂ q q₁ : ℝ → ℝ} {a : ℝ}
    (hf : ∀ ρ ∈ S, HasDerivWithinAt f (f₁ ρ) S ρ)
    (hf₁ : ∀ ρ ∈ S, HasDerivWithinAt f₁ (f₂ ρ) S ρ)
    (hq : ∀ ρ ∈ S, HasDerivWithinAt q (q₁ ρ) S ρ)
    (hTransport : ∀ ρ ∈ S, 2 * ρ * f₁ ρ + a * f ρ = q ρ) :
    ∀ ρ ∈ S, 2 * ρ * f₂ ρ + (a + 2) * f₁ ρ = q₁ ρ := by
  intro ρ hρ
  have hd := ((((hasDerivWithinAt_id ρ S).const_mul 2).mul (hf₁ ρ hρ)).add
    ((hf ρ hρ).const_mul a)).congr_of_mem
      (fun t ht => (hTransport t ht).symm) hρ
  have he := (hd.derivWithin (hS ρ hρ)).symm.trans
    ((hq ρ hρ).derivWithin (hS ρ hρ))
  simp only [id_eq] at he
  nlinarith

/-- Graph node P:exterior-region-epsilon-proposition#bondi-c3-exterior
(EXT-B3; C3): both commuted identities for N = n phi.
They follow from the corrected identity 2 rho N' + N = gammabar phi'/2.
The coefficient of N' is 3 and the coefficient of N'' is 5. No fourth
scalar derivative or mixed fourth spacetime derivative is required. -/
theorem bondiN_secondThird_identities {S : Set ℝ} (hS : UniqueDiffOn ℝ S)
    {N g p : ℝ → ℝ}
    (hN : ContDiffOn ℝ 2 N S) (hg : ContDiffOn ℝ 2 g S)
    (hp : ContDiffOn ℝ 2 p S) (hρ : ∀ ρ ∈ S, ρ ≠ 0)
    (hTransport : ∀ ρ ∈ S,
      derivWithin N S ρ = (g ρ * p ρ / 2 - N ρ) / (2 * ρ)) :
    ∀ ρ ∈ S,
      2 * ρ * iteratedDerivWithin 2 N S ρ + 3 * derivWithin N S ρ =
        (derivWithin g S ρ * p ρ + g ρ * derivWithin p S ρ) / 2 ∧
      2 * ρ * iteratedDerivWithin 3 N S ρ + 5 * iteratedDerivWithin 2 N S ρ =
        (iteratedDerivWithin 2 g S ρ * p ρ +
          2 * derivWithin g S ρ * derivWithin p S ρ +
          g ρ * iteratedDerivWithin 2 p S ρ) / 2 := by
  have hN3 := bondiN_contDiffOn_three hS hN hg hp hρ hTransport
  have hdN (j : ℕ) (hj : j < 3) (ρ : ℝ) (hρS : ρ ∈ S) :
      HasDerivWithinAt (iteratedDerivWithin j N S)
        (iteratedDerivWithin (j+1) N S ρ) S ρ := by
    simpa only [iteratedDerivWithin_succ] using
      (hN3.differentiableOn_iteratedDerivWithin
        (show (j : WithTop ℕ∞) < 3 by exact_mod_cast hj) hS ρ hρS).hasDerivWithinAt
  have hdg (j : ℕ) (hj : j < 2) (ρ : ℝ) (hρS : ρ ∈ S) :
      HasDerivWithinAt (iteratedDerivWithin j g S)
        (iteratedDerivWithin (j+1) g S ρ) S ρ := by
    simpa only [iteratedDerivWithin_succ] using
      (hg.differentiableOn_iteratedDerivWithin
        (show (j : WithTop ℕ∞) < 2 by exact_mod_cast hj) hS ρ hρS).hasDerivWithinAt
  have hdp (j : ℕ) (hj : j < 2) (ρ : ℝ) (hρS : ρ ∈ S) :
      HasDerivWithinAt (iteratedDerivWithin j p S)
        (iteratedDerivWithin (j+1) p S ρ) S ρ := by
    simpa only [iteratedDerivWithin_succ] using
      (hp.differentiableOn_iteratedDerivWithin
        (show (j : WithTop ℕ∞) < 2 by exact_mod_cast hj) hS ρ hρS).hasDerivWithinAt
  have hT (ρ : ℝ) (hρS : ρ ∈ S) :
      2 * ρ * derivWithin N S ρ + 1 * N ρ = g ρ * p ρ / 2 := by
    have ht := (eq_div_iff (mul_ne_zero (by norm_num) (hρ ρ hρS))).mp
      (hTransport ρ hρS)
    nlinarith
  have hq (ρ : ℝ) (hρS : ρ ∈ S) :
      HasDerivWithinAt (fun t => g t * p t / 2)
        ((derivWithin g S ρ * p ρ + g ρ * derivWithin p S ρ) / 2) S ρ := by
    simpa only [Nat.reduceAdd, iteratedDerivWithin_zero, iteratedDerivWithin_one,
      Pi.mul_apply] using
      (((hdg 0 (by omega) ρ hρS).mul (hdp 0 (by omega) ρ hρS)).div_const 2)
  have hT₂ := radialTransport_commute hS
    (by simpa only [Nat.reduceAdd, iteratedDerivWithin_zero, iteratedDerivWithin_one]
      using hdN 0 (by omega))
    (by simpa only [Nat.reduceAdd, iteratedDerivWithin_one] using hdN 1 (by omega)) hq hT
  have hq₁ (ρ : ℝ) (hρS : ρ ∈ S) :
      HasDerivWithinAt
        (fun t => (derivWithin g S t * p t + g t * derivWithin p S t) / 2)
        ((iteratedDerivWithin 2 g S ρ * p ρ +
          2 * derivWithin g S ρ * derivWithin p S ρ +
          g ρ * iteratedDerivWithin 2 p S ρ) / 2) S ρ := by
    have hd := (((hdg 1 (by omega) ρ hρS).mul (hdp 0 (by omega) ρ hρS)).add
      ((hdg 0 (by omega) ρ hρS).mul (hdp 1 (by omega) ρ hρS))).div_const 2
    convert hd using 1
    all_goals
      simp only [Nat.reduceAdd, iteratedDerivWithin_zero, iteratedDerivWithin_one,
        Pi.mul_apply, Pi.add_apply] <;> ring
  have hT₃ := radialTransport_commute hS
    (by simpa only [Nat.reduceAdd, iteratedDerivWithin_one] using hdN 1 (by omega))
    (hdN 2 (by omega)) hq₁ hT₂
  intro ρ hρS
  exact ⟨by simpa only [show (1 : ℝ)+2 = 3 by norm_num] using hT₂ ρ hρS,
    by simpa only [show (1 : ℝ)+2+2 = 5 by norm_num] using hT₃ ρ hρS⟩

/-- Graph node EXT-B3 (EXTE-CLOSE §4, radial weight rule): division by
2 rho costs one power of x = |u|, from the source radius lower bound. -/
theorem radialTransport_div_bound {x C ρ z q B : ℝ} {k : ℕ}
    (hx : 0 < x) (hC : 0 < C) (hr : x/C ≤ ρ)
    (hB : 0 ≤ B) (hT : 2*ρ*z = q) (hq : |q| ≤ B/x^k) :
    |z| ≤ C*B/(2*x^(k+1)) := by
  have hr0 := lt_of_lt_of_le (div_pos hx hC) hr
  have hz : z = q/(2*ρ) := (eq_div_iff (by positivity)).mpr (by nlinarith [hT])
  rw [hz, abs_div, abs_of_pos (mul_pos (by norm_num) hr0)]
  calc
    _ ≤ (B/x^k)/(2*ρ) := div_le_div_of_nonneg_right hq (by positivity)
    _ ≤ (B/x^k)/(2*(x/C)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hr (by norm_num))
    _ = _ := by rw [pow_succ]; field_simp

/-- Graph node P:exterior-region-epsilon-proposition#bondi-c3-exterior
(EXT-B3; C3): explicit quantitative bounds for all
three radial N = n phi derivatives. The input constant C controls radius,
gammabar through order two, scalar through order three, and N at order zero.
No input derivative bound on N is assumed. -/
theorem bondiN_three_bounds {x C ρ g g₁ g₂ p p₁ p₂ N N₁ N₂ N₃ : ℝ}
    (hx : 0 < x) (hC : 1 ≤ C) (hr : x/C ≤ ρ)
    (hg : |g| ≤ C) (hg₁ : |g₁| ≤ C/x) (hg₂ : |g₂| ≤ C/x^2)
    (hp : |p| ≤ C/x) (hp₁ : |p₁| ≤ C/x^2) (hp₂ : |p₂| ≤ C/x^3)
    (hN : |N| ≤ C/x)
    (hT₁ : N₁ = (g*p/2-N)/(2*ρ))
    (hT₂ : 2*ρ*N₂ + 3*N₁ = (g₁*p+g*p₁)/2)
    (hT₃ : 2*ρ*N₃ + 5*N₂ = (g₂*p+2*g₁*p₁+g*p₂)/2) :
    |N₁| ≤ C^3/x^2 ∧ |N₂| ≤ 2*C^4/x^3 ∧ |N₃| ≤ 6*C^5/x^4 := by
  have hC0 : 0 < C := by linarith
  have h23 : C^2 ≤ C^3 := by nlinarith [mul_nonneg (sq_nonneg C) (sub_nonneg.mpr hC)]
  have h24 : C^2 ≤ C^4 := by nlinarith [sq_nonneg (C-1), sq_nonneg (C^2-1)]
  have hN₁ : |N₁| ≤ C^3/x^2 := by
    rw [hT₁]
    exact bondiN_first_bound hx hC hr hg hp hN
  have hb₂ : |(g₁*p+g*p₁)/2 - 3*N₁| ≤ (4*C^3)/x^2 := by
    have hgp₁ : |g₁*p| ≤ C^2/x^2 := by
      rw [abs_mul]
      calc
        _ ≤ (C/x)*(C/x) := by gcongr
        _ = _ := by ring
    have hgp₂ : |g*p₁| ≤ C^2/x^2 := by
      rw [abs_mul]
      calc
        _ ≤ C*(C/x^2) := by gcongr
        _ = _ := by ring
    calc
      _ ≤ (|g₁*p|+|g*p₁|)/2 + 3*|N₁| := by
        have h := abs_sub ((g₁*p+g*p₁)/2) (3*N₁)
        rw [abs_div, abs_mul] at h
        norm_num only [abs_of_pos (show (0 : ℝ) < 2 by norm_num),
          abs_of_pos (show (0 : ℝ) < 3 by norm_num)] at h
        linarith [abs_add_le (g₁*p) (g*p₁)]
      _ ≤ (C^2/x^2+C^2/x^2)/2 + 3*(C^3/x^2) := by gcongr
      _ ≤ (C^3/x^2+C^3/x^2)/2 + 3*(C^3/x^2) := by gcongr
      _ = _ := by ring
  have hN₂ : |N₂| ≤ 2*C^4/x^3 := by
    have ht : 2*ρ*N₂ = (g₁*p+g*p₁)/2 - 3*N₁ := by linarith
    have h := radialTransport_div_bound hx hC0 hr (by positivity) ht hb₂
    convert h using 1
    ring
  have hb₃ : |(g₂*p+2*g₁*p₁+g*p₂)/2 - 5*N₂| ≤ (12*C^4)/x^3 := by
    have hgp₁ : |g₂*p| ≤ C^2/x^3 := by
      rw [abs_mul]
      calc
        _ ≤ (C/x^2)*(C/x) := by gcongr
        _ = _ := by ring
    have hgp₂ : |2*g₁*p₁| ≤ 2*C^2/x^3 := by
      simp only [abs_mul]
      norm_num only [abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
      calc
        _ ≤ 2*(C/x)*(C/x^2) := by gcongr
        _ = _ := by ring
    have hgp₃ : |g*p₂| ≤ C^2/x^3 := by
      rw [abs_mul]
      calc
        _ ≤ C*(C/x^3) := by gcongr
        _ = _ := by ring
    have hsum : |g₂*p+2*g₁*p₁+g*p₂| ≤ |g₂*p|+|2*g₁*p₁|+|g*p₂| := by
      linarith [abs_add_le (g₂*p+2*g₁*p₁) (g*p₂), abs_add_le (g₂*p) (2*g₁*p₁)]
    calc
      _ ≤ (|g₂*p|+|2*g₁*p₁|+|g*p₂|)/2 + 5*|N₂| := by
        have h := abs_sub ((g₂*p+2*g₁*p₁+g*p₂)/2) (5*N₂)
        rw [abs_div, abs_mul] at h
        norm_num only [abs_of_pos (show (0 : ℝ) < 2 by norm_num),
          abs_of_pos (show (0 : ℝ) < 5 by norm_num)] at h
        linarith [hsum]
      _ ≤ (C^2/x^3+2*C^2/x^3+C^2/x^3)/2 + 5*(2*C^4/x^3) := by gcongr
      _ ≤ (C^4/x^3+2*C^4/x^3+C^4/x^3)/2 + 5*(2*C^4/x^3) := by gcongr
      _ = _ := by ring
  have hN₃ : |N₃| ≤ 6*C^5/x^4 := by
    have ht : 2*ρ*N₃ = (g₂*p+2*g₁*p₁+g*p₂)/2 - 5*N₂ := by linarith
    have h := radialTransport_div_bound hx hC0 hr (by positivity) ht hb₃
    convert h using 1
    ring
  exact ⟨hN₁,hN₂,hN₃⟩

/-- Graph node P:exterior-region-epsilon-proposition#bondi-c3-exterior
(TeX L.2811–2812; EXT-B3, corrected transport C3): classical C3 regularity
and all radial n-phi bounds on one closed radial slice, directly in terms
of within-domain derivatives. The explicit output constant 6 C^5 is
independent of the slice domain, its endpoints, and the parameter epsilon. -/
theorem bondiN_radial_bounds {S : Set ℝ} (hS : UniqueDiffOn ℝ S)
    {x C : ℝ} (hx : 0 < x) (hC : 1 ≤ C) {N g p : ℝ → ℝ}
    (hN : ContDiffOn ℝ 2 N S) (hg : ContDiffOn ℝ 2 g S)
    (hp : ContDiffOn ℝ 2 p S)
    (hSize : ∀ ρ ∈ S,
      x/C ≤ ρ ∧ |g ρ| ≤ C ∧ |derivWithin g S ρ| ≤ C/x ∧
      |iteratedDerivWithin 2 g S ρ| ≤ C/x^2 ∧
      |p ρ| ≤ C/x ∧ |derivWithin p S ρ| ≤ C/x^2 ∧
      |iteratedDerivWithin 2 p S ρ| ≤ C/x^3 ∧ |N ρ| ≤ C/x)
    (hTransport : ∀ ρ ∈ S,
      derivWithin N S ρ = (g ρ * p ρ / 2 - N ρ) / (2 * ρ)) :
    ContDiffOn ℝ 3 N S ∧
    ∀ ρ ∈ S, ∀ j ∈ Icc (1 : ℕ) 3,
      |iteratedDerivWithin j N S ρ| ≤ (6*C^5)/x^(j+1) := by
  have hC0 : 0 < C := by linarith
  have hρ : ∀ ρ ∈ S, ρ ≠ 0 := fun ρ hρS =>
    ne_of_gt ((div_pos hx hC0).trans_le (hSize ρ hρS).1)
  refine ⟨bondiN_contDiffOn_three hS hN hg hp hρ hTransport, ?_⟩
  intro ρ hρS j hj
  obtain ⟨hr,hg0,hg1,hg2,hp0,hp1,hp2,hN0⟩ := hSize ρ hρS
  obtain ⟨hT₂,hT₃⟩ := bondiN_secondThird_identities hS hN hg hp hρ hTransport ρ hρS
  obtain ⟨h₁,h₂,h₃⟩ := bondiN_three_bounds hx hC hr hg0 hg1 hg2 hp0 hp1 hp2 hN0
    (hTransport ρ hρS) hT₂ hT₃
  have h35 : C^3 ≤ C^5 := by
    have h2 : 1 ≤ C^2 := by nlinarith [sq_nonneg (C-1)]
    nlinarith [mul_nonneg (pow_nonneg hC0.le 3) (sub_nonneg.mpr h2)]
  have h45 : C^4 ≤ C^5 := by
    nlinarith [mul_nonneg (pow_nonneg hC0.le 4) (sub_nonneg.mpr hC)]
  have hC5 : 0 ≤ C^5 := by positivity
  have hj' : j = 1 ∨ j = 2 ∨ j = 3 := by obtain ⟨hj1,hj3⟩ := hj; omega
  rcases hj' with rfl | rfl | rfl
  · simp only [iteratedDerivWithin_one, Nat.reduceAdd]
    exact h₁.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
  · exact h₂.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
  · exact h₃

end CriticalCollapse.P66ExtA

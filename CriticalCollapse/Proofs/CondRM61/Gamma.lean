module

public import CriticalCollapse.Proofs.Ident.DvLogGamma
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

namespace CriticalCollapse.Cond

open Set

set_option autoImplicit false

/-- Ray v expresses the renormalized lapse derivative in terms of the four zero-edge fields. -/
theorem rm61_partialV_renormLapse {D : Set (ℝ × ℝ)} {Λ : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ D Ω r φ) {p : ℝ × ℝ} (hp : p ∈ D)
    (hv : 0 < partialV D r p) :
    partialV D (Model2.renormLapse D Ω r) p =
      Ω p * r p * (partialV D φ p)^2 / (partialV D r p)^2 := by
  have hΩ := hsol.2.2.2.2.2.1 p hp
  have hΩdiff : DifferentiableWithinAt ℝ Ω D p :=
    hsol.2.2.1.differentiableOn (by norm_num) p hp
  have hrdiff := DoubleNull.differentiableWithinAt_partialV
    (hsol.2.2.2.1.of_le (by norm_num) : ContDiffOn ℝ 2 r D) hsol.2.1 hp
  have hγdiff : DifferentiableWithinAt ℝ (Model2.renormLapse D Ω r) D p := by
    have hinv : DifferentiableWithinAt ℝ (fun z => (partialV D r z)⁻¹) D p :=
      hrdiff.inv hv.ne'
    have hmul : DifferentiableWithinAt ℝ (fun z => Ω z * (partialV D r z)⁻¹) D p := by
      fun_prop
    change DifferentiableWithinAt ℝ (fun z => Ω z / partialV D r z) D p
    simpa only [div_eq_mul_inv] using hmul
  have hγ : 0 < Model2.renormLapse D Ω r p := div_pos hΩ hv
  have hlog := (Real.hasDerivAt_log hγ.ne').comp_hasFDerivWithinAt p hγdiff.hasFDerivWithinAt
  have hchain := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0, 1))
    (hlog.fderivWithin (hsol.2.1 p hp))
  have hid : partialV D (fun z => Real.log (Model2.renormLapse D Ω r z)) p =
      partialV D (Model2.renormLapse D Ω r) p / Model2.renormLapse D Ω r p := by
    simpa [partialV, div_eq_mul_inv, mul_comm, Function.comp_def] using hchain
  rw [Ident.pDvLogGamma_fst hsol hp hv.ne'] at hid
  have heq := (eq_div_iff hγ.ne').mp hid
  rw [← heq]
  unfold Model2.renormLapse
  ring

/-- Convert the logarithmic lapse comparison using the upper bounds on both lapses. -/
theorem rm61_abs_sub_le_of_log_sub {a b M : ℝ} (ha : 0 < a) (hb : 0 < b)
    (haM : a ≤ M) (hbM : b ≤ M) : |a - b| ≤ M * |Real.log a - Real.log b| := by
  have hexp (t : ℝ) (ht : t ∈ uIcc (Real.log b) (Real.log a)) : ‖Real.exp t‖ ≤ M := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rcases le_max_iff.mp ht.2 with h | h
    · exact (Real.exp_le_exp.mpr h).trans (by simpa only [Real.exp_log hb] using hbM)
    · exact (Real.exp_le_exp.mpr h).trans (by simpa only [Real.exp_log ha] using haM)
  have h := (convex_uIcc (Real.log b) (Real.log a)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (Real.hasDerivAt_exp t).hasDerivWithinAt) hexp
    left_mem_uIcc right_mem_uIcc
  simpa only [Real.exp_log ha, Real.exp_log hb, Real.norm_eq_abs] using h

private theorem product_error {a b a₂ b₂ A B da db : ℝ}
    (ha : |a| ≤ A) (hb : |b₂| ≤ B) (hda : |a₂ - a| ≤ da) (hdb : |b₂ - b| ≤ db) :
    |a₂ * b₂ - a * b| ≤ da * B + A * db := by
  rw [show a₂ * b₂ - a * b = (a₂ - a) * b₂ + a * (b₂ - b) by ring]
  calc
    _ ≤ |(a₂ - a) * b₂| + |a * (b₂ - b)| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul hda hb (abs_nonneg _) ((abs_nonneg _).trans hda))
        (mul_le_mul ha hdb (abs_nonneg _) ((abs_nonneg _).trans ha))

private theorem gamma_factor_error {S e O R F P O₂ R₂ F₂ P₂ : ℝ} (hS : 0 < S)
    (hO : |O| ≤ S)
    (hR : |R| ≤ S) (hR₂ : |R₂| ≤ S)
    (hF : |F| ≤ S) (hF₂ : |F₂| ≤ S)
    (hP : S⁻¹ ≤ P) (hP₂ : S⁻¹ ≤ P₂)
    (hdO : |O₂ - O| ≤ e) (hdR : |R₂ - R| ≤ e) (hdF : |F₂ - F| ≤ e)
    (hdP : |P₂ - P| ≤ e) :
    |O₂ * R₂ * F₂^2 / P₂^2 - O * R * F^2 / P^2| ≤ (4 * S^5 + 2 * S^7) * e := by
  have hp := (inv_pos.mpr hS).trans_le hP
  have hp₂ := (inv_pos.mpr hS).trans_le hP₂
  have hInv : |P⁻¹| ≤ S := by
    rw [abs_of_pos (inv_pos.mpr hp), ← inv_inv S]
    exact (inv_le_inv₀ hp (inv_pos.mpr hS)).2 hP
  have hInv₂ : |P₂⁻¹| ≤ S := by
    rw [abs_of_pos (inv_pos.mpr hp₂), ← inv_inv S]
    exact (inv_le_inv₀ hp₂ (inv_pos.mpr hS)).2 hP₂
  have hdInv : |P₂⁻¹ - P⁻¹| ≤ S^2 * e := by
    rw [show P₂⁻¹ - P⁻¹ = (P - P₂) * (P⁻¹ * P₂⁻¹) by field_simp,
      abs_mul, abs_mul, abs_sub_comm P P₂]
    have he := (abs_nonneg (P₂ - P)).trans hdP
    calc
      _ ≤ e * (S * S) := by gcongr
      _ = _ := by ring
  have hRF : |O * R| ≤ S^2 := by rw [abs_mul, pow_two]; gcongr
  have hFF₂ : |F₂^2| ≤ S^2 := by rw [abs_pow]; gcongr
  have hFF : |F^2| ≤ S^2 := by rw [abs_pow]; gcongr
  have hNum : |O * R * F^2| ≤ S^4 := by
    rw [abs_mul, show S^4 = S^2 * S^2 by ring]
    gcongr
  have hInvSq₂ : |(P₂⁻¹)^2| ≤ S^2 := by rw [abs_pow]; gcongr
  have hOR := product_error hO hR₂ hdO hdR
  have hSq := product_error hF hF₂ hdF hdF
  rw [← pow_two, ← pow_two] at hSq
  have hNumDiff := product_error hRF hFF₂ hOR hSq
  have hInvDiff := product_error hInv hInv₂ hdInv hdInv
  rw [← pow_two, ← pow_two] at hInvDiff
  have h := product_error hNum hInvSq₂ hNumDiff hInvDiff
  simpa only [div_eq_mul_inv, inv_pow] using (h.trans (le_of_eq (by ring)) :
    |O₂ * R₂ * F₂^2 * (P₂⁻¹)^2 - O * R * F^2 * (P⁻¹)^2| ≤ _)

private theorem scale_error {x a b e : ℝ} (hx : 0 < x) (h : |a - b| ≤ x * e) :
    |a / x - b / x| ≤ e := by
  rwa [← sub_div, abs_div, abs_of_pos hx, div_le_iff₀ hx, mul_comm]

/-- On a scale (x), the four field comparisons control the derivative of gamma.
The normalizations give a uniform positive lower bound for the denominator. -/
theorem rm61_gamma_estimate {x q S e O R F P O₂ R₂ F₂ P₂ : ℝ}
    (hx : 0 < x) (hS : 0 < S)
    (hO : |O| ≤ S * x^q)
    (hR : |R| ≤ S * x) (hR₂ : |R₂| ≤ S * x)
    (hF : |F| ≤ S * x^(q + 1)) (hF₂ : |F₂| ≤ S * x^(q + 1))
    (hP : x^(q + 2) / S ≤ P) (hP₂ : x^(q + 2) / S ≤ P₂)
    (hdO : |O₂ - O| ≤ x^q * e) (hdR : |R₂ - R| ≤ x * e)
    (hdF : |F₂ - F| ≤ x^(q + 1) * e) (hdP : |P₂ - P| ≤ x^(q + 2) * e) :
    |O₂ * R₂ * F₂^2 / P₂^2 - O * R * F^2 / P^2| ≤
      x^(q - 1) * ((4 * S^5 + 2 * S^7) * e) := by
  have hq := Real.rpow_pos_of_pos hx q
  have hf := Real.rpow_pos_of_pos hx (q + 1)
  have hp := Real.rpow_pos_of_pos hx (q + 2)
  have hbound {a z : ℝ} (hz : 0 < z) (h : |a| ≤ S * z) : |a / z| ≤ S := by
    rwa [abs_div, abs_of_pos hz, div_le_iff₀ hz]
  have hlower {p : ℝ} (h : x^(q + 2) / S ≤ p) : S⁻¹ ≤ p / x^(q + 2) := by
    rwa [le_div_iff₀ hp, mul_comm, ← div_eq_mul_inv]
  have h := gamma_factor_error hS (hbound hq hO) (hbound hx hR)
    (hbound hx hR₂) (hbound hf hF) (hbound hf hF₂) (hlower hP) (hlower hP₂)
    (scale_error hq hdO) (scale_error hx hdR) (scale_error hf hdF) (scale_error hp hdP)
  have hfactor : (x^(q + 2))^2 * x^(q - 1) = x^q * x * (x^(q + 1))^2 := by
    have hsquare (a : ℝ) : (x^a)^2 = x^(a + a) := by
      rw [pow_two, Real.rpow_add hx]
    calc
      _ = x^((q + 2) + (q + 2) + (q - 1)) := by
        rw [hsquare, Real.rpow_add hx ((q + 2) + (q + 2)) (q - 1)]
      _ = x^((q + 1) + ((q + 1) + (q + 1))) := by
        congr 1
        ring
      _ = _ := by rw [Real.rpow_add hx (q + 1) ((q + 1) + (q + 1)), hsquare (q + 1),
        Real.rpow_add hx q 1, Real.rpow_one]
  have scale (o r f p : ℝ) (hp0 : 0 < p) :
      o * r * f^2 / p^2 =
        x^(q - 1) * ((o / x^q) * (r / x) * (f / x^(q + 1))^2 / (p / x^(q + 2))^2) := by
    field_simp [hq.ne', hx.ne', hf.ne', hp.ne', hp0.ne']
    linear_combination -(o * r * f^2) * hfactor
  rw [scale O₂ R₂ F₂ P₂ ((div_pos hp hS).trans_le hP₂),
    scale O R F P ((div_pos hp hS).trans_le hP), ← mul_sub, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos hx _)]
  exact mul_le_mul_of_nonneg_left h (by positivity)

end CriticalCollapse.Cond

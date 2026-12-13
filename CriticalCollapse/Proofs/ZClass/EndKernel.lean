module

public import CriticalCollapse.Proofs.ZClass.Defs
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The arcsine kernel (C3X-END)

`ker a s := s^a (1-s²)^{-1/2}` (the source's `π μ`). Bounds on `[0,1)`:
`0 ≤ ker a s ≤ (1-s)^{-1/2}` and, for `0 ≤ s₁ ≤ s₂ < 1`,
`|ker a s₂ - ker a s₁| ≤ (a+1)(1-s₂)^{-3/2}(s₂-s₁)` (the derivative bound of L.172);
integrability on `[0,1]`, and `∫₀¹ ker a ≤ π/2`.
-/

@[expose] public section

namespace CriticalCollapse
namespace ZClass

open Set intervalIntegral MeasureTheory

/-- The arcsine kernel without the factor `1/π`: `ker a s = s^a (1-s²)^{-1/2}`. -/
noncomputable def ker (a : ℕ) (s : ℝ) : ℝ := s ^ a * (1 - s ^ 2) ^ (-(1 / 2 : ℝ))

lemma one_sub_sq_pos {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) : 0 < 1 - s ^ 2 := by nlinarith

lemma one_sub_le_one_sub_sq {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : 1 - s ≤ 1 - s ^ 2 := by nlinarith

lemma ker_nonneg (a : ℕ) {s : ℝ} (h0 : 0 ≤ s) : 0 ≤ ker a s := by
  unfold ker
  by_cases h : 0 ≤ 1 - s ^ 2
  · exact mul_nonneg (pow_nonneg h0 a) (Real.rpow_nonneg h _)
  · push Not at h
    rw [Real.rpow_def_of_neg h]
    -- negative base: the value is `exp(..) * cos(..)`; we only use `s ∈ [0,1]` below
    have : (1 - s ^ 2) ^ (-(1 / 2 : ℝ)) = Real.exp (Real.log (1 - s ^ 2) * (-(1 / 2 : ℝ)))
        * Real.cos (-(1 / 2 : ℝ) * Real.pi) := by rw [Real.rpow_def_of_neg h]
    rw [show -(1 / 2 : ℝ) * Real.pi = -(Real.pi / 2) by ring, Real.cos_neg, Real.cos_pi_div_two,
      mul_zero, mul_zero]

/-- `0 ≤ ker a s ≤ (1-s)^{-1/2}` on `[0,1]` (at `s = 1` both sides vanish by the `0^{-1/2} = 0`
convention). -/
lemma ker_le (a : ℕ) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    ker a s ≤ (1 - s) ^ (-(1 / 2 : ℝ)) := by
  unfold ker
  rcases h1.lt_or_eq with h1 | h1
  · have hX := one_sub_sq_pos h0 h1
    have hpos : 0 < 1 - s := by linarith
    calc s ^ a * (1 - s ^ 2) ^ (-(1 / 2 : ℝ)) ≤ 1 * (1 - s ^ 2) ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ h0 h1.le) (Real.rpow_nonneg hX.le _)
      _ ≤ (1 - s) ^ (-(1 / 2 : ℝ)) := by
          rw [one_mul]
          exact Real.rpow_le_rpow_of_nonpos hpos (one_sub_le_one_sub_sq h0 h1.le) (by norm_num)
  · subst h1; simp

/-- The derivative of the kernel on `(-1,1)`. -/
lemma hasDerivAt_ker (a : ℕ) {s : ℝ} (hs : 0 < 1 - s ^ 2) :
    HasDerivAt (ker a)
      ((a : ℝ) * s ^ (a - 1) * (1 - s ^ 2) ^ (-(1 / 2 : ℝ))
        + s ^ a * (s * (1 - s ^ 2) ^ (-(3 / 2 : ℝ)))) s := by
  have hd1 : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (-(2 * s)) s := by
    have := (hasDerivAt_pow 2 s).const_sub 1
    simpa using this
  have hd2 := hd1.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hs.ne')
  have hd3 := (hasDerivAt_pow a s).mul hd2
  show HasDerivAt ((fun x : ℝ => x ^ a) * fun y : ℝ => (1 - y ^ 2) ^ (-(1 / 2 : ℝ))) _ s
  convert hd3 using 1
  have : (-(1 / 2 : ℝ) - 1) = -(3 / 2 : ℝ) := by norm_num
  rw [this]; ring

/-- The derivative bound: for `0 ≤ s₁ ≤ s₂ < 1`,
`|ker a s₂ - ker a s₁| ≤ (a+1)(1-s₂)^{-3/2}(s₂-s₁)`. -/
lemma ker_sub_le (a : ℕ) {s₁ s₂ : ℝ} (h0 : 0 ≤ s₁) (h12 : s₁ ≤ s₂) (h2 : s₂ < 1) :
    |ker a s₂ - ker a s₁| ≤ ((a : ℝ) + 1) * (1 - s₂) ^ (-(3 / 2 : ℝ)) * (s₂ - s₁) := by
  set C := ((a : ℝ) + 1) * (1 - s₂) ^ (-(3 / 2 : ℝ))
  have hderiv : ∀ x ∈ Icc s₁ s₂, HasDerivWithinAt (ker a)
      ((a : ℝ) * x ^ (a - 1) * (1 - x ^ 2) ^ (-(1 / 2 : ℝ))
        + x ^ a * (x * (1 - x ^ 2) ^ (-(3 / 2 : ℝ)))) (Icc s₁ s₂) x := by
    intro x hx
    exact (hasDerivAt_ker a (one_sub_sq_pos (h0.trans hx.1) (hx.2.trans_lt h2))).hasDerivWithinAt
  have hbound : ∀ x ∈ Ico s₁ s₂, ‖(a : ℝ) * x ^ (a - 1) * (1 - x ^ 2) ^ (-(1 / 2 : ℝ))
      + x ^ a * (x * (1 - x ^ 2) ^ (-(3 / 2 : ℝ)))‖ ≤ C := by
    intro x hx
    have hx0 : 0 ≤ x := h0.trans hx.1
    have hx1 : x < 1 := hx.2.trans h2
    have hX := one_sub_sq_pos hx0 hx1
    have hX1 : 1 - x ^ 2 ≤ 1 := by nlinarith
    have hp1 : (1 - x ^ 2) ^ (-(1 / 2 : ℝ)) ≤ (1 - x ^ 2) ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge hX hX1 (by norm_num)
    have hp2 : (1 - x ^ 2) ^ (-(3 / 2 : ℝ)) ≤ (1 - s₂) ^ (-(3 / 2 : ℝ)) := by
      apply Real.rpow_le_rpow_of_nonpos (by linarith) _ (by norm_num)
      nlinarith [hx.2]
    have hxa : x ^ (a - 1) ≤ 1 := pow_le_one₀ hx0 hx1.le
    have hxa' : x ^ a ≤ 1 := pow_le_one₀ hx0 hx1.le
    have hq1 : 0 ≤ (1 - x ^ 2) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hX.le _
    have hq3 : 0 ≤ (1 - x ^ 2) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg hX.le _
    have hnn : 0 ≤ (a : ℝ) * x ^ (a - 1) * (1 - x ^ 2) ^ (-(1 / 2 : ℝ))
        + x ^ a * (x * (1 - x ^ 2) ^ (-(3 / 2 : ℝ))) := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    calc (a : ℝ) * x ^ (a - 1) * (1 - x ^ 2) ^ (-(1 / 2 : ℝ))
          + x ^ a * (x * (1 - x ^ 2) ^ (-(3 / 2 : ℝ)))
        ≤ (a : ℝ) * 1 * (1 - x ^ 2) ^ (-(3 / 2 : ℝ)) + 1 * (1 * (1 - x ^ 2) ^ (-(3 / 2 : ℝ))) := by
          gcongr
      _ = ((a : ℝ) + 1) * (1 - x ^ 2) ^ (-(3 / 2 : ℝ)) := by ring
      _ ≤ C := mul_le_mul_of_nonneg_left hp2 (by positivity)
  have := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound s₂ ⟨h12, le_rfl⟩
  rwa [Real.norm_eq_abs] at this

/-- The dilated kernel: for `σ ∈ [0,1)` and `λ ≥ 1`,
`|λ⁻¹ ker a (σ/λ) - ker a σ| ≤ (a+2)(λ-1)(1-σ)^{-3/2}`. -/
lemma ker_dil_sub_le (a : ℕ) {σ l : ℝ} (h0 : 0 ≤ σ) (h1 : σ < 1) (hl : 1 ≤ l) :
    |l⁻¹ * ker a (σ / l) - ker a σ| ≤ ((a : ℝ) + 2) * (l - 1) * (1 - σ) ^ (-(3 / 2 : ℝ)) := by
  have hl0 : 0 < l := by linarith
  have hσl0 : 0 ≤ σ / l := div_nonneg h0 hl0.le
  have hσl : σ / l ≤ σ := div_le_self h0 hl
  have hpos : 0 < 1 - σ := by linarith
  have hP : 0 ≤ (1 - σ) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg hpos.le _
  have hK1 := ker_sub_le a hσl0 hσl h1
  have hσdiff : σ - σ / l ≤ l - 1 := by
    rw [sub_le_iff_le_add]
    have : σ ≤ (l - 1) + σ / l := by
      rw [div_eq_mul_inv]
      have hinv : l⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hl
      nlinarith [mul_inv_cancel₀ hl0.ne']
    linarith
  have hkerσl : ker a (σ / l) ≤ (1 - σ) ^ (-(3 / 2 : ℝ)) := by
    have hk := ker_le a hσl0 (hσl.trans h1.le)
    have hA : (1 - σ / l) ^ (-(1 / 2 : ℝ)) ≤ (1 - σ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hpos (by linarith) (by norm_num)
    have hB : (1 - σ) ^ (-(1 / 2 : ℝ)) ≤ (1 - σ) ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge hpos (by linarith) (by norm_num)
    linarith
  have hk0 := ker_nonneg a hσl0
  have hfac : 0 ≤ 1 - l⁻¹ := by have := inv_le_one_of_one_le₀ hl; linarith
  have hfac2 : 1 - l⁻¹ ≤ l - 1 := by
    have : l⁻¹ * l = 1 := inv_mul_cancel₀ hl0.ne'
    nlinarith [inv_pos.2 hl0]
  calc |l⁻¹ * ker a (σ / l) - ker a σ|
      ≤ |l⁻¹ * ker a (σ / l) - ker a (σ / l)| + |ker a (σ / l) - ker a σ| := abs_sub_le _ _ _
    _ = (1 - l⁻¹) * ker a (σ / l) + |ker a σ - ker a (σ / l)| := by
        rw [abs_sub_comm (ker a (σ / l)), show l⁻¹ * ker a (σ / l) - ker a (σ / l)
          = -((1 - l⁻¹) * ker a (σ / l)) by ring, abs_neg, abs_of_nonneg (mul_nonneg hfac hk0)]
    _ ≤ (l - 1) * (1 - σ) ^ (-(3 / 2 : ℝ))
        + ((a : ℝ) + 1) * (1 - σ) ^ (-(3 / 2 : ℝ)) * (l - 1) := by
        gcongr
        exact hK1.trans (mul_le_mul_of_nonneg_left hσdiff (by positivity))
    _ = ((a : ℝ) + 2) * (l - 1) * (1 - σ) ^ (-(3 / 2 : ℝ)) := by ring

/-! ### Integrability and the arcsine integral -/

lemma measurable_ker (a : ℕ) : Measurable (ker a) := by
  unfold ker; fun_prop

/-- `(1-s)^{-1/2}` is integrable on `[p, q]` for `q ≤ 1`, in the form `(q' - s)^{-1/2}`. -/
lemma intervalIntegrable_sub_rpow (q p : ℝ) :
    IntervalIntegrable (fun s : ℝ => (q - s) ^ (-(1 / 2 : ℝ))) volume p q := by
  have h := (intervalIntegral.intervalIntegrable_rpow' (a := q - p) (b := 0)
    (r := -(1 / 2 : ℝ)) (by norm_num)).comp_sub_left q
  simpa using h

lemma ker_intervalIntegrable (a : ℕ) : IntervalIntegrable (ker a) volume 0 1 := by
  refine (intervalIntegrable_sub_rpow 1 0).mono_fun (measurable_ker a).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_uIoc).2 (Filter.Eventually.of_forall fun s hs => ?_)
  rw [uIoc_of_le zero_le_one] at hs
  show ‖ker a s‖ ≤ ‖(1 - s) ^ (-(1 / 2 : ℝ))‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (ker_nonneg a hs.1.le),
    abs_of_nonneg (Real.rpow_nonneg (by linarith [hs.2]) _)]
  exact ker_le a hs.1.le hs.2

/-- `∫₀¹ (1-s²)^{-1/2} ds = π/2`. -/
lemma integral_arcsine : ∫ s in (0 : ℝ)..1, (1 - s ^ 2) ^ (-(1 / 2 : ℝ)) = Real.pi / 2 := by
  have hint : IntervalIntegrable (fun s : ℝ => (1 - s ^ 2) ^ (-(1 / 2 : ℝ))) volume 0 1 := by
    refine (ker_intervalIntegrable 0).congr ?_
    intro s _; simp [ker]
  rw [integral_eq_sub_of_hasDerivAt_of_le zero_le_one Real.continuous_arcsin.continuousOn
    (fun x hx => ?_) hint]
  · simp [Real.arcsin_one, Real.arcsin_zero]
  · have h1 : x ≠ -1 := by linarith [hx.1]
    have h2 : x ≠ 1 := ne_of_lt hx.2
    have hX : 0 < 1 - x ^ 2 := one_sub_sq_pos hx.1.le hx.2
    convert Real.hasDerivAt_arcsin h1 h2 using 1
    rw [Real.rpow_neg hX.le, Real.sqrt_eq_rpow]
    exact (one_div _).symm

/-- `∫₀¹ ker a ≤ π/2`. -/
lemma integral_ker_le (a : ℕ) : ∫ s in (0 : ℝ)..1, ker a s ≤ Real.pi / 2 := by
  rw [← integral_arcsine]
  have hint : IntervalIntegrable (fun s : ℝ => (1 - s ^ 2) ^ (-(1 / 2 : ℝ))) volume 0 1 := by
    refine (ker_intervalIntegrable 0).congr ?_
    intro s _; simp [ker]
  apply intervalIntegral.integral_mono_on zero_le_one (ker_intervalIntegrable a) hint
  intro s hs
  unfold ker
  calc s ^ a * (1 - s ^ 2) ^ (-(1 / 2 : ℝ)) ≤ 1 * (1 - s ^ 2) ^ (-(1 / 2 : ℝ)) := by
        apply mul_le_mul_of_nonneg_right (pow_le_one₀ hs.1 hs.2)
        exact Real.rpow_nonneg (by nlinarith [hs.1, hs.2]) _
    _ = (1 - s ^ 2) ^ (-(1 / 2 : ℝ)) := one_mul _

lemma integral_ker_nonneg (a : ℕ) : 0 ≤ ∫ s in (0 : ℝ)..1, ker a s :=
  intervalIntegral.integral_nonneg zero_le_one fun _ hs => ker_nonneg a hs.1

end ZClass
end CriticalCollapse

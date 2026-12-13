module

public import CriticalCollapse.Proofs.LegendreK.VertexBound
public import CriticalCollapse.Proofs.Flat.AB2Holder

/-!
# C3-AB3 step 5: the third derivative Hölder estimate

Source: L.210–215.
The landed AB2 step-6 argument is adapted to the weight `x²` and exact mass `16/15`.
-/

@[expose] public section

namespace CriticalCollapse.Ab3H

open Real Set MeasureTheory intervalIntegral Filter Topology YClass CriticalCollapse.Abel
  CriticalCollapse.Abel2 CriticalCollapse.Centre CriticalCollapse.C3Formula
  CriticalCollapse.LegendreK CriticalCollapse.Flat

/-- The constant of graph node C3-AB3#holder-bound. -/
noncomputable def c3Ab3CM (α : ℝ) : ℝ :=
  (2 : ℝ) ^ (1 + (α - 1 / 2)) * c3Ab3Ca α +
    (16 / 5) * yc2 α + 1 / (α - 1 / 2) + 2

/-- Graph node C3-AB3#holder-bound (L.214), the Y1 input for q = f‴. -/
lemma c3q_holder {α ℓ : ℝ} (hα : 1 / 2 < α ∧ α < 1) (hℓ : 0 < ℓ)
    {f : ℝ → ℝ} (hf : MemY3 α ℓ f) {x y : ℝ} (hx : x ∈ Icc 0 ℓ)
    (hy : y ∈ Icc 0 ℓ) :
    |iteratedDerivWithin 3 f (Icc 0 ℓ) x - iteratedDerivWithin 3 f (Icc 0 ℓ) y| ≤
      yc2 α * y3Semi α ℓ f * |x - y| ^ (α - 1 / 2) := by
  obtain ⟨-, hb, hs⟩ := c3Classes_y1 hα hℓ hf
  by_cases hxy : x = y
  · rw [hxy, sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg (zero_le_one.trans one_le_yc2) wSemi_nonneg)
      (Real.rpow_nonneg (abs_nonneg _) _)
  have hp := Real.rpow_pos_of_pos (abs_pos.2 (sub_ne_zero.2 hxy)) (α - 1 / 2)
  exact (div_le_iff₀ hp).1
    ((le_csSup hb ⟨x, hx, y, hy, hxy, rfl⟩).trans hs)

/-- Graph node C3-AB3#holder-bound (L.211), vertex estimate including τ = 0. -/
lemma c3Ab3_M3_vertex_closed {α ℓ : ℝ} (hα : 1 / 2 < α ∧ α < 1) (hℓ1 : ℓ ≤ 1)
    {f : ℝ → ℝ} (hf : MemY3 α ℓ f) {τ : ℝ} (hτ : τ ∈ Icc 0 ℓ) :
    |abelM3 (iteratedDerivWithin 3 f (Icc 0 ℓ)) τ -
      (16 / 5) * iteratedDerivWithin 3 f (Icc 0 ℓ) 0| ≤
      c3Ab3Ca α * y3Semi α ℓ f * τ ^ (α - 1 / 2) := by
  rcases hτ.1.eq_or_lt with h0 | ht
  · rw [← h0, abelM3_zero, sub_self, abs_zero]
    have hc1 := yc1_nonneg hα.1
    have hb : 0 < α - 1 / 2 := by linarith [hα.1]
    have hS : 0 ≤ y3Semi α ℓ f := wSemi_nonneg
    unfold c3Ab3Ca
    positivity
  · exact c3Ab3_M3_vertex hα hℓ1 hf ⟨ht, hτ.2⟩

/-- Graph node C3-AB3#holder-bound (L.215), weighted increment bound. -/
lemma c3Ab3_wq_bound {α ℓ : ℝ} (hα : 1 / 2 < α ∧ α < 1) {f : ℝ → ℝ}
    (hf : MemY3 α ℓ f) {τ x : ℝ} (hτ : τ ∈ Ioc 0 ℓ)
    (hx1 : 1 / 2 ≤ x) (hx2 : x < 1) :
    |iteratedDerivWithin 3 f (Icc 0 ℓ) τ - iteratedDerivWithin 3 f (Icc 0 ℓ) (τ * x)| ≤
      y3Semi α ℓ f * τ ^ (α - 1 / 2) * (1 - x) ^ α := by
  obtain ⟨hiff, hsemi⟩ := c3Classes_iff (α := α) (hτ.1.trans_le hτ.2) hf.1
  have r := gtCtAb2_wq_bound hα (hiff.1 hf) hτ hx1 hx2
  rw [← hsemi] at r
  simpa only [← iter3_eq_iter2_deriv] using r

/-- Graph node C3-AB3#holder-bound step 5, far case `τ₂ ≤ 2(τ₂−τ₁)`. -/
lemma c3Ab3_holder_farCase {α ℓ : ℝ} (hα : 1 / 2 < α ∧ α < 1) (_hℓ : 0 < ℓ) (_hℓ1 : ℓ ≤ 1)
    {f : ℝ → ℝ} (hf : MemY3 α ℓ f) {τ₁ τ₂ : ℝ} (h1 : 0 ≤ τ₁) (h12 : τ₁ < τ₂) (h2 : τ₂ ≤ ℓ)
    (hfar : τ₂ ≤ 2 * (τ₂ - τ₁)) :
    |abelM3 (iteratedDerivWithin 3 f (Icc 0 ℓ)) τ₂ -
        abelM3 (iteratedDerivWithin 3 f (Icc 0 ℓ)) τ₁| ≤
      c3Ab3CM α * y3Semi α ℓ f * (τ₂ - τ₁) ^ (α - 1 / 2) := by
  set q := iteratedDerivWithin 3 f (Icc 0 ℓ) with hqdef
  set S := y3Semi α ℓ f
  set β := α - 1 / 2 with hβdef
  set Ca := c3Ab3Ca α
  set c2 := yc2 α
  set d := τ₂ - τ₁ with hddef
  have hβ : 0 < β := by rw [hβdef]; linarith [hα.1]
  have hS : 0 ≤ S := wSemi_nonneg
  have hc1 : 0 ≤ yc1 α := yc1_nonneg hα.1
  have hc2 : 0 ≤ c2 := zero_le_one.trans one_le_yc2
  have hCa : 0 ≤ Ca := by show 0 ≤ c3Ab3Ca α; unfold c3Ab3Ca; positivity
  have hd0 : 0 < d := by rw [hddef]; linarith
  have hτ2 : 0 < τ₂ := by linarith
  have hdβ : 0 ≤ d ^ β := Real.rpow_nonneg hd0.le _
  have hI1 : τ₁ ∈ Icc 0 ℓ := ⟨h1, by linarith⟩
  have hI2 : τ₂ ∈ Icc 0 ℓ := ⟨hτ2.le, h2⟩
  have hCM : c3Ab3CM α = (2 : ℝ) ^ (1 + β) * Ca + (16 / 5) * c2 + 1 / β + 2 := rfl
  have h2pow : 0 ≤ (2 : ℝ) ^ (1 + β) := Real.rpow_nonneg (by norm_num) _
  have v1 := c3Ab3_M3_vertex_closed hα _hℓ1 hf hI1
  have v2 := c3Ab3_M3_vertex_closed hα _hℓ1 hf hI2
  have hp1 : τ₁ ^ β ≤ τ₂ ^ β := Real.rpow_le_rpow h1 h12.le hβ.le
  have hp2 : τ₂ ^ β ≤ (2 * d) ^ β := Real.rpow_le_rpow hτ2.le hfar hβ.le
  have hp3 : (2 * d) ^ β = (2 : ℝ) ^ β * d ^ β := Real.mul_rpow (by norm_num) hd0.le
  have hp4 : (2 : ℝ) ^ (1 + β) = 2 * (2 : ℝ) ^ β := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one]
  have hCaS : 0 ≤ Ca * S := mul_nonneg hCa hS
  have key : |abelM3 q τ₂ - abelM3 q τ₁| ≤ (2 : ℝ) ^ (1 + β) * Ca * S * d ^ β := by
    have t := abs_sub_le (abelM3 q τ₂) ((16 / 5) * q 0) (abelM3 q τ₁)
    rw [abs_sub_comm ((16 / 5) * q 0)] at t
    have e1 : Ca * S * τ₁ ^ β ≤ Ca * S * τ₂ ^ β := mul_le_mul_of_nonneg_left hp1 hCaS
    have e2 : Ca * S * τ₂ ^ β ≤ Ca * S * ((2 : ℝ) ^ β * d ^ β) := by
      rw [← hp3]; exact mul_le_mul_of_nonneg_left hp2 hCaS
    rw [hp4]
    nlinarith
  rw [hCM]
  have hrest : 0 ≤ ((16 / 5) * c2 + 1 / β + 2) * S * d ^ β := by positivity
  nlinarith

/-- Graph node C3-AB3#holder-bound step 5, term (B). -/
lemma c3Ab3_holder_termB {α ℓ : ℝ} (hα : 1 / 2 < α ∧ α < 1) (hℓ : 0 < ℓ) (_hℓ1 : ℓ ≤ 1)
    {f : ℝ → ℝ} (hf : MemY3 α ℓ f) {τ₁ τ₂ : ℝ} (h1 : 0 ≤ τ₁) (h12 : τ₁ < τ₂) (h2 : τ₂ ≤ ℓ)
    (hnear : 2 * (τ₂ - τ₁) < τ₂) :
    |(∫ x in (0 : ℝ)..1, x ^ 2 * iteratedDerivWithin 3 f (Icc 0 ℓ) (τ₂ * x) *
          (1 - x) ^ (-(1 / 2 : ℝ))) -
        ∫ x in (0 : ℝ)..1, x ^ 2 * iteratedDerivWithin 3 f (Icc 0 ℓ) (τ₁ * x) *
          (1 - x) ^ (-(1 / 2 : ℝ))| ≤
      (16 / 15) * (yc2 α * y3Semi α ℓ f * (τ₂ - τ₁) ^ (α - 1 / 2)) := by
  set q := iteratedDerivWithin 3 f (Icc 0 ℓ) with hqdef
  set S := y3Semi α ℓ f
  set β := α - 1 / 2 with hβdef
  set Ca := c3Ab3Ca α
  set c2 := yc2 α
  set d := τ₂ - τ₁ with hddef
  have hβ : 0 < β := by rw [hβdef]; linarith [hα.1]
  have hS : 0 ≤ S := wSemi_nonneg
  have hc1 : 0 ≤ yc1 α := yc1_nonneg hα.1
  have hc2 : 0 ≤ c2 := zero_le_one.trans one_le_yc2
  have hCa : 0 ≤ Ca := by show 0 ≤ c3Ab3Ca α; unfold c3Ab3Ca; positivity
  have hd0 : 0 < d := by rw [hddef]; linarith
  have hτ2 : 0 < τ₂ := by linarith
  have hdβ : 0 ≤ d ^ β := Real.rpow_nonneg hd0.le _
  have hI1 : τ₁ ∈ Icc 0 ℓ := ⟨h1, by linarith⟩
  have hI2 : τ₂ ∈ Icc 0 ℓ := ⟨hτ2.le, h2⟩
  have hCM : c3Ab3CM α = (2 : ℝ) ^ (1 + β) * Ca + (16 / 5) * c2 + 1 / β + 2 := rfl
  have h2pow : 0 ≤ (2 : ℝ) ^ (1 + β) := Real.rpow_nonneg (by norm_num) _
  have hfar : 2 * d < τ₂ := hnear
  have hτ1 : 0 < τ₁ := by linarith
  set ε := d / τ₂ with hεdef
  have hε0 : 0 < ε := div_pos hd0 hτ2
  have hε2 : ε < 1 / 2 := by rw [hεdef, div_lt_iff₀ hτ2]; linarith
  have hεd : τ₂ * ε = d := by rw [hεdef]; field_simp
  have hmem : ∀ τ ∈ Icc 0 ℓ, ∀ x ∈ Icc (0 : ℝ) 1, τ * x ∈ Icc 0 ℓ := by
    intro τ hτ x hx
    exact ⟨mul_nonneg hτ.1 hx.1, by nlinarith [hτ.1, hτ.2, hx.1, hx.2]⟩
  have hU : UniqueDiffOn ℝ (Icc 0 ℓ) := uniqueDiffOn_Icc hℓ
  have hqc : ContinuousOn q (Icc 0 ℓ) := by
    have h2 := hf.1.continuousOn_iteratedDerivWithin (m := 3) le_rfl hU
    simpa [hqdef] using h2
  have hqτx : ∀ τ ∈ Icc 0 ℓ, ContinuousOn (fun x => q (τ * x)) (uIcc (0 : ℝ) 1) := by
    intro τ hτ
    refine hqc.comp (by fun_prop) (fun x hx => hmem τ hτ x ?_)
    rwa [uIcc_of_le zero_le_one] at hx
  have hY2 : ∀ x ∈ Icc 0 ℓ, ∀ y ∈ Icc 0 ℓ, |q x - q y| ≤ c2 * S * |x - y| ^ β :=
    fun x hx y hy => c3q_holder hα hℓ hf hx hy
  -- term (B)
  have hk : IntervalIntegrable (fun x : ℝ => (1 - x) ^ (-(1 / 2 : ℝ))) volume 0 1 :=
    intervalIntegrable_one_sub_rpow
  have hxk : IntervalIntegrable (fun x : ℝ => x ^ 2 * (1 - x) ^ (-(1 / 2 : ℝ))) volume 0 1 :=
    hk.continuousOn_mul (by fun_prop)
  have hG2i : ∀ τ ∈ Icc 0 ℓ,
      IntervalIntegrable (fun x => x ^ 2 * q (τ * x) * (1 - x) ^ (-(1 / 2 : ℝ))) volume 0 1 :=
    fun τ hτ => hk.continuousOn_mul (f := fun x => (1 - x) ^ (-(1 / 2 : ℝ)))
      (g := fun x => x ^ 2 * q (τ * x)) ((continuousOn_pow 2).mul (hqτx τ hτ))
  set G2 : ℝ → ℝ := fun τ => ∫ x in (0 : ℝ)..1, x ^ 2 * q (τ * x) * (1 - x) ^ (-(1 / 2 : ℝ))
  have hB : |G2 τ₂ - G2 τ₁| ≤ (16 / 15) * (c2 * S * d ^ β) := by
    have e : G2 τ₂ - G2 τ₁ =
        ∫ x in (0 : ℝ)..1, x ^ 2 * (q (τ₂ * x) - q (τ₁ * x)) * (1 - x) ^ (-(1 / 2 : ℝ)) := by
      simp only [G2]
      rw [← intervalIntegral.integral_sub (hG2i τ₂ hI2) (hG2i τ₁ hI1)]
      refine intervalIntegral.integral_congr fun x _ => ?_
      ring
    rw [e]
    have hb := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) zero_le_one
      (f := fun x => x ^ 2 * (q (τ₂ * x) - q (τ₁ * x)) * (1 - x) ^ (-(1 / 2 : ℝ)))
      (g := fun x => (c2 * S * d ^ β) * (x ^ 2 * (1 - x) ^ (-(1 / 2 : ℝ))))
      (Eventually.of_forall fun x hx => by
        have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
        have hv := hY2 (τ₂ * x) (hmem τ₂ hI2 x hxI) (τ₁ * x) (hmem τ₁ hI1 x hxI)
        have hdx : |τ₂ * x - τ₁ * x| = d * x := by
          rw [show τ₂ * x - τ₁ * x = d * x by rw [hddef]; ring,
            abs_of_nonneg (mul_nonneg hd0.le hx.1.le)]
        have hpow : (d * x) ^ β ≤ d ^ β := by
          calc (d * x) ^ β ≤ (d * 1) ^ β :=
                Real.rpow_le_rpow (mul_nonneg hd0.le hx.1.le)
                  (mul_le_mul_of_nonneg_left hx.2 hd0.le) hβ.le
            _ = d ^ β := by rw [mul_one]
        rw [hdx] at hv
        have hq' : |q (τ₂ * x) - q (τ₁ * x)| ≤ c2 * S * d ^ β :=
          hv.trans (mul_le_mul_of_nonneg_left hpow (mul_nonneg hc2 hS))
        have hk0 : 0 ≤ (1 - x) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith [hx.2]) _
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg x), abs_of_nonneg hk0]
        calc x ^ 2 * |q (τ₂ * x) - q (τ₁ * x)| * (1 - x) ^ (-(1 / 2 : ℝ))
            ≤ x ^ 2 * (c2 * S * d ^ β) * (1 - x) ^ (-(1 / 2 : ℝ)) := by
              gcongr
          _ = _ := by ring)
      (hxk.const_mul _)
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, integral_x2_kernel] at hb
    linarith
  exact hB

/-- Graph node C3-AB3#holder-bound step 5, term (C) near `x = 1`. -/
lemma c3Ab3_holder_nearPiece {α ℓ : ℝ} (hα : 1 / 2 < α ∧ α < 1) (hℓ : 0 < ℓ) (_hℓ1 : ℓ ≤ 1)
    {f : ℝ → ℝ} (hf : MemY3 α ℓ f) {τ₁ τ₂ : ℝ} (h1 : 0 ≤ τ₁) (h12 : τ₁ < τ₂) (h2 : τ₂ ≤ ℓ)
    (hnear : 2 * (τ₂ - τ₁) < τ₂) :
    |∫ x in (1 - (τ₂ - τ₁) / τ₂)..1, (x ^ 2 * (iteratedDerivWithin 3 f (Icc 0 ℓ) τ₂ - iteratedDerivWithin 3 f (Icc 0 ℓ) (τ₂ * x)) *
          (1 - x) ^ (-(3 / 2 : ℝ)) -
        x ^ 2 * (iteratedDerivWithin 3 f (Icc 0 ℓ) τ₁ - iteratedDerivWithin 3 f (Icc 0 ℓ) (τ₁ * x)) *
          (1 - x) ^ (-(3 / 2 : ℝ)))| ≤
      2 * y3Semi α ℓ f * (τ₂ - τ₁) ^ (α - 1 / 2) / (α - 1 / 2) := by
  set q := iteratedDerivWithin 3 f (Icc 0 ℓ) with hqdef
  set S := y3Semi α ℓ f
  set β := α - 1 / 2 with hβdef
  set Ca := c3Ab3Ca α
  set c2 := yc2 α
  set d := τ₂ - τ₁ with hddef
  have hβ : 0 < β := by rw [hβdef]; linarith [hα.1]
  have hS : 0 ≤ S := wSemi_nonneg
  have hc1 : 0 ≤ yc1 α := yc1_nonneg hα.1
  have hc2 : 0 ≤ c2 := zero_le_one.trans one_le_yc2
  have hCa : 0 ≤ Ca := by show 0 ≤ c3Ab3Ca α; unfold c3Ab3Ca; positivity
  have hd0 : 0 < d := by rw [hddef]; linarith
  have hτ2 : 0 < τ₂ := by linarith
  have hdβ : 0 ≤ d ^ β := Real.rpow_nonneg hd0.le _
  have hI1 : τ₁ ∈ Icc 0 ℓ := ⟨h1, by linarith⟩
  have hI2 : τ₂ ∈ Icc 0 ℓ := ⟨hτ2.le, h2⟩
  have hCM : c3Ab3CM α = (2 : ℝ) ^ (1 + β) * Ca + (16 / 5) * c2 + 1 / β + 2 := rfl
  have h2pow : 0 ≤ (2 : ℝ) ^ (1 + β) := Real.rpow_nonneg (by norm_num) _
  have hfar : 2 * d < τ₂ := hnear
  have hτ1 : 0 < τ₁ := by linarith
  set ε := d / τ₂ with hεdef
  have hε0 : 0 < ε := div_pos hd0 hτ2
  have hε2 : ε < 1 / 2 := by rw [hεdef, div_lt_iff₀ hτ2]; linarith
  have hεd : τ₂ * ε = d := by rw [hεdef]; field_simp
  have hmem : ∀ τ ∈ Icc 0 ℓ, ∀ x ∈ Icc (0 : ℝ) 1, τ * x ∈ Icc 0 ℓ := by
    intro τ hτ x hx
    exact ⟨mul_nonneg hτ.1 hx.1, by nlinarith [hτ.1, hτ.2, hx.1, hx.2]⟩
  have hU : UniqueDiffOn ℝ (Icc 0 ℓ) := uniqueDiffOn_Icc hℓ
  have hqc : ContinuousOn q (Icc 0 ℓ) := by
    have h2 := hf.1.continuousOn_iteratedDerivWithin (m := 3) le_rfl hU
    simpa [hqdef] using h2
  have hqτx : ∀ τ ∈ Icc 0 ℓ, ContinuousOn (fun x => q (τ * x)) (uIcc (0 : ℝ) 1) := by
    intro τ hτ
    refine hqc.comp (by fun_prop) (fun x hx => hmem τ hτ x ?_)
    rwa [uIcc_of_le zero_le_one] at hx
  have hY2 : ∀ x ∈ Icc 0 ℓ, ∀ y ∈ Icc 0 ℓ, |q x - q y| ≤ c2 * S * |x - y| ^ β :=
    fun x hx y hy => c3q_holder hα hℓ hf hx hy
  set K1f : ℝ → ℝ → ℝ := fun τ x => x ^ 2 * (q τ - q (τ * x)) * (1 - x) ^ (-(3 / 2 : ℝ))
  set D : ℝ → ℝ := fun x => K1f τ₂ x - K1f τ₁ x
  -- near piece
  have hτβ : τ₁ ^ β ≤ τ₂ ^ β := Real.rpow_le_rpow hτ1.le h12.le hβ.le
  have hτ2β : 0 ≤ τ₂ ^ β := Real.rpow_nonneg hτ2.le _
  have hnear_pt : ∀ x ∈ Ioc (1 - ε) 1,
      ‖D x‖ ≤ (2 * S * τ₂ ^ β) * (1 - x) ^ (β - 1) := by
    intro x hx
    rcases hx.2.lt_or_eq with hx1 | hx1
    · have hxh : 1 / 2 ≤ x := by linarith [hx.1]
      have hpos : 0 < 1 - x := by linarith
      have w2 := c3Ab3_wq_bound hα hf ⟨hτ2, h2⟩ hxh hx1
      have w1 := c3Ab3_wq_bound hα hf ⟨hτ1, by linarith⟩ hxh hx1
      have hcomb : (1 - x) ^ α * (1 - x) ^ (-(3 / 2 : ℝ)) = (1 - x) ^ (β - 1) := by
        rw [← Real.rpow_add hpos]; congr 1; rw [hβdef]; ring
      have hk0 : 0 ≤ (1 - x) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg hpos.le _
      have hx0 : 0 ≤ x := by linarith
      have hα0 : 0 ≤ (1 - x) ^ α := Real.rpow_nonneg hpos.le _
      have hsum : |(q τ₂ - q (τ₂ * x)) - (q τ₁ - q (τ₁ * x))| ≤
          2 * S * τ₂ ^ β * (1 - x) ^ α := by
        have := abs_sub (q τ₂ - q (τ₂ * x)) (q τ₁ - q (τ₁ * x))
        have e : S * τ₁ ^ β * (1 - x) ^ α ≤ S * τ₂ ^ β * (1 - x) ^ α := by
          gcongr
        linarith
      have eD : D x = x ^ 2 * ((q τ₂ - q (τ₂ * x)) - (q τ₁ - q (τ₁ * x))) *
          (1 - x) ^ (-(3 / 2 : ℝ)) := by simp only [D, K1f]; ring
      rw [eD, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg x), abs_of_nonneg hk0]
      calc x ^ 2 * |(q τ₂ - q (τ₂ * x)) - (q τ₁ - q (τ₁ * x))| * (1 - x) ^ (-(3 / 2 : ℝ))
          ≤ 1 * (2 * S * τ₂ ^ β * (1 - x) ^ α) * (1 - x) ^ (-(3 / 2 : ℝ)) := by
            gcongr
            exact pow_le_one₀ hx0 hx.2
        _ = (2 * S * τ₂ ^ β) * ((1 - x) ^ α * (1 - x) ^ (-(3 / 2 : ℝ))) := by ring
        _ = _ := by rw [hcomb]
    · subst hx1
      simp [D, K1f, Real.zero_rpow (show (-(3 / 2 : ℝ)) ≠ 0 by norm_num)]
      exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hS) hτ2β)
        (Real.rpow_nonneg le_rfl _)
  have hnear : |∫ x in (1 - ε)..1, D x| ≤ 2 * S * d ^ β / β := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (by linarith)
      (f := D) (g := fun x => (2 * S * τ₂ ^ β) * (1 - x) ^ (β - 1))
      (Eventually.of_forall fun x hx => hnear_pt x hx)
      ((intervalIntegrable_one_sub_rpow_near hβ).const_mul _)
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul,
      integral_one_sub_rpow_near hβ] at hb
    have e : τ₂ ^ β * ε ^ β = d ^ β := by
      rw [← Real.mul_rpow hτ2.le hε0.le, hεd]
    calc |∫ x in (1 - ε)..1, D x| ≤ 2 * S * τ₂ ^ β * (ε ^ β / β) := hb
      _ = 2 * S * (τ₂ ^ β * ε ^ β) / β := by ring
      _ = 2 * S * d ^ β / β := by rw [e]
  exact hnear

/-- Graph node C3-AB3#holder-bound step 5, term (C) away from `x = 1`. -/
lemma c3Ab3_holder_farPiece {α ℓ : ℝ} (hα : 1 / 2 < α ∧ α < 1) (hℓ : 0 < ℓ) (_hℓ1 : ℓ ≤ 1)
    {f : ℝ → ℝ} (hf : MemY3 α ℓ f) {τ₁ τ₂ : ℝ} (h1 : 0 ≤ τ₁) (h12 : τ₁ < τ₂) (h2 : τ₂ ≤ ℓ)
    (hnear : 2 * (τ₂ - τ₁) < τ₂) :
    |∫ x in (0 : ℝ)..(1 - (τ₂ - τ₁) / τ₂), (x ^ 2 * (iteratedDerivWithin 3 f (Icc 0 ℓ) τ₂ - iteratedDerivWithin 3 f (Icc 0 ℓ) (τ₂ * x)) *
          (1 - x) ^ (-(3 / 2 : ℝ)) -
        x ^ 2 * (iteratedDerivWithin 3 f (Icc 0 ℓ) τ₁ - iteratedDerivWithin 3 f (Icc 0 ℓ) (τ₁ * x)) *
          (1 - x) ^ (-(3 / 2 : ℝ)))| ≤
      4 * y3Semi α ℓ f * (τ₂ - τ₁) ^ (α - 1 / 2) := by
  set q := iteratedDerivWithin 3 f (Icc 0 ℓ) with hqdef
  set S := y3Semi α ℓ f
  set β := α - 1 / 2 with hβdef
  set Ca := c3Ab3Ca α
  set c2 := yc2 α
  set d := τ₂ - τ₁ with hddef
  have hβ : 0 < β := by rw [hβdef]; linarith [hα.1]
  have hS : 0 ≤ S := wSemi_nonneg
  have hc1 : 0 ≤ yc1 α := yc1_nonneg hα.1
  have hc2 : 0 ≤ c2 := zero_le_one.trans one_le_yc2
  have hCa : 0 ≤ Ca := by show 0 ≤ c3Ab3Ca α; unfold c3Ab3Ca; positivity
  have hd0 : 0 < d := by rw [hddef]; linarith
  have hτ2 : 0 < τ₂ := by linarith
  have hdβ : 0 ≤ d ^ β := Real.rpow_nonneg hd0.le _
  have hI1 : τ₁ ∈ Icc 0 ℓ := ⟨h1, by linarith⟩
  have hI2 : τ₂ ∈ Icc 0 ℓ := ⟨hτ2.le, h2⟩
  have hCM : c3Ab3CM α = (2 : ℝ) ^ (1 + β) * Ca + (16 / 5) * c2 + 1 / β + 2 := rfl
  have h2pow : 0 ≤ (2 : ℝ) ^ (1 + β) := Real.rpow_nonneg (by norm_num) _
  have hfar : 2 * d < τ₂ := hnear
  have hτ1 : 0 < τ₁ := by linarith
  set ε := d / τ₂ with hεdef
  have hε0 : 0 < ε := div_pos hd0 hτ2
  have hε2 : ε < 1 / 2 := by rw [hεdef, div_lt_iff₀ hτ2]; linarith
  have hεd : τ₂ * ε = d := by rw [hεdef]; field_simp
  have hmem : ∀ τ ∈ Icc 0 ℓ, ∀ x ∈ Icc (0 : ℝ) 1, τ * x ∈ Icc 0 ℓ := by
    intro τ hτ x hx
    exact ⟨mul_nonneg hτ.1 hx.1, by nlinarith [hτ.1, hτ.2, hx.1, hx.2]⟩
  have hU : UniqueDiffOn ℝ (Icc 0 ℓ) := uniqueDiffOn_Icc hℓ
  have hqc : ContinuousOn q (Icc 0 ℓ) := by
    have h2 := hf.1.continuousOn_iteratedDerivWithin (m := 3) le_rfl hU
    simpa [hqdef] using h2
  have hqτx : ∀ τ ∈ Icc 0 ℓ, ContinuousOn (fun x => q (τ * x)) (uIcc (0 : ℝ) 1) := by
    intro τ hτ
    refine hqc.comp (by fun_prop) (fun x hx => hmem τ hτ x ?_)
    rwa [uIcc_of_le zero_le_one] at hx
  have hY2 : ∀ x ∈ Icc 0 ℓ, ∀ y ∈ Icc 0 ℓ, |q x - q y| ≤ c2 * S * |x - y| ^ β :=
    fun x hx y hy => c3q_holder hα hℓ hf hx hy
  set K1f : ℝ → ℝ → ℝ := fun τ x => x ^ 2 * (q τ - q (τ * x)) * (1 - x) ^ (-(3 / 2 : ℝ))
  set D : ℝ → ℝ := fun x => K1f τ₂ x - K1f τ₁ x
  -- far piece
  have hτ2h : 0 < τ₂ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hτ2 _
  have hfirst : τ₂ ^ (1 / 2 : ℝ) * |q τ₂ - q τ₁| ≤ S * d ^ α := by
    have hdd : |τ₂ - τ₁| = d := abs_of_pos hd0
    have hw := le_wSemi (m := 3) (α := α) (ℓ := ℓ) (f := f) hf.2 hτ2 h2 h1 (by linarith)
      (by rw [hdd]; exact hd0) (by rw [hdd]; linarith)
    rwa [hdd] at hw
  have hfar_pt : ∀ x ∈ Ioc (0 : ℝ) (1 - ε),
      ‖D x‖ ≤ (2 * S * d ^ α * τ₂ ^ (-(1 / 2 : ℝ))) * (1 - x) ^ (-(3 / 2 : ℝ)) := by
    intro x hx
    have hx0 : 0 < x := hx.1
    have hx1 : x ≤ 1 := by linarith [hx.2]
    have hpos : 0 < 1 - x := by linarith [hx.2]
    have hk0 : 0 ≤ (1 - x) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg hpos.le _
    -- second difference at base `τ₂ x`
    have hsecond : τ₂ ^ (1 / 2 : ℝ) * (x * |q (τ₂ * x) - q (τ₁ * x)|) ≤ S * d ^ α := by
      have hdx : |τ₂ * x - τ₁ * x| = d * x := by
        rw [show τ₂ * x - τ₁ * x = d * x by rw [hddef]; ring,
          abs_of_pos (mul_pos hd0 hx0)]
      have hb2 : τ₂ * x ∈ Icc 0 ℓ := hmem τ₂ hI2 x ⟨hx0.le, hx1⟩
      have hb1 : τ₁ * x ∈ Icc 0 ℓ := hmem τ₁ hI1 x ⟨hx0.le, hx1⟩
      have hw := le_wSemi (m := 3) (α := α) (ℓ := ℓ) (f := f) hf.2 (mul_pos hτ2 hx0) hb2.2
        hb1.1 hb1.2 (by rw [hdx]; exact mul_pos hd0 hx0) (by rw [hdx]; nlinarith)
      rw [hdx, Real.mul_rpow hτ2.le hx0.le, Real.mul_rpow hd0.le hx0.le] at hw
      change τ₂ ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) * |q (τ₂ * x) - q (τ₁ * x)| ≤
        S * (d ^ α * x ^ α) at hw
      have hxh : x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := rpow_half_mul_self hx0
      have hxh1 : x ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hx0.le hx1 (by norm_num)
      have hxα : x ^ α ≤ 1 := Real.rpow_le_one hx0.le hx1 (by linarith [hα.1])
      have hxh0 : 0 ≤ x ^ (1 / 2 : ℝ) := Real.rpow_nonneg hx0.le _
      have hdα : 0 ≤ d ^ α := Real.rpow_nonneg hd0.le _
      calc τ₂ ^ (1 / 2 : ℝ) * (x * |q (τ₂ * x) - q (τ₁ * x)|)
          = x ^ (1 / 2 : ℝ) * (τ₂ ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) *
              |q (τ₂ * x) - q (τ₁ * x)|) := by
            calc τ₂ ^ (1 / 2 : ℝ) * (x * |q (τ₂ * x) - q (τ₁ * x)|)
                = τ₂ ^ (1 / 2 : ℝ) * ((x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ)) *
                    |q (τ₂ * x) - q (τ₁ * x)|) := by rw [hxh]
              _ = _ := by ring
        _ ≤ x ^ (1 / 2 : ℝ) * (S * (d ^ α * x ^ α)) := by gcongr
        _ ≤ 1 * (S * (d ^ α * 1)) := by
            gcongr
        _ = S * d ^ α := by ring
    have hfirst' : τ₂ ^ (1 / 2 : ℝ) * (x * |q τ₂ - q τ₁|) ≤ S * d ^ α := by
      calc τ₂ ^ (1 / 2 : ℝ) * (x * |q τ₂ - q τ₁|) ≤ τ₂ ^ (1 / 2 : ℝ) * (1 * |q τ₂ - q τ₁|) := by
            gcongr
        _ = τ₂ ^ (1 / 2 : ℝ) * |q τ₂ - q τ₁| := by ring
        _ ≤ S * d ^ α := hfirst
    have hsum : τ₂ ^ (1 / 2 : ℝ) * (x * |(q τ₂ - q (τ₂ * x)) - (q τ₁ - q (τ₁ * x))|) ≤
        2 * S * d ^ α := by
      have e : (q τ₂ - q (τ₂ * x)) - (q τ₁ - q (τ₁ * x)) =
          (q τ₂ - q τ₁) - (q (τ₂ * x) - q (τ₁ * x)) := by ring
      rw [e]
      have t := abs_sub (q τ₂ - q τ₁) (q (τ₂ * x) - q (τ₁ * x))
      have t' : τ₂ ^ (1 / 2 : ℝ) * (x * |(q τ₂ - q τ₁) - (q (τ₂ * x) - q (τ₁ * x))|) ≤
          τ₂ ^ (1 / 2 : ℝ) * (x * |q τ₂ - q τ₁|) +
            τ₂ ^ (1 / 2 : ℝ) * (x * |q (τ₂ * x) - q (τ₁ * x)|) := by
        rw [← mul_add, ← mul_add]
        gcongr
      linarith
    have hinv : τ₂ ^ (1 / 2 : ℝ) * τ₂ ^ (-(1 / 2 : ℝ)) = 1 := rpow_half_mul_rpow_neg_half hτ2
    have hninv : 0 ≤ τ₂ ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hτ2.le _
    have hsum' : x * |(q τ₂ - q (τ₂ * x)) - (q τ₁ - q (τ₁ * x))| ≤
        2 * S * d ^ α * τ₂ ^ (-(1 / 2 : ℝ)) := by
      have := mul_le_mul_of_nonneg_right hsum hninv
      calc x * |(q τ₂ - q (τ₂ * x)) - (q τ₁ - q (τ₁ * x))|
          = τ₂ ^ (1 / 2 : ℝ) * τ₂ ^ (-(1 / 2 : ℝ)) *
              (x * |(q τ₂ - q (τ₂ * x)) - (q τ₁ - q (τ₁ * x))|) := by rw [hinv, one_mul]
        _ = τ₂ ^ (1 / 2 : ℝ) * (x * |(q τ₂ - q (τ₂ * x)) - (q τ₁ - q (τ₁ * x))|) *
              τ₂ ^ (-(1 / 2 : ℝ)) := by ring
        _ ≤ _ := this
    have eD : D x = x ^ 2 * ((q τ₂ - q (τ₂ * x)) - (q τ₁ - q (τ₁ * x))) *
        (1 - x) ^ (-(3 / 2 : ℝ)) := by simp only [D, K1f]; ring
    rw [eD, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg x), abs_of_nonneg hk0]
    have hx2 : x ^ 2 ≤ x := by nlinarith
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hx2 (abs_nonneg _)).trans hsum') hk0
  have hfar : |∫ x in (0 : ℝ)..(1 - ε), D x| ≤ 4 * S * d ^ β := by
    have hcont : ContinuousOn (fun x : ℝ => (1 - x) ^ (-(3 / 2 : ℝ))) (uIcc 0 (1 - ε)) := by
      rw [uIcc_of_le (by linarith)]
      exact ContinuousOn.rpow_const (by fun_prop) (fun x hx => Or.inl (by linarith [hx.2]))
    have hb := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (by linarith)
      (f := D) (g := fun x => (2 * S * d ^ α * τ₂ ^ (-(1 / 2 : ℝ))) * (1 - x) ^ (-(3 / 2 : ℝ)))
      (Eventually.of_forall fun x hx => hfar_pt x hx)
      ((hcont.intervalIntegrable).const_mul _)
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul] at hb
    have hI := integral_one_sub_rpow_far hε0 (by linarith)
    have hc0 : 0 ≤ 2 * S * d ^ α * τ₂ ^ (-(1 / 2 : ℝ)) := by positivity
    have e : τ₂ ^ (-(1 / 2 : ℝ)) * ε ^ (-(1 / 2 : ℝ)) = d ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.mul_rpow hτ2.le hε0.le, hεd]
    have e2 : d ^ α * d ^ (-(1 / 2 : ℝ)) = d ^ β := by
      have hab' : α + -(1 / 2 : ℝ) = β := by rw [hβdef]; ring
      rw [← Real.rpow_add hd0, hab']
    calc |∫ x in (0 : ℝ)..(1 - ε), D x|
        ≤ 2 * S * d ^ α * τ₂ ^ (-(1 / 2 : ℝ)) *
            ∫ x in (0 : ℝ)..(1 - ε), (1 - x) ^ (-(3 / 2 : ℝ)) := hb
      _ ≤ 2 * S * d ^ α * τ₂ ^ (-(1 / 2 : ℝ)) * (2 * ε ^ (-(1 / 2 : ℝ))) := by gcongr
      _ = 4 * S * (d ^ α * (τ₂ ^ (-(1 / 2 : ℝ)) * ε ^ (-(1 / 2 : ℝ)))) := by ring
      _ = 4 * S * d ^ β := by rw [e, e2]
  exact hfar

/-- Graph node C3-AB3#holder-bound, step 5: for `0 ≤ τ₁ < τ₂ ≤ ℓ`,
`|𝔐[f″](τ₂) − 𝔐[f″](τ₁)| ≤ C_𝔐[f]_𝒴 (τ₂ − τ₁)^β`. -/
theorem c3Ab3_M_holder {α ℓ : ℝ} (hα : 1 / 2 < α ∧ α < 1) (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1)
    {f : ℝ → ℝ} (hf : MemY3 α ℓ f) {τ₁ τ₂ : ℝ} (h1 : 0 ≤ τ₁) (h12 : τ₁ < τ₂) (h2 : τ₂ ≤ ℓ) :
    |abelM3 (iteratedDerivWithin 3 f (Icc 0 ℓ)) τ₂ -
        abelM3 (iteratedDerivWithin 3 f (Icc 0 ℓ)) τ₁| ≤
      c3Ab3CM α * y3Semi α ℓ f * (τ₂ - τ₁) ^ (α - 1 / 2) := by
  by_cases hfar0 : τ₂ ≤ 2 * (τ₂ - τ₁)
  · exact c3Ab3_holder_farCase hα hℓ hℓ1 hf h1 h12 h2 hfar0
  have hnear0 : 2 * (τ₂ - τ₁) < τ₂ := lt_of_not_ge hfar0
  have hBl := c3Ab3_holder_termB hα hℓ hℓ1 hf h1 h12 h2 hnear0
  have hNl := c3Ab3_holder_nearPiece hα hℓ hℓ1 hf h1 h12 h2 hnear0
  have hFl := c3Ab3_holder_farPiece hα hℓ hℓ1 hf h1 h12 h2 hnear0
  set q := iteratedDerivWithin 3 f (Icc 0 ℓ) with hqdef
  set S := y3Semi α ℓ f
  set β := α - 1 / 2 with hβdef
  set Ca := c3Ab3Ca α
  set c2 := yc2 α
  set d := τ₂ - τ₁ with hddef
  have hβ : 0 < β := by rw [hβdef]; linarith [hα.1]
  have hS : 0 ≤ S := wSemi_nonneg
  have hc1 : 0 ≤ yc1 α := yc1_nonneg hα.1
  have hc2 : 0 ≤ c2 := zero_le_one.trans one_le_yc2
  have hCa : 0 ≤ Ca := by show 0 ≤ c3Ab3Ca α; unfold c3Ab3Ca; positivity
  have hd0 : 0 < d := by rw [hddef]; linarith
  have hτ2 : 0 < τ₂ := by linarith
  have hdβ : 0 ≤ d ^ β := Real.rpow_nonneg hd0.le _
  have hI1 : τ₁ ∈ Icc 0 ℓ := ⟨h1, by linarith⟩
  have hI2 : τ₂ ∈ Icc 0 ℓ := ⟨hτ2.le, h2⟩
  have hCM : c3Ab3CM α = (2 : ℝ) ^ (1 + β) * Ca + (16 / 5) * c2 + 1 / β + 2 := rfl
  have h2pow : 0 ≤ (2 : ℝ) ^ (1 + β) := Real.rpow_nonneg (by norm_num) _
  have hfar : 2 * d < τ₂ := hnear0
  have hτ1 : 0 < τ₁ := by linarith
  set ε := d / τ₂ with hεdef
  have hε0 : 0 < ε := div_pos hd0 hτ2
  have hε2 : ε < 1 / 2 := by rw [hεdef, div_lt_iff₀ hτ2]; linarith
  have hεd : τ₂ * ε = d := by rw [hεdef]; field_simp
  have hmem : ∀ τ ∈ Icc 0 ℓ, ∀ x ∈ Icc (0 : ℝ) 1, τ * x ∈ Icc 0 ℓ := by
    intro τ hτ x hx
    exact ⟨mul_nonneg hτ.1 hx.1, by nlinarith [hτ.1, hτ.2, hx.1, hx.2]⟩
  have hU : UniqueDiffOn ℝ (Icc 0 ℓ) := uniqueDiffOn_Icc hℓ
  have hqc : ContinuousOn q (Icc 0 ℓ) := by
    have h2 := hf.1.continuousOn_iteratedDerivWithin (m := 3) le_rfl hU
    simpa [hqdef] using h2
  have hqτx : ∀ τ ∈ Icc 0 ℓ, ContinuousOn (fun x => q (τ * x)) (uIcc (0 : ℝ) 1) := by
    intro τ hτ
    refine hqc.comp (by fun_prop) (fun x hx => hmem τ hτ x ?_)
    rwa [uIcc_of_le zero_le_one] at hx
  have hY2 : ∀ x ∈ Icc 0 ℓ, ∀ y ∈ Icc 0 ℓ, |q x - q y| ≤ c2 * S * |x - y| ^ β :=
    fun x hx y hy => c3q_holder hα hℓ hf hx hy
  -- term (A)
  have hA : |q τ₂ - q τ₁| ≤ c2 * S * d ^ β := by
    have := hY2 τ₂ hI2 τ₁ hI1
    rwa [abs_of_pos (by linarith : 0 < τ₂ - τ₁)] at this
  set G2 : ℝ → ℝ := fun τ => ∫ x in (0 : ℝ)..1, x ^ 2 * q (τ * x) * (1 - x) ^ (-(1 / 2 : ℝ))
  have hB : |G2 τ₂ - G2 τ₁| ≤ (16 / 15) * (c2 * S * d ^ β) := hBl
  -- term (C)
  set K1f : ℝ → ℝ → ℝ := fun τ x => x ^ 2 * (q τ - q (τ * x)) * (1 - x) ^ (-(3 / 2 : ℝ))
  have hK1i : ∀ τ ∈ Ioc 0 ℓ, IntervalIntegrable (K1f τ) volume 0 1 :=
    fun τ hτ => c3Ab3_marchaud_integrable hα hℓ1 hf hτ
  set D : ℝ → ℝ := fun x => K1f τ₂ x - K1f τ₁ x
  have hDi : IntervalIntegrable D volume 0 1 :=
    (hK1i τ₂ ⟨hτ2, h2⟩).sub (hK1i τ₁ ⟨hτ1, by linarith⟩)
  have hsubA : uIcc (0 : ℝ) (1 - ε) ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le zero_le_one, uIcc_of_le (by linarith)]
    exact Icc_subset_Icc le_rfl (by linarith)
  have hsubB : uIcc (1 - ε) (1 : ℝ) ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le zero_le_one, uIcc_of_le (by linarith)]
    exact Icc_subset_Icc (by linarith) le_rfl
  have hDa : IntervalIntegrable D volume 0 (1 - ε) := hDi.mono_set hsubA
  have hDb : IntervalIntegrable D volume (1 - ε) 1 := hDi.mono_set hsubB
  have hKdiff : (∫ x in (0 : ℝ)..1, K1f τ₂ x) - (∫ x in (0 : ℝ)..1, K1f τ₁ x) =
      (∫ x in (0 : ℝ)..(1 - ε), D x) + ∫ x in (1 - ε)..1, D x := by
    rw [intervalIntegral.integral_add_adjacent_intervals hDa hDb,
      ← intervalIntegral.integral_sub (hK1i τ₂ ⟨hτ2, h2⟩) (hK1i τ₁ ⟨hτ1, by linarith⟩)]
  have hnear : |∫ x in (1 - ε)..1, D x| ≤ 2 * S * d ^ β / β := hNl
  have hfarP : |∫ x in (0 : ℝ)..(1 - ε), D x| ≤ 4 * S * d ^ β := hFl
  clear hBl hNl hFl
  -- assemble
  have hMval : abelM3 q τ₂ - abelM3 q τ₁ =
      (8 / 3) * (q τ₂ - q τ₁) + (1 / 2) * (G2 τ₂ - G2 τ₁) +
        (1 / 2) * ((∫ x in (0 : ℝ)..(1 - ε), D x) + ∫ x in (1 - ε)..1, D x) := by
    rw [← hKdiff]
    simp only [abelM3, G2, K1f]
    ring
  rw [hMval]
  set Ia := ∫ x in (0 : ℝ)..(1 - ε), D x
  set Ib := ∫ x in (1 - ε)..1, D x
  have t1 := abs_add_le ((8 / 3) * (q τ₂ - q τ₁) + (1 / 2) * (G2 τ₂ - G2 τ₁)) ((1 / 2) * (Ia + Ib))
  have t2 := abs_add_le ((8 / 3) * (q τ₂ - q τ₁)) ((1 / 2) * (G2 τ₂ - G2 τ₁))
  have t3 := abs_add_le Ia Ib
  have e1 : |(8 / 3 : ℝ) * (q τ₂ - q τ₁)| = (8 / 3) * |q τ₂ - q τ₁| := by
    rw [abs_mul]; norm_num
  have e2 : |(1 / 2 : ℝ) * (G2 τ₂ - G2 τ₁)| = (1 / 2) * |G2 τ₂ - G2 τ₁| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have e4 : |(1 / 2 : ℝ) * (Ia + Ib)| = (1 / 2) * |Ia + Ib| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hCaterm : 0 ≤ (2 : ℝ) ^ (1 + β) * Ca * S * d ^ β := by positivity
  rw [hCM]
  have hc2S : 0 ≤ c2 * S * d ^ β := by positivity
  calc |(8 / 3) * (q τ₂ - q τ₁) + 1 / 2 * (G2 τ₂ - G2 τ₁) + 1 / 2 * (Ia + Ib)|
      ≤ (8 / 3) * |q τ₂ - q τ₁| + (1 / 2) * |G2 τ₂ - G2 τ₁| + (1 / 2) * (|Ia| + |Ib|) := by
        linarith
    _ ≤ (8 / 3) * (c2 * S * d ^ β) + (1 / 2) * ((16 / 15) * (c2 * S * d ^ β)) +
          (1 / 2) * (4 * S * d ^ β + 2 * S * d ^ β / β) := by linarith
    _ = ((2 : ℝ) ^ (1 + β) * Ca + (16 / 5) * c2 + 1 / β + 2) * S * d ^ β -
          ((2 : ℝ) ^ (1 + β) * Ca * S * d ^ β) := by ring
    _ ≤ ((2 : ℝ) ^ (1 + β) * Ca + (16 / 5) * c2 + 1 / β + 2) * S * d ^ β := by linarith


/-- Graph node C3-AB3#holder-bound: the prescribed
constant C_M³ is nonnegative. -/
lemma c3Ab3CM_nonneg {α : ℝ} (hα : 1 / 2 < α ∧ α < 1) : 0 ≤ c3Ab3CM α := by
  have hc1 := yc1_nonneg hα.1
  have hc2 : 0 ≤ yc2 α := zero_le_one.trans one_le_yc2
  have hb : 0 < α - 1 / 2 := by linarith [hα.1]
  unfold c3Ab3CM c3Ab3Ca
  positivity

/-- Graph node C3-AB3#holder-bound: the third
within-domain derivative of F = A⁻¹f is β-Hölder, with the exact prescribed
constant C_M³ = 2^(1+β) C_a³ + (16/5)c₂ + 1/β + 2. Both distance cases
are proved in c3Ab3_M_holder; the vertex is included using the landed vertex bound. -/
theorem c3Ab3_holderBound {α ℓ : ℝ} (hα : 1 / 2 < α ∧ α < 1) (hℓ1 : ℓ ≤ 1)
    {f : ℝ → ℝ} (hf : MemY3 α ℓ f) :
    BddAbove (holderSet (α - 1 / 2) ℓ
      (iteratedDerivWithin 3 (abelInverse ℓ f) (Icc 0 ℓ))) ∧
    holderSemi (α - 1 / 2) ℓ
      (iteratedDerivWithin 3 (abelInverse ℓ f) (Icc 0 ℓ)) ≤
      c3Ab3CM α * y3Semi α ℓ f := by
  have hC : 0 ≤ c3Ab3CM α * y3Semi α ℓ f :=
    mul_nonneg (c3Ab3CM_nonneg hα) wSemi_nonneg
  have key : ∀ r ∈ holderSet (α - 1 / 2) ℓ
      (iteratedDerivWithin 3 (abelInverse ℓ f) (Icc 0 ℓ)),
      r ≤ c3Ab3CM α * y3Semi α ℓ f := by
    rintro r ⟨x, hx, y, hy, hne, rfl⟩
    have hℓ : 0 < ℓ := by
      by_contra hn
      have he : x = y := by
        have : ℓ ≤ 0 := le_of_not_gt hn
        have hxx : x = 0 := by linarith [hx.1, hx.2]
        have hyy : y = 0 := by linarith [hy.1, hy.2]
        exact hxx.trans hyy.symm
      exact hne he
    have hF3 : ∀ t ∈ Icc 0 ℓ,
        iteratedDerivWithin 3 (abelInverse ℓ f) (Icc 0 ℓ) t =
          abelM3 (iteratedDerivWithin 3 f (Icc 0 ℓ)) t := by
      intro t ht
      rcases ht.1.eq_or_lt with h0 | ht0
      · rw [← h0, abelM3_zero]
        exact (c3Ab3_vertexBound hα hℓ1 hf).2.2.1 hℓ
      · exact ((c3Ab3_formula hα hℓ1 hf).1 t ⟨ht0, ht.2⟩).2.2.2
    have hp := Real.rpow_pos_of_pos (abs_pos.2 (sub_ne_zero.2 hne)) (α - 1 / 2)
    rw [div_le_iff₀ hp, hF3 x hx, hF3 y hy]
    rcases lt_or_gt_of_ne hne with hxy | hxy
    · rw [abs_sub_comm, abs_sub_comm x y, abs_of_pos (sub_pos.2 hxy)]
      exact c3Ab3_M_holder hα hℓ hℓ1 hf hx.1 hxy hy.2
    · rw [abs_of_pos (sub_pos.2 hxy)]
      exact c3Ab3_M_holder hα hℓ hℓ1 hf hy.1 hxy hx.2
  exact ⟨⟨c3Ab3CM α * y3Semi α ℓ f, key⟩, Real.sSup_le key hC⟩

end CriticalCollapse.Ab3H

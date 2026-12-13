module

public import CriticalCollapse.Proofs.YClass.Basic
public import Mathlib.Tactic.IntervalCases

/-!
# C3-Y2³: composition of `𝒴³_α` data with `C⁴` maps

Source: L.446–459 (statement L.446–452, proof L.454–459); the class
`𝒴³_α K := c⁻¹ ≥ 1`.
-/

@[expose] public section

namespace CriticalCollapse
namespace YClass

open Set

/-- Chaining for `g‴ n = ⌈2K²⌉` steps whose bases are `≥ x/(2K)`,
`x^½|g‴(a) − g‴(b)| ≤ 4K³[g]_𝒴³ d^α` when `a, b ≥ x/(2K)` and `|a−b| ≤ K d`, `d ≤ x/2`. -/
theorem y2c_chain {α L K x d : ℝ} (hα : 1 / 2 < α ∧ α < 1) {g : ℝ → ℝ} (hg : MemY3 α L g)
    (hK : 1 ≤ K) (hx : 0 < x) (hd : 0 < d) (hdx : d ≤ x / 2) {a b : ℝ}
    (ha : x / (2 * K) ≤ a) (hb : x / (2 * K) ≤ b) (haL : a ≤ L) (hbL : b ≤ L)
    (hab : |a - b| ≤ K * d) :
    x ^ (1 / 2 : ℝ) * |iteratedDerivWithin 3 g (Icc 0 L) a - iteratedDerivWithin 3 g (Icc 0 L) b|
      ≤ 4 * K ^ 3 * y3Semi α L g * d ^ α := by
  have hK0 : 0 < K := by linarith
  set Sg := y3Semi α L g with hSg
  have hSg0 : 0 ≤ Sg := wSemi_nonneg
  set n : ℕ := ⌈2 * K ^ 2⌉₊ with hn
  have hn1 : 2 * K ^ 2 ≤ n := Nat.le_ceil _
  have hn2 : (n : ℝ) < 2 * K ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
  have hnpos : 0 < n := by exact_mod_cast (show (0 : ℝ) < n by nlinarith)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hn4 : (n : ℝ) ≤ 4 * K ^ 2 := by nlinarith
  have hm : 0 < x / (2 * K) := by positivity
  have hstep : |a - b| / n ≤ x / (2 * K) / 2 := by
    rw [div_le_iff₀ hnR]
    have : K * d ≤ x / (2 * K) / 2 * n := by
      have h1 : x / (2 * K) / 2 * (2 * K ^ 2) = K * (x / 2) := by field_simp
      have h2 : x / (2 * K) / 2 * (2 * K ^ 2) ≤ x / (2 * K) / 2 * n :=
        mul_le_mul_of_nonneg_left hn1 (by positivity)
      nlinarith
    linarith
  have hc := chain_bound (G := iteratedDerivWithin 3 g (Icc 0 L)) (L := L) (S := Sg) (α := α)
    (m := x / (2 * K)) (X := a) (Y := b) (n := n) hnpos hSg0 hm
    (fun z w hz hzL hw hwL hzw hzw2 => le_wSemi hg.2 hz hzL hw hwL hzw hzw2) ha hb haL hbL hstep
  -- `n (|a−b|/n)^α ≤ 2K² d^α`
  have hpow : (n : ℝ) * (|a - b| / n) ^ α ≤ 2 * K ^ 2 * d ^ α := by
    have h1 : (|a - b| / n) ^ α ≤ (K * d / n) ^ α :=
      Real.rpow_le_rpow (by positivity) (by gcongr) (by linarith)
    have h2 : (n : ℝ) * (K * d / n) ^ α = n ^ (1 - α) * (K ^ α * d ^ α) := by
      rw [Real.div_rpow (by positivity) hnR.le, Real.mul_rpow hK0.le hd.le,
        Real.rpow_sub hnR, Real.rpow_one]
      field_simp
    have h3 : (n : ℝ) ^ (1 - α) ≤ 2 * K := by
      have e1 : (n : ℝ) ^ (1 - α) ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hnpos) (by linarith)
      have e2 : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (4 * K ^ 2) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow hnR.le hn4 (by norm_num)
      have e3 : (4 * K ^ 2 : ℝ) ^ (1 / 2 : ℝ) = 2 * K := by
        rw [show (4 * K ^ 2 : ℝ) = (2 * K) ^ (2 : ℝ) by
          rw [Real.rpow_two]; ring, ← Real.rpow_mul (by positivity)]
        norm_num
      linarith
    have h4 : K ^ α ≤ K := by
      have := Real.rpow_le_rpow_of_exponent_le hK hα.2.le
      rwa [Real.rpow_one] at this
    have hdα : 0 ≤ d ^ α := Real.rpow_nonneg hd.le α
    have hKα : 0 ≤ K ^ α := Real.rpow_nonneg hK0.le α
    have hnα : 0 ≤ (n : ℝ) ^ (1 - α) := Real.rpow_nonneg hnR.le _
    calc (n : ℝ) * (|a - b| / n) ^ α ≤ n * (K * d / n) ^ α :=
          mul_le_mul_of_nonneg_left h1 hnR.le
      _ = n ^ (1 - α) * (K ^ α * d ^ α) := h2
      _ ≤ (2 * K) * (K * d ^ α) := by gcongr
      _ = 2 * K ^ 2 * d ^ α := by ring
  -- `x^{½} = (2K)^{½} m^{½} ≤ 2K m^{½}`
  have hxm : x ^ (1 / 2 : ℝ) = (2 * K) ^ (1 / 2 : ℝ) * (x / (2 * K)) ^ (1 / 2 : ℝ) := by
    rw [← Real.mul_rpow (by positivity) hm.le]; congr 1; field_simp
  have h2K : (2 * K) ^ (1 / 2 : ℝ) ≤ 2 * K := by
    have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ 2 * K)
      (by norm_num : (1 / 2 : ℝ) ≤ 1)
    rwa [Real.rpow_one] at this
  have hm12 : 0 ≤ (x / (2 * K)) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hm.le _
  set Δ := |iteratedDerivWithin 3 g (Icc 0 L) a - iteratedDerivWithin 3 g (Icc 0 L) b|
  have hΔ0 : 0 ≤ Δ := abs_nonneg _
  have hdα : 0 ≤ d ^ α := Real.rpow_nonneg hd.le α
  calc x ^ (1 / 2 : ℝ) * Δ = (2 * K) ^ (1 / 2 : ℝ) * ((x / (2 * K)) ^ (1 / 2 : ℝ) * Δ) := by
        rw [hxm]; ring
    _ ≤ (2 * K) * (n * (Sg * (|a - b| / n) ^ α)) := by
        gcongr
    _ = (2 * K) * Sg * ((n : ℝ) * (|a - b| / n) ^ α) := by ring
    _ ≤ (2 * K) * Sg * (2 * K ^ 2 * d ^ α) := by gcongr
    _ = 4 * K ^ 3 * Sg * d ^ α := by ring

/-- Six-term splitting of `(g∘h)‴(x) − (g∘h)‴(y)`. -/
theorem y2c_six_term {g3a g3b g2a g2b g1a g1b p q u v w z G3 G1 K H₃ H₄ d : ℝ}
    (hG3 : 0 ≤ G3) (hp : 0 ≤ p) (hpK : p ≤ K)
    (b1 : |g3b| ≤ G3) (b2 : |p ^ 3 - q ^ 3| ≤ 3 * K ^ 2 * H₃ * d)
    (b3 : |g2a - g2b| ≤ G3 * (K * d)) (b4 : |u| ≤ H₃) (b5 : |g2b| ≤ G3)
    (b6 : |p * u - q * v| ≤ (H₃ ^ 2 + K * H₃) * d) (b7 : |g1a - g1b| ≤ G3 * (K * d))
    (b8 : |w| ≤ H₃) (b9 : |g1b| ≤ G1) (b10 : |w - z| ≤ H₄ * d) :
    |(g3a * p ^ 3 + 3 * g2a * p * u + g1a * w) - (g3b * q ^ 3 + 3 * g2b * q * v + g1b * z)| ≤
      |g3a - g3b| * p ^ 3 + (G3 * (6 * K ^ 2 * H₃ + 3 * H₃ ^ 2 + 4 * K * H₃) + G1 * H₄) * d := by
  have iden :
      (g3a * p ^ 3 + 3 * g2a * p * u + g1a * w) - (g3b * q ^ 3 + 3 * g2b * q * v + g1b * z) =
      (g3a - g3b) * p ^ 3 + g3b * (p ^ 3 - q ^ 3) + 3 * ((g2a - g2b) * p * u) +
        3 * (g2b * (p * u - q * v)) + (g1a - g1b) * w + g1b * (w - z) := by ring
  rw [iden]
  have t1 : |(g3a - g3b) * p ^ 3| = |g3a - g3b| * p ^ 3 := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hp 3)]
  have t2 : |g3b * (p ^ 3 - q ^ 3)| ≤ G3 * (3 * K ^ 2 * H₃ * d) := by
    rw [abs_mul]; exact mul_le_mul b1 b2 (abs_nonneg _) hG3
  have t3 : |3 * ((g2a - g2b) * p * u)| ≤ 3 * (G3 * (K * d) * K * H₃) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
      abs_of_nonneg hp]
    have hGKd : 0 ≤ G3 * (K * d) := (abs_nonneg _).trans b3
    have hKn : 0 ≤ K := hp.trans hpK
    have := mul_le_mul (mul_le_mul b3 hpK hp hGKd) b4 (abs_nonneg _) (mul_nonneg hGKd hKn)
    linarith
  have t4 : |3 * (g2b * (p * u - q * v))| ≤ 3 * (G3 * ((H₃ ^ 2 + K * H₃) * d)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
    have := mul_le_mul b5 b6 (abs_nonneg _) hG3
    linarith
  have t5 : |(g1a - g1b) * w| ≤ G3 * (K * d) * H₃ := by
    rw [abs_mul]; exact mul_le_mul b7 b8 (abs_nonneg _) ((abs_nonneg _).trans b7)
  have t6 : |g1b * (w - z)| ≤ G1 * (H₄ * d) := by
    rw [abs_mul]; exact mul_le_mul b9 b10 (abs_nonneg _) ((abs_nonneg _).trans b9)
  have s1 := abs_add_le ((g3a - g3b) * p ^ 3 + g3b * (p ^ 3 - q ^ 3) + 3 * ((g2a - g2b) * p * u) +
    3 * (g2b * (p * u - q * v)) + (g1a - g1b) * w) (g1b * (w - z))
  have s2 := abs_add_le ((g3a - g3b) * p ^ 3 + g3b * (p ^ 3 - q ^ 3) + 3 * ((g2a - g2b) * p * u) +
    3 * (g2b * (p * u - q * v))) ((g1a - g1b) * w)
  have s3 := abs_add_le ((g3a - g3b) * p ^ 3 + g3b * (p ^ 3 - q ^ 3) +
    3 * ((g2a - g2b) * p * u)) (3 * (g2b * (p * u - q * v)))
  have s4 := abs_add_le ((g3a - g3b) * p ^ 3 + g3b * (p ^ 3 - q ^ 3)) (3 * ((g2a - g2b) * p * u))
  have s5 := abs_add_le ((g3a - g3b) * p ^ 3) (g3b * (p ^ 3 - q ^ 3))
  have : G3 * (3 * K ^ 2 * H₃ * d) + 3 * (G3 * (K * d) * K * H₃) +
      3 * (G3 * ((H₃ ^ 2 + K * H₃) * d)) + G3 * (K * d) * H₃ + G1 * (H₄ * d) =
      (G3 * (6 * K ^ 2 * H₃ + 3 * H₃ ^ 2 + 4 * K * H₃) + G1 * H₄) * d := by ring
  linarith

/-- Elementary consequences of the hypotheses of C3-Y2³ on `h ℓ > 0`. -/
theorem y2c_setup {ℓ c : ℝ} {h : ℝ → ℝ} (hh : ContDiffOn ℝ 4 h (Icc 0 ℓ)) (hℓ : 0 < ℓ)
    (h0 : h 0 = 0) (hc : 0 < c ∧ c ≤ 1)
    (hh' : ∀ x ∈ Icc (0 : ℝ) ℓ, c ≤ derivWithin h (Icc 0 ℓ) x ∧ derivWithin h (Icc 0 ℓ) x ≤ c⁻¹) :
    (∀ x ∈ Icc (0 : ℝ) ℓ, c * x ≤ h x) ∧ 0 < h ℓ ∧ MapsTo h (Icc 0 ℓ) (Icc 0 (h ℓ)) ∧
      (∀ x ∈ Icc (0 : ℝ) ℓ, c ≤ iteratedDerivWithin 1 h (Icc 0 ℓ) x ∧
        iteratedDerivWithin 1 h (Icc 0 ℓ) x ≤ c⁻¹) ∧
      (∀ x ∈ Icc (0 : ℝ) ℓ, ∀ y ∈ Icc (0 : ℝ) ℓ, |h x - h y| ≤ c⁻¹ * |x - y|) := by
  have hdh : DifferentiableOn ℝ h (Icc 0 ℓ) := hh.differentiableOn (by norm_num)
  have hlow : ∀ x ∈ Icc (0 : ℝ) ℓ, c * x ≤ h x := by
    intro x hx
    have := mul_sub_le_sub_of_le_deriv hdh (fun t ht => (hh' t ht).1) le_rfl hx.1 hx.2
    rw [h0] at this; linarith
  have hmono : ∀ x ∈ Icc (0 : ℝ) ℓ, h x ≤ h ℓ := by
    intro x hx
    have := mul_sub_le_sub_of_le_deriv hdh (fun t ht => (hh' t ht).1) hx.1 hx.2 le_rfl
    nlinarith [hx.2, hc.1]
  have hL : 0 < h ℓ := by
    have := hlow ℓ ⟨hℓ.le, le_rfl⟩
    nlinarith [hc.1]
  have hp : ∀ x ∈ Icc (0 : ℝ) ℓ, c ≤ iteratedDerivWithin 1 h (Icc 0 ℓ) x ∧
      iteratedDerivWithin 1 h (Icc 0 ℓ) x ≤ c⁻¹ := by
    intro x hx; rw [iteratedDerivWithin_one]; exact hh' x hx
  refine ⟨hlow, hL, fun x hx => ⟨?_, hmono x hx⟩, hp, ?_⟩
  · have := hlow x hx; nlinarith [hx.1, hc.1]
  · intro x hx y hy
    have := abs_sub_iter_le hh hℓ (j := 0) (B := c⁻¹) (by norm_num) (fun t ht => by
      rw [zero_add]
      exact abs_le.2 ⟨by linarith [(hp t ht).1, (hp t ht).2, inv_pos.2 hc.1], (hp t ht).2⟩)
      hx hy
    simpa only [iteratedDerivWithin_zero] using this

/-- C3-Y2³, the `C³ ‖g∘h‖_C³ ≤ (K³ + 3KH₃ + H₃)‖g‖_C³`,
`K = c⁻¹` (a slightly sharper form of `(c^(−1)+H₃)³‖g‖_C³`). -/
theorem y2c_C3 {α ℓ c H₃ : ℝ} {g h : ℝ → ℝ} (hg : MemY3 α (h ℓ) g)
    (hh : ContDiffOn ℝ 4 h (Icc 0 ℓ)) (hℓ : 0 < ℓ) (h0 : h 0 = 0) (hc : 0 < c ∧ c ≤ 1)
    (hh' : ∀ x ∈ Icc (0 : ℝ) ℓ, c ≤ derivWithin h (Icc 0 ℓ) x ∧ derivWithin h (Icc 0 ℓ) x ≤ c⁻¹)
    (hH₃ : ckNorm 3 ℓ h ≤ H₃) :
    ckNorm 3 ℓ (g ∘ h) ≤ (c⁻¹ ^ 3 + 3 * c⁻¹ * H₃ + H₃) * ckNorm 3 (h ℓ) g := by
  obtain ⟨-, hL, hmap, hp, -⟩ := y2c_setup hh hℓ h0 hc hh'
  set K := c⁻¹ with hKdef
  have hK : 1 ≤ K := one_le_inv₀ hc.1 |>.2 hc.2
  set G3 := ckNorm 3 (h ℓ) g
  have hG3 : 0 ≤ G3 := ckNorm_nonneg
  have hH0 : 0 ≤ H₃ := ckNorm_nonneg.trans hH₃
  have hh3 : ContDiffOn ℝ 3 h (Icc 0 ℓ) := hh.of_le (by norm_num)
  have hbh : ∀ j ≤ 3, ∀ x ∈ Icc (0 : ℝ) ℓ, |iteratedDerivWithin j h (Icc 0 ℓ) x| ≤ H₃ :=
    fun j hj x hx => (abs_le_ckNorm hh3 hj hx).trans hH₃
  have hbg : ∀ j ≤ 3, ∀ z ∈ Icc (0 : ℝ) (h ℓ), |iteratedDerivWithin j g (Icc 0 (h ℓ)) z| ≤ G3 :=
    fun j hj z hz => abs_le_ckNorm hg.1 hj hz
  have hK2 : K ≤ K ^ 2 := by nlinarith
  have hK3 : K ^ 2 ≤ K ^ 3 := by nlinarith
  have hK1 : 1 ≤ K ^ 3 := by nlinarith
  have hcoef : 0 ≤ K ^ 3 + 3 * K * H₃ + H₃ := by positivity
  refine ckNorm_le (mul_nonneg hcoef hG3) fun j hj x hx => ?_
  have hpx := hp x hx
  have hp0 : 0 ≤ iteratedDerivWithin 1 h (Icc 0 ℓ) x := hc.1.le.trans hpx.1
  have hpa : |iteratedDerivWithin 1 h (Icc 0 ℓ) x| ≤ K := by rw [abs_of_nonneg hp0]; exact hpx.2
  have hKH : 0 ≤ K * H₃ := by positivity
  interval_cases j
  · rw [iteratedDerivWithin_zero, Function.comp_apply]
    have := hbg 0 (by norm_num) (h x) (hmap hx)
    rw [iteratedDerivWithin_zero] at this
    nlinarith
  · rw [iter1_comp (n := 3) (by norm_num) hg.1 hh3 hmap hx, abs_mul]
    have := mul_le_mul (hbg 1 (by norm_num) (h x) (hmap hx)) hpa (abs_nonneg _) hG3
    nlinarith
  · rw [iter2_comp (n := 3) (by norm_num) hℓ hL hg.1 hh3 hmap hx]
    have t1 : |iteratedDerivWithin 2 g (Icc 0 (h ℓ)) (h x) *
        iteratedDerivWithin 1 h (Icc 0 ℓ) x ^ 2| ≤ G3 * K ^ 2 := by
      rw [abs_mul, abs_pow]
      exact mul_le_mul (hbg 2 (by norm_num) _ (hmap hx)) (pow_le_pow_left₀ (abs_nonneg _) hpa 2)
        (by positivity) hG3
    have t2 : |iteratedDerivWithin 1 g (Icc 0 (h ℓ)) (h x) * iteratedDerivWithin 2 h (Icc 0 ℓ) x|
        ≤ G3 * H₃ := by
      rw [abs_mul]
      exact mul_le_mul (hbg 1 (by norm_num) _ (hmap hx)) (hbh 2 (by norm_num) x hx)
        (abs_nonneg _) hG3
    have := abs_add_le (iteratedDerivWithin 2 g (Icc 0 (h ℓ)) (h x) *
        iteratedDerivWithin 1 h (Icc 0 ℓ) x ^ 2)
      (iteratedDerivWithin 1 g (Icc 0 (h ℓ)) (h x) * iteratedDerivWithin 2 h (Icc 0 ℓ) x)
    nlinarith
  · rw [iter3_comp (n := 3) le_rfl hℓ hL hg.1 hh3 hmap hx]
    have t1 : |iteratedDerivWithin 3 g (Icc 0 (h ℓ)) (h x) *
        iteratedDerivWithin 1 h (Icc 0 ℓ) x ^ 3| ≤ G3 * K ^ 3 := by
      rw [abs_mul, abs_pow]
      exact mul_le_mul (hbg 3 le_rfl _ (hmap hx)) (pow_le_pow_left₀ (abs_nonneg _) hpa 3)
        (by positivity) hG3
    have t2 : |3 * iteratedDerivWithin 2 g (Icc 0 (h ℓ)) (h x) *
        iteratedDerivWithin 1 h (Icc 0 ℓ) x * iteratedDerivWithin 2 h (Icc 0 ℓ) x|
        ≤ 3 * (G3 * K * H₃) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
      have := mul_le_mul (mul_le_mul (hbg 2 (by norm_num) _ (hmap hx)) hpa (abs_nonneg _) hG3)
        (hbh 2 (by norm_num) x hx) (abs_nonneg _) (by positivity)
      linarith
    have t3 : |iteratedDerivWithin 1 g (Icc 0 (h ℓ)) (h x) * iteratedDerivWithin 3 h (Icc 0 ℓ) x|
        ≤ G3 * H₃ := by
      rw [abs_mul]
      exact mul_le_mul (hbg 1 (by norm_num) _ (hmap hx)) (hbh 3 le_rfl x hx) (abs_nonneg _) hG3
    have s1 := abs_add_le (iteratedDerivWithin 3 g (Icc 0 (h ℓ)) (h x) *
        iteratedDerivWithin 1 h (Icc 0 ℓ) x ^ 3 + 3 * iteratedDerivWithin 2 g (Icc 0 (h ℓ)) (h x) *
        iteratedDerivWithin 1 h (Icc 0 ℓ) x * iteratedDerivWithin 2 h (Icc 0 ℓ) x)
      (iteratedDerivWithin 1 g (Icc 0 (h ℓ)) (h x) * iteratedDerivWithin 3 h (Icc 0 ℓ) x)
    have s2 := abs_add_le (iteratedDerivWithin 3 g (Icc 0 (h ℓ)) (h x) *
        iteratedDerivWithin 1 h (Icc 0 ℓ) x ^ 3) (3 * iteratedDerivWithin 2 g (Icc 0 (h ℓ)) (h x) *
        iteratedDerivWithin 1 h (Icc 0 ℓ) x * iteratedDerivWithin 2 h (Icc 0 ℓ) x)
    nlinarith

/-- Helper: `|p³ − q³| ≤ 3K²H d` for `p, q ∈ [0,K]`, `|p−q| ≤ H d`. -/
theorem y2c_cube_diff {p q K H d : ℝ} (hp : 0 ≤ p) (hpK : p ≤ K) (hq : 0 ≤ q) (hqK : q ≤ K)
    (hpq : |p - q| ≤ H * d) : |p ^ 3 - q ^ 3| ≤ 3 * K ^ 2 * H * d := by
  have e : p ^ 3 - q ^ 3 = (p - q) * (p ^ 2 + p * q + q ^ 2) := by ring
  have h1 : p ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ hp hpK 2
  have h2 : p * q ≤ K * K := mul_le_mul hpK hqK hq (hp.trans hpK)
  have h3 : q ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ hq hqK 2
  have hs : |p ^ 2 + p * q + q ^ 2| ≤ 3 * K ^ 2 := by
    rw [abs_of_nonneg (by positivity)]
    have : K * K = K ^ 2 := by ring
    linarith
  rw [e, abs_mul]
  calc _ ≤ H * d * (3 * K ^ 2) :=
        mul_le_mul hpq hs (abs_nonneg _) ((abs_nonneg _).trans hpq)
    _ = _ := by ring

/-- Helper: `|pu − qv| ≤ (H² + KH) d`. -/
theorem y2c_prod_diff {p q u v K H d : ℝ} (hq : 0 ≤ q) (hqK : q ≤ K) (hpq : |p - q| ≤ H * d)
    (hu : |u| ≤ H) (huv : |u - v| ≤ H * d) :
    |p * u - q * v| ≤ (H ^ 2 + K * H) * d := by
  have e : p * u - q * v = (p - q) * u + q * (u - v) := by ring
  rw [e]
  have t1 : |(p - q) * u| ≤ H * d * H := by
    rw [abs_mul]; exact mul_le_mul hpq hu (abs_nonneg _) ((abs_nonneg _).trans hpq)
  have t2 : |q * (u - v)| ≤ K * (H * d) := by
    rw [abs_mul, abs_of_nonneg hq]; exact mul_le_mul hqK huv (abs_nonneg _) (hq.trans hqK)
  have t3 := abs_add_le ((p - q) * u) (q * (u - v))
  have : H * d * H + K * (H * d) = (H ^ 2 + K * H) * d := by ring
  linarith

/-- Helper: the chaining bases are `≥ cx/2`. -/
theorem y2c_base {c x t X : ℝ} (hc : 0 < c) (ht : x / 2 ≤ t) (h : c * t ≤ X) :
    x / (2 * c⁻¹) ≤ X := by
  have e : x / (2 * c⁻¹) = c * (x / 2) := by field_simp
  rw [e]
  exact (mul_le_mul_of_nonneg_left ht hc.le).trans h

/-- Helper: assembly of the weighted bound for `(g∘h)‴`. -/
theorem y2c_point_arith {w Δ Δ3 p K Sg dα Lc d lam : ℝ} (hw : 0 ≤ w) (hΔ3 : 0 ≤ Δ3)
    (hp : 0 ≤ p) (hp3 : p ^ 3 ≤ K ^ 3) (hLc : 0 ≤ Lc) (h6 : Δ ≤ Δ3 * p ^ 3 + Lc * d)
    (hT1 : w * Δ3 ≤ 4 * K ^ 3 * Sg * dα) (hconv : w * d ≤ lam * dα) :
    w * Δ ≤ (4 * K ^ 6 * Sg + lam * Lc) * dα := by
  have hK3 : 0 ≤ K ^ 3 := (pow_nonneg hp 3).trans hp3
  have a1 : p ^ 3 * (w * Δ3) ≤ K ^ 3 * (4 * K ^ 3 * Sg * dα) :=
    mul_le_mul hp3 hT1 (mul_nonneg hw hΔ3) hK3
  have a2 : Lc * (w * d) ≤ Lc * (lam * dα) := mul_le_mul_of_nonneg_left hconv hLc
  calc w * Δ ≤ w * (Δ3 * p ^ 3 + Lc * d) := mul_le_mul_of_nonneg_left h6 hw
    _ = p ^ 3 * (w * Δ3) + Lc * (w * d) := by ring
    _ ≤ K ^ 3 * (4 * K ^ 3 * Sg * dα) + Lc * (lam * dα) := add_le_add a1 a2
    _ = (4 * K ^ 6 * Sg + lam * Lc) * dα := by ring

/-- C3-Y2³, the weighted part:
`[g∘h]_𝒴³ ≤ 4K⁶[g]_𝒴³ + ℓ^(3/2−α)(‖g‖_C³(6K²H₃ + 3H₃² + 4KH₃) + ‖g‖_C¹H₄)`. -/
theorem y2c_semi {α ℓ c H₃ H₄ : ℝ} (hα : 1 / 2 < α ∧ α < 1) {g h : ℝ → ℝ}
    (hg : MemY3 α (h ℓ) g) (hh : ContDiffOn ℝ 4 h (Icc 0 ℓ)) (hℓ : 0 < ℓ) (h0 : h 0 = 0)
    (hc : 0 < c ∧ c ≤ 1)
    (hh' : ∀ x ∈ Icc (0 : ℝ) ℓ, c ≤ derivWithin h (Icc 0 ℓ) x ∧ derivWithin h (Icc 0 ℓ) x ≤ c⁻¹)
    (hH₃ : ckNorm 3 ℓ h ≤ H₃) (hH₄ : supNorm ℓ (iteratedDerivWithin 4 h (Icc 0 ℓ)) ≤ H₄) :
    BddAbove (wSet 3 α ℓ (g ∘ h)) ∧
      y3Semi α ℓ (g ∘ h) ≤ 4 * c⁻¹ ^ 6 * y3Semi α (h ℓ) g +
        ℓ ^ (3 / 2 - α) * (ckNorm 3 (h ℓ) g * (6 * c⁻¹ ^ 2 * H₃ + 3 * H₃ ^ 2 + 4 * c⁻¹ * H₃) +
          ckNorm 1 (h ℓ) g * H₄) := by
  obtain ⟨hlow, hL, hmap, hp, hlip⟩ := y2c_setup hh hℓ h0 hc hh'
  have hK : 1 ≤ c⁻¹ := one_le_inv₀ hc.1 |>.2 hc.2
  have hK0 : 0 ≤ c⁻¹ := by linarith
  have hG3 : 0 ≤ ckNorm 3 (h ℓ) g := ckNorm_nonneg
  have hG1 : 0 ≤ ckNorm 1 (h ℓ) g := ckNorm_nonneg
  have hSg : 0 ≤ y3Semi α (h ℓ) g := wSemi_nonneg
  have hH0 : 0 ≤ H₃ := ckNorm_nonneg.trans hH₃
  have hH40 : 0 ≤ H₄ := supNorm_nonneg.trans hH₄
  have hh3 : ContDiffOn ℝ 3 h (Icc 0 ℓ) := hh.of_le (by norm_num)
  have hbh : ∀ j ≤ 3, ∀ x ∈ Icc (0 : ℝ) ℓ, |iteratedDerivWithin j h (Icc 0 ℓ) x| ≤ H₃ :=
    fun j hj x hx => (abs_le_ckNorm hh3 hj hx).trans hH₃
  have hbg : ∀ j ≤ 3, ∀ z ∈ Icc (0 : ℝ) (h ℓ),
      |iteratedDerivWithin j g (Icc 0 (h ℓ)) z| ≤ ckNorm 3 (h ℓ) g :=
    fun j hj z hz => abs_le_ckNorm hg.1 hj hz
  have hbg1 : ∀ z ∈ Icc (0 : ℝ) (h ℓ), |iteratedDerivWithin 1 g (Icc 0 (h ℓ)) z| ≤
      ckNorm 1 (h ℓ) g :=
    fun z hz => abs_le_ckNorm (hg.1.of_le (by norm_num)) le_rfl hz
  have hℓp : 0 ≤ ℓ ^ (3 / 2 - α) := Real.rpow_nonneg hℓ.le _
  have hLc : 0 ≤ ckNorm 3 (h ℓ) g * (6 * c⁻¹ ^ 2 * H₃ + 3 * H₃ ^ 2 + 4 * c⁻¹ * H₃) +
      ckNorm 1 (h ℓ) g * H₄ := by positivity
  have hC : 0 ≤ 4 * c⁻¹ ^ 6 * y3Semi α (h ℓ) g +
      ℓ ^ (3 / 2 - α) * (ckNorm 3 (h ℓ) g * (6 * c⁻¹ ^ 2 * H₃ + 3 * H₃ ^ 2 + 4 * c⁻¹ * H₃) +
          ckNorm 1 (h ℓ) g * H₄) := by positivity
  refine wSemi_le hC fun x y hx0 hxl hy0 hyl hxy hxy2 => ?_
  have hxS : x ∈ Icc (0 : ℝ) ℓ := ⟨hx0.le, hxl⟩
  have hyS : y ∈ Icc (0 : ℝ) ℓ := ⟨hy0, hyl⟩
  have hyx : x / 2 ≤ y := by linarith [le_abs_self (x - y)]
  have ha : x / (2 * c⁻¹) ≤ h x := y2c_base hc.1 (by linarith) (hlow x hxS)
  have hb : x / (2 * c⁻¹) ≤ h y := y2c_base hc.1 hyx (hlow y hyS)
  have hT1 := y2c_chain hα hg hK hx0 hxy hxy2 ha hb (hmap hxS).2 (hmap hyS).2 (hlip x hxS y hyS)
  have hpx := hp x hxS
  have hpy := hp y hyS
  have hp0x : 0 ≤ iteratedDerivWithin 1 h (Icc 0 ℓ) x := hc.1.le.trans hpx.1
  have hp0y : 0 ≤ iteratedDerivWithin 1 h (Icc 0 ℓ) y := hc.1.le.trans hpy.1
  have hpq : |iteratedDerivWithin 1 h (Icc 0 ℓ) x - iteratedDerivWithin 1 h (Icc 0 ℓ) y|
      ≤ H₃ * |x - y| := abs_sub_iter_le hh hℓ (j := 1) (by norm_num)
        (fun t ht => hbh 2 (by norm_num) t ht) hxS hyS
  have huv : |iteratedDerivWithin 2 h (Icc 0 ℓ) x - iteratedDerivWithin 2 h (Icc 0 ℓ) y|
      ≤ H₃ * |x - y| := abs_sub_iter_le hh hℓ (j := 2) (by norm_num)
        (fun t ht => hbh 3 (by norm_num) t ht) hxS hyS
  have hwz : |iteratedDerivWithin 3 h (Icc 0 ℓ) x - iteratedDerivWithin 3 h (Icc 0 ℓ) y|
      ≤ H₄ * |x - y| := abs_sub_iter_le hh hℓ (j := 3) (by norm_num)
        (fun t ht => (abs_le_supNorm hh le_rfl ht).trans hH₄) hxS hyS
  have b2 := y2c_cube_diff hp0x hpx.2 hp0y hpy.2 hpq
  have b6 := y2c_prod_diff hp0y hpy.2 hpq (hbh 2 (by norm_num) x hxS) huv
  have b3 : |iteratedDerivWithin 2 g (Icc 0 (h ℓ)) (h x) -
      iteratedDerivWithin 2 g (Icc 0 (h ℓ)) (h y)| ≤ ckNorm 3 (h ℓ) g * (c⁻¹ * |x - y|) :=
    (abs_sub_iter_le hg.1 hL (j := 2) (by norm_num) (fun t ht => hbg 3 le_rfl t ht)
      (hmap hxS) (hmap hyS)).trans (mul_le_mul_of_nonneg_left (hlip x hxS y hyS) hG3)
  have b7 : |iteratedDerivWithin 1 g (Icc 0 (h ℓ)) (h x) -
      iteratedDerivWithin 1 g (Icc 0 (h ℓ)) (h y)| ≤ ckNorm 3 (h ℓ) g * (c⁻¹ * |x - y|) :=
    (abs_sub_iter_le hg.1 hL (j := 1) (by norm_num) (fun t ht => hbg 2 (by norm_num) t ht)
      (hmap hxS) (hmap hyS)).trans (mul_le_mul_of_nonneg_left (hlip x hxS y hyS) hG3)
  have h6 := y2c_six_term (g3a := iteratedDerivWithin 3 g (Icc 0 (h ℓ)) (h x))
    (w := iteratedDerivWithin 3 h (Icc 0 ℓ) x) (z := iteratedDerivWithin 3 h (Icc 0 ℓ) y)
    hG3 hp0x hpx.2 (hbg 3 le_rfl _ (hmap hyS)) b2 b3 (hbh 2 (by norm_num) x hxS)
    (hbg 2 (by norm_num) _ (hmap hyS)) b6 b7 (hbh 3 le_rfl x hxS) (hbg1 _ (hmap hyS)) hwz
  rw [iter3_comp (n := 3) le_rfl hℓ hL hg.1 hh3 hmap hxS,
    iter3_comp (n := 3) le_rfl hℓ hL hg.1 hh3 hmap hyS]
  have hconv : x ^ (1 / 2 : ℝ) * |x - y| ≤ ℓ ^ (3 / 2 - α) * |x - y| ^ α := by
    have h1 := conv_lip (x := x) hxy (by linarith) hα.2.le
    have h2 : x ^ (3 / 2 - α) ≤ ℓ ^ (3 / 2 - α) :=
      Real.rpow_le_rpow hx0.le hxl (by linarith)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hxy.le α))
  exact y2c_point_arith (Real.rpow_nonneg hx0.le _) (abs_nonneg _) hp0x
    (pow_le_pow_left₀ hp0x hpx.2 3) hLc h6 hT1 hconv

/-- Helper: absorption of the constants into `C_Y³ = 16c^(−6)(1+H₃)³`. -/
theorem y2c_final_arith {K H₃ H₄ G3 G1 Sg lam C3 S : ℝ} (hK : 1 ≤ K) (hH0 : 0 ≤ H₃)
    (hG3 : 0 ≤ G3) (hSg : 0 ≤ Sg) (hlam1 : lam ≤ 1)
    (hC3 : C3 ≤ (K ^ 3 + 3 * K * H₃ + H₃) * G3)
    (hS : S ≤ 4 * K ^ 6 * Sg + lam * (G3 * (6 * K ^ 2 * H₃ + 3 * H₃ ^ 2 + 4 * K * H₃) + G1 * H₄)) :
    C3 + S ≤ 16 * K ^ 6 * (1 + H₃) ^ 3 * (G3 + Sg) + lam * H₄ * G1 := by
  have k2 : K ≤ K ^ 6 := by
    calc K = K ^ 1 := (pow_one K).symm
      _ ≤ K ^ 6 := pow_le_pow_right₀ hK (by norm_num)
  have k3 : K ^ 2 ≤ K ^ 6 := pow_le_pow_right₀ hK (by norm_num)
  have k4 : K ^ 3 ≤ K ^ 6 := pow_le_pow_right₀ hK (by norm_num)
  have k1 : 1 ≤ K ^ 6 := one_le_pow₀ hK
  have a1 : K * H₃ ≤ K ^ 6 * H₃ := mul_le_mul_of_nonneg_right k2 hH0
  have a2 : K ^ 2 * H₃ ≤ K ^ 6 * H₃ := mul_le_mul_of_nonneg_right k3 hH0
  have a3 : H₃ ≤ K ^ 6 * H₃ := le_mul_of_one_le_left hH0 k1
  have a4 : H₃ ^ 2 ≤ K ^ 6 * H₃ ^ 2 := le_mul_of_one_le_left (sq_nonneg _) k1
  have a5 : 0 ≤ K ^ 6 * H₃ ^ 3 := by positivity
  have hcoef : K ^ 3 + 3 * K * H₃ + H₃ + (6 * K ^ 2 * H₃ + 3 * H₃ ^ 2 + 4 * K * H₃) ≤
      16 * K ^ 6 * (1 + H₃) ^ 3 := by
    have e : 16 * K ^ 6 * (1 + H₃) ^ 3 =
        16 * K ^ 6 + 48 * (K ^ 6 * H₃) + 48 * (K ^ 6 * H₃ ^ 2) + 16 * (K ^ 6 * H₃ ^ 3) := by ring
    rw [e]
    have : 0 ≤ K ^ 6 * H₃ := by positivity
    have : 0 ≤ K ^ 6 * H₃ ^ 2 := by positivity
    linarith
  have hcoef2 : 4 * K ^ 6 ≤ 16 * K ^ 6 * (1 + H₃) ^ 3 := by
    have h1 : 1 ≤ (1 + H₃) ^ 3 := one_le_pow₀ (by linarith)
    have h2 : 0 ≤ K ^ 6 := by positivity
    nlinarith
  have hA : 0 ≤ G3 * (6 * K ^ 2 * H₃ + 3 * H₃ ^ 2 + 4 * K * H₃) := by
    have : 0 ≤ K := by linarith
    positivity
  have hlamA : lam * (G3 * (6 * K ^ 2 * H₃ + 3 * H₃ ^ 2 + 4 * K * H₃)) ≤
      G3 * (6 * K ^ 2 * H₃ + 3 * H₃ ^ 2 + 4 * K * H₃) := mul_le_of_le_one_left hA hlam1
  have m1 := mul_le_mul_of_nonneg_right hcoef hG3
  have m2 := mul_le_mul_of_nonneg_right hcoef2 hSg
  have e2 : lam * (G3 * (6 * K ^ 2 * H₃ + 3 * H₃ ^ 2 + 4 * K * H₃) + G1 * H₄) =
      lam * (G3 * (6 * K ^ 2 * H₃ + 3 * H₃ ^ 2 + 4 * K * H₃)) + lam * H₄ * G1 := by ring
  have e3 : (K ^ 3 + 3 * K * H₃ + H₃ + (6 * K ^ 2 * H₃ + 3 * H₃ ^ 2 + 4 * K * H₃)) * G3 =
      (K ^ 3 + 3 * K * H₃ + H₃) * G3 + G3 * (6 * K ^ 2 * H₃ + 3 * H₃ ^ 2 + 4 * K * H₃) := by ring
  have e4 : 16 * K ^ 6 * (1 + H₃) ^ 3 * (G3 + Sg) =
      16 * K ^ 6 * (1 + H₃) ^ 3 * G3 + 16 * K ^ 6 * (1 + H₃) ^ 3 * Sg := by ring
  rw [e2] at hS
  rw [e3] at m1
  linarith

/-- Graph node C3-Y2cube (C3-Y2³): let `α ∈ (½,1)`, `β = α − ½`,
`g ∈ 𝒴³_α([0,h(ℓ)])`, `h ∈ C⁴([0,ℓ])` with `ℓ ≤ 1`, `h(0) = 0`, `c ≤ h′ ≤ c^(−1)` for some
`c ∈ (0,1]`, `‖h‖_C³ ≤ H₃` and `‖h⁗‖ ≤ H₄`. Then `g∘h ∈ 𝒴³_α([0,ℓ])` and
`‖g∘h‖_𝒴³ ≤ C_Y³(c,H₃)‖g‖_𝒴³ + ℓ^(1−β)H₄‖g‖_C¹` with `C_Y³ := 16c^(−6)(1+H₃)³`.
(`0 ≤ ℓ` records that `[0,ℓ]` is an interval.) -/
theorem c3Y2cube_composition {α ℓ c H₃ H₄ : ℝ} (hα : 1 / 2 < α ∧ α < 1) {g h : ℝ → ℝ}
    (hg : MemY3 α (h ℓ) g) (hh : ContDiffOn ℝ 4 h (Icc 0 ℓ)) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    (h0 : h 0 = 0) (hc : 0 < c ∧ c ≤ 1)
    (hh' : ∀ x ∈ Icc (0 : ℝ) ℓ, c ≤ derivWithin h (Icc 0 ℓ) x ∧ derivWithin h (Icc 0 ℓ) x ≤ c⁻¹)
    (hH₃ : ckNorm 3 ℓ h ≤ H₃) (hH₄ : supNorm ℓ (iteratedDerivWithin 4 h (Icc 0 ℓ)) ≤ H₄) :
    MemY3 α ℓ (g ∘ h) ∧
      y3Norm α ℓ (g ∘ h) ≤ 16 * (c ^ 6)⁻¹ * (1 + H₃) ^ 3 * y3Norm α (h ℓ) g +
        ℓ ^ (1 - (α - 1 / 2)) * H₄ * ckNorm 1 (h ℓ) g := by
  rcases hℓ0.lt_or_eq with hℓ | hzero
  swap
  · exfalso
    subst hzero
    have := (hh' 0 ⟨le_rfl, le_rfl⟩).1
    rw [derivWithin_Icc_self_zero] at this
    linarith [hc.1]
  obtain ⟨-, -, hmap, -, -⟩ := y2c_setup hh hℓ h0 hc hh'
  have hC3 := y2c_C3 hg hh hℓ h0 hc hh' hH₃
  have hsemi := y2c_semi hα hg hh hℓ h0 hc hh' hH₃ hH₄
  have hcomp : ContDiffOn ℝ 3 (g ∘ h) (Icc 0 ℓ) := hg.1.comp (hh.of_le (by norm_num)) hmap
  refine ⟨⟨hcomp, hsemi.1⟩, ?_⟩
  have hK : 1 ≤ c⁻¹ := one_le_inv₀ hc.1 |>.2 hc.2
  have hK6 : (c ^ 6)⁻¹ = c⁻¹ ^ 6 := by rw [inv_pow]
  rw [hK6, show (1 : ℝ) - (α - 1 / 2) = 3 / 2 - α by ring]
  have hfin := y2c_final_arith (G1 := ckNorm 1 (h ℓ) g) hK (ckNorm_nonneg.trans hH₃)
    (ckNorm_nonneg (k := 3) (ℓ := h ℓ) (f := g))
    (wSemi_nonneg (m := 3) (α := α) (ℓ := h ℓ) (f := g))
    (Real.rpow_le_one hℓ.le hℓ1 (by linarith)) hC3 hsemi.2
  calc y3Norm α ℓ (g ∘ h) = ckNorm 3 ℓ (g ∘ h) + y3Semi α ℓ (g ∘ h) := rfl
    _ ≤ _ := hfin
    _ = _ := by rw [y3Norm]; rfl

end YClass
end CriticalCollapse

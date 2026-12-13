module

public import CriticalCollapse.Proofs.Centre.C3Classes

/-!
# C3-AB3#h-holder: `h(σ) := σ² f‴(σ)` is `α`-Hölder on `[0,ℓ]`

Source: §2.2, C3-AB3 proof step 2, L.195–198.
`c₂ = yc2 α` is the constant of GT-CT-Y1 (applied to `f′ ∈ 𝒴_α` via C3-CLASSES);
`‖q‖ = supNorm ℓ q`; `[h]_α = holderSemi α ℓ h`.
-/

@[expose] public section

namespace CriticalCollapse
namespace Centre

open Set YClass

/-- The function `h(σ) := σ² q(σ) q := f‴`). -/
noncomputable def c3h (ℓ : ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  fun σ => σ ^ 2 * iteratedDerivWithin 3 f (Icc 0 ℓ) σ

/-- Helper: the pointwise bound for an ordered pair `y < x`. -/
theorem c3h_pair_bound {α ℓ : ℝ} (hα : 1 / 2 < α ∧ α < 1) (hℓ1 : ℓ ≤ 1) {f : ℝ → ℝ}
    (hf : MemY3 α ℓ f) {x y : ℝ} (hy0 : 0 ≤ y) (hyx : y < x) (hxl : x ≤ ℓ) :
    |c3h ℓ f x - c3h ℓ f y| ≤
      ((1 + Real.sqrt 2 * yc2 α) * y3Semi α ℓ f +
        2 * supNorm ℓ (iteratedDerivWithin 3 f (Icc 0 ℓ))) * |x - y| ^ α := by
  set q := iteratedDerivWithin 3 f (Icc 0 ℓ) with hq
  set S := y3Semi α ℓ f
  set Q := supNorm ℓ q
  have hx0 : 0 < x := lt_of_le_of_lt hy0 hyx
  have hℓ : 0 < ℓ := lt_of_lt_of_le hx0 hxl
  have hx1 : x ≤ 1 := hxl.trans hℓ1
  set d := |x - y| with hd
  have hdxy : d = x - y := abs_of_pos (by linarith)
  have hd0 : 0 < d := by rw [hdxy]; linarith
  have hd1 : d ≤ 1 := by rw [hdxy]; linarith
  have hS0 : 0 ≤ S := wSemi_nonneg
  have hQ0 : 0 ≤ Q := supNorm_nonneg
  have hc2 : 0 ≤ yc2 α := zero_le_one.trans one_le_yc2
  have hda := Real.rpow_pos_of_pos hd0 α
  have hqy : |q y| ≤ Q := abs_le_supNorm hf.1 le_rfl ⟨hy0, hyx.le.trans hxl⟩
  -- the split h(x) − h(y) = x²(q x − q y) + (x² − y²) q y
  have hsplit : c3h ℓ f x - c3h ℓ f y = x ^ 2 * (q x - q y) + (x ^ 2 - y ^ 2) * q y := by
    simp only [c3h, ← hq]; ring
  -- part B: (x² − y²)|q y| ≤ 2 Q d^α
  have hB : |(x ^ 2 - y ^ 2) * q y| ≤ 2 * Q * d ^ α := by
    have hxy2 : |x ^ 2 - y ^ 2| ≤ 2 * d := by
      rw [abs_of_pos (by nlinarith), hdxy]; nlinarith
    have hdd : d ≤ d ^ α := by
      have := Real.rpow_le_rpow_of_exponent_ge hd0 hd1 hα.2.le
      rwa [Real.rpow_one] at this
    rw [abs_mul]
    calc |x ^ 2 - y ^ 2| * |q y| ≤ (2 * d) * Q :=
          mul_le_mul hxy2 hqy (abs_nonneg _) (by positivity)
      _ ≤ (2 * d ^ α) * Q := by gcongr
      _ = 2 * Q * d ^ α := by ring
  -- x² ≤ x^½ on [0,1]
  have hx2 : x ^ 2 ≤ x ^ (1 / 2 : ℝ) := by
    have h1 := Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (by norm_num : (1 / 2 : ℝ) ≤ 2)
    rwa [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
  -- part A: x²|q x − q y| ≤ (1 + √2 c₂) S d^α
  have hA : |x ^ 2 * (q x - q y)| ≤ (1 + Real.sqrt 2 * yc2 α) * S * d ^ α := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hsq2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    rcases le_or_gt d (x / 2) with hnear | hfar
    · -- near pair: the 𝒴³ quotient
      have hw : x ^ (1 / 2 : ℝ) * |q x - q y| ≤ S * d ^ α :=
        le_wSemi hf.2 hx0 hxl hy0 (hyx.le.trans hxl) hd0 hnear
      calc x ^ 2 * |q x - q y| ≤ x ^ (1 / 2 : ℝ) * |q x - q y| :=
            mul_le_mul_of_nonneg_right hx2 (abs_nonneg _)
        _ ≤ S * d ^ α := hw
        _ ≤ (1 + Real.sqrt 2 * yc2 α) * S * d ^ α := by
            have : 0 ≤ Real.sqrt 2 * yc2 α * S * d ^ α := by positivity
            nlinarith
    · -- far pair: GT-CT-Y1 Hölder bound, x < 2d
      obtain ⟨-, hbdd, hhol⟩ := c3Classes_y1 hα hℓ hf
      have hβ : 0 < α - 1 / 2 := by linarith
      have hdb := Real.rpow_pos_of_pos hd0 (α - 1 / 2)
      have hqq : |q x - q y| ≤ yc2 α * S * d ^ (α - 1 / 2) := by
        have : |q x - q y| / |x - y| ^ (α - 1 / 2) ≤ yc2 α * S :=
          (le_csSup hbdd ⟨x, ⟨hx0.le, hxl⟩, y, ⟨hy0, hyx.le.trans hxl⟩, hyx.ne', rfl⟩).trans hhol
        rwa [← hd, div_le_iff₀ hdb] at this
      have hxs : x ^ (1 / 2 : ℝ) ≤ Real.sqrt 2 * d ^ (1 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.mul_rpow (by norm_num) hd0.le]
        exact Real.rpow_le_rpow hx0.le (by linarith) (by norm_num)
      have hadd : d ^ (1 / 2 : ℝ) * d ^ (α - 1 / 2) = d ^ α := by
        rw [← Real.rpow_add hd0]; congr 1; ring
      have hd12 := Real.rpow_nonneg hd0.le (1 / 2 : ℝ)
      calc x ^ 2 * |q x - q y|
          ≤ (Real.sqrt 2 * d ^ (1 / 2 : ℝ)) * (yc2 α * S * d ^ (α - 1 / 2)) :=
            mul_le_mul (hx2.trans hxs) hqq (abs_nonneg _) (by positivity)
        _ = Real.sqrt 2 * yc2 α * S * (d ^ (1 / 2 : ℝ) * d ^ (α - 1 / 2)) := by ring
        _ = Real.sqrt 2 * yc2 α * S * d ^ α := by rw [hadd]
        _ ≤ (1 + Real.sqrt 2 * yc2 α) * S * d ^ α := by
            have : 0 ≤ S * d ^ α := by positivity
            nlinarith
  rw [hsplit]
  calc |x ^ 2 * (q x - q y) + (x ^ 2 - y ^ 2) * q y|
      ≤ |x ^ 2 * (q x - q y)| + |(x ^ 2 - y ^ 2) * q y| := abs_add_le _ _
    _ ≤ (1 + Real.sqrt 2 * yc2 α) * S * d ^ α + 2 * Q * d ^ α := add_le_add hA hB
    _ = _ := by ring

/-- Graph node C3-AB3#h-holder, sharp form: for
`α ∈ (½,1)`, `ℓ ≤ 1`, `f ∈ 𝒴³_α([0,ℓ])`, `q := f‴`, the function `h(σ) = σ²q(σ)` is
`α`-Hölder on `[0,ℓ]` with `[h]_α ≤ (1 + √2 c₂)[f]_𝒴³ + 2‖q‖`. -/
theorem c3Ab3_hHolder_sqrt2 {α ℓ : ℝ} (hα : 1 / 2 < α ∧ α < 1) (hℓ1 : ℓ ≤ 1) {f : ℝ → ℝ}
    (hf : MemY3 α ℓ f) :
    BddAbove (holderSet α ℓ (c3h ℓ f)) ∧
      holderSemi α ℓ (c3h ℓ f) ≤
        (1 + Real.sqrt 2 * yc2 α) * y3Semi α ℓ f +
          2 * supNorm ℓ (iteratedDerivWithin 3 f (Icc 0 ℓ)) := by
  set C := (1 + Real.sqrt 2 * yc2 α) * y3Semi α ℓ f +
    2 * supNorm ℓ (iteratedDerivWithin 3 f (Icc 0 ℓ))
  have hC : 0 ≤ C := by
    have := zero_le_one.trans (one_le_yc2 (α := α))
    have : 0 ≤ y3Semi α ℓ f := wSemi_nonneg
    have : 0 ≤ supNorm ℓ (iteratedDerivWithin 3 f (Icc 0 ℓ)) := supNorm_nonneg
    positivity
  have key : ∀ r ∈ holderSet α ℓ (c3h ℓ f), r ≤ C := by
    rintro r ⟨x, hx, y, hy, hxy, rfl⟩
    have hpos : 0 < |x - y| := abs_pos.2 (sub_ne_zero.2 hxy)
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hpos α)]
    rcases lt_or_gt_of_ne hxy with h | h
    · rw [abs_sub_comm (c3h ℓ f x), abs_sub_comm x]
      exact c3h_pair_bound hα hℓ1 hf hx.1 h hy.2
    · exact c3h_pair_bound hα hℓ1 hf hy.1 h hx.2
  exact ⟨⟨C, key⟩, Real.sSup_le key hC⟩

/-- Graph node C3-AB3#h-holder: for `α ∈ (½,1)`, `ℓ ≤ 1`,
`f ∈ 𝒴³_α([0,ℓ])`, `q := f‴`, the function `h(σ) = σ²q(σ)` is `α`-Hölder on `[0,ℓ]` with
`[h]_α ≤ (1 + 4c₂)[f]_𝒴³ + 2‖q‖_∞` (and the sharper `√2 c₂` form,
`c3Ab3_hHolder_sqrt2`). -/
theorem c3Ab3_hHolder {α ℓ : ℝ} (hα : 1 / 2 < α ∧ α < 1) (hℓ1 : ℓ ≤ 1) {f : ℝ → ℝ}
    (hf : MemY3 α ℓ f) :
    BddAbove (holderSet α ℓ (c3h ℓ f)) ∧
      holderSemi α ℓ (c3h ℓ f) ≤
        (1 + 4 * yc2 α) * y3Semi α ℓ f +
          2 * supNorm ℓ (iteratedDerivWithin 3 f (Icc 0 ℓ)) := by
  obtain ⟨hb, hs⟩ := c3Ab3_hHolder_sqrt2 hα hℓ1 hf
  refine ⟨hb, hs.trans ?_⟩
  have hsq : Real.sqrt 2 ≤ 4 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have := zero_le_one.trans (one_le_yc2 (α := α))
  have : 0 ≤ y3Semi α ℓ f := wSemi_nonneg
  gcongr

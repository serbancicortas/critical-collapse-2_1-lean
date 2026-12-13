module

public import CriticalCollapse.Proofs.Core239.TaylorBounds
public import CriticalCollapse.Proofs.YClass.YRestrict

/-!
# GT-CT-MAIN#rho-extension, clause (a): the quadratic Taylor extension `E₂`

Source: §1.2(a) (L.60-L.70, Lemma EXT₂) with proof §2.2
(L.177-L.206).  `E₂f := f` on `[0,ρ_*]` and
`E₂f(x) := f(ρ_*) + f′(ρ_*)(x−ρ_*) + ½f″(ρ_*)(x−ρ_*)²` on `[ρ_*,1]`.

The carrier is the `Core239.taylorExtension ρ f` (CTX-VC's second-order Taylor
extension `G₀ f` on `[0,ρ]` and the quadratic Taylor polynomial
beyond `ρ` (`taylorExtension_jets`).  Its continuation below `0` is never used: every norm here
is taken on `[0,1]`.  Derivatives on `[0,ρ]` are taken within that interval.
-/

@[expose] public section
namespace CriticalCollapse.Rho254
open Set Filter Topology YClass Core239

/-- `E₂ f ∈ C²([0,ρ])` past
`ρ`, implemented by the `taylorExtension`. -/
noncomputable def ext2 (ρ : ℝ) (f : ℝ → ℝ) : ℝ → ℝ := taylorExtension ρ f

/-- Beyond `ρ` the continued second jet is the constant `f″(ρ)`. -/
theorem taylorSecond_of_ge {ρ x : ℝ} {f : ℝ → ℝ} (hρ : 0 ≤ ρ) (hx : ρ ≤ x) :
    taylorSecond ρ f x = iteratedDerivWithin 2 f (Icc 0 ρ) ρ := by
  simp only [taylorSecond, min_eq_left hx, max_eq_right hρ]

/-- On `[0,∞)` the continued second jet is `f″(min ρ x)`. -/
theorem taylorSecond_of_nonneg {ρ x : ℝ} {f : ℝ → ℝ} (hρ : 0 ≤ ρ) (hx : 0 ≤ x) :
    taylorSecond ρ f x = iteratedDerivWithin 2 f (Icc 0 ρ) (min ρ x) := by
  simp only [taylorSecond, max_eq_right (le_min hρ hx)]

/-- Beyond `ρ` the first jet of `E₂f` is the affine function `f′(ρ) + f″(ρ)(x−ρ)`
. -/
theorem taylorFirst_of_ge {ρ x : ℝ} {f : ℝ → ℝ} (hρ : 0 < ρ)
    (hf : ContDiffOn ℝ 2 f (Icc 0 ρ)) (hx : ρ ≤ x) :
    taylorFirst ρ f x = taylorFirst ρ f ρ + taylorSecond ρ f ρ * (x - ρ) := by
  have hq := taylorSecond_continuous hρ hf
  have hd := (taylorExtension_jets hρ hf).2.2.1
  have h1 : ∫ t in ρ..x, taylorSecond ρ f t = taylorFirst ρ f x - taylorFirst ρ f ρ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hq.intervalIntegrable ρ x)
  have h2 : ∫ t in ρ..x, taylorSecond ρ f t = ∫ _ in ρ..x, taylorSecond ρ f ρ := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hx] at ht
    simp only
    rw [taylorSecond_of_ge hρ.le ht.1, taylorSecond_of_ge hρ.le le_rfl]
  rw [h2, intervalIntegral.integral_const, smul_eq_mul] at h1
  linarith

/-- Beyond `ρ`, `E₂f` is the quadratic Taylor polynomial of `f` at `ρ`. -/
theorem ext2_of_ge {ρ x : ℝ} {f : ℝ → ℝ} (hρ : 0 < ρ)
    (hf : ContDiffOn ℝ 2 f (Icc 0 ρ)) (hx : ρ ≤ x) :
    ext2 ρ f x = f ρ + taylorFirst ρ f ρ * (x - ρ) + taylorSecond ρ f ρ * (x - ρ) ^ 2 / 2 := by
  obtain ⟨-, hd0, -, hpin0, -⟩ := taylorExtension_jets hρ hf
  set a := taylorFirst ρ f ρ
  set b := taylorSecond ρ f ρ
  have hc1 : Continuous (taylorFirst ρ f) :=
    continuous_iff_continuousAt.mpr fun t => ((taylorExtension_jets hρ hf).2.2.1 t).continuousAt
  have h1 : ∫ t in ρ..x, taylorFirst ρ f t = taylorExtension ρ f x - taylorExtension ρ f ρ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd0 t) (hc1.intervalIntegrable ρ x)
  have hg : ∀ t, HasDerivAt (fun t => f ρ + a * (t - ρ) + b * (t - ρ) ^ 2 / 2)
      (a + b * (t - ρ)) t := by
    intro t
    have h1 : HasDerivAt (fun t => t - ρ) 1 t := (hasDerivAt_id t).sub_const ρ
    have := (((h1.const_mul a).const_add (f ρ)).add ((h1.pow 2).const_mul b |>.div_const 2))
    convert this using 1
    simp
    ring
  have h2 : ∫ t in ρ..x, (a + b * (t - ρ)) =
      (f ρ + a * (x - ρ) + b * (x - ρ) ^ 2 / 2) - (f ρ + a * (ρ - ρ) + b * (ρ - ρ) ^ 2 / 2) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hg t)
      ((by fun_prop : Continuous fun t => a + b * (t - ρ)).intervalIntegrable ρ x)
  have h3 : ∫ t in ρ..x, taylorFirst ρ f t = ∫ t in ρ..x, (a + b * (t - ρ)) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hx] at ht
    exact taylorFirst_of_ge hρ hf ht.1
  have hpin : taylorExtension ρ f ρ = f ρ := hpin0 ⟨hρ.le, le_rfl⟩
  unfold ext2
  rw [h3, h2] at h1
  rw [hpin] at h1
  linarith

/-- `E₂f = f` on `[0,ρ]`. -/
theorem ext2_eqOn {ρ : ℝ} {f : ℝ → ℝ} (hρ : 0 < ρ) (hf : ContDiffOn ℝ 2 f (Icc 0 ρ)) :
    EqOn (ext2 ρ f) f (Icc 0 ρ) :=
  (taylorExtension_jets hρ hf).2.2.2.1

/-- `E₂f` is `C²` on all of `ℝ`, in particular on `[0,1]`. -/
theorem ext2_contDiff {ρ : ℝ} {f : ℝ → ℝ} (hρ : 0 < ρ) (hf : ContDiffOn ℝ 2 f (Icc 0 ρ)) :
    ContDiff ℝ 2 (ext2 ρ f) :=
  (taylorExtension_jets hρ hf).1

/-- The first within-domain derivative of `E₂f` on `[0,ℓ]` is `taylorFirst`. -/
theorem ext2_iter1 {ρ ℓ : ℝ} {f : ℝ → ℝ} (hρ : 0 < ρ) (hℓ : 0 < ℓ)
    (hf : ContDiffOn ℝ 2 f (Icc 0 ρ)) :
    EqOn (iteratedDerivWithin 1 (ext2 ρ f) (Icc 0 ℓ)) (taylorFirst ρ f) (Icc 0 ℓ) := by
  intro x hx
  rw [iteratedDerivWithin_one]
  exact ((taylorExtension_jets hρ hf).2.1 x).hasDerivWithinAt.derivWithin
    ((uniqueDiffOn_Icc hℓ) x hx)

/-- The second within-domain derivative of `E₂f` on `[0,ℓ]` is `taylorSecond`. -/
theorem ext2_iter2 {ρ ℓ : ℝ} {f : ℝ → ℝ} (hρ : 0 < ρ) (hℓ : 0 < ℓ)
    (hf : ContDiffOn ℝ 2 f (Icc 0 ρ)) :
    EqOn (iteratedDerivWithin 2 (ext2 ρ f) (Icc 0 ℓ)) (taylorSecond ρ f) (Icc 0 ℓ) := by
  intro x hx
  have he1 := ext2_iter1 hρ hℓ hf
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, derivWithin_congr he1 (he1 hx)]
  exact ((taylorExtension_jets hρ hf).2.2.1 x).hasDerivWithinAt.derivWithin
    ((uniqueDiffOn_Icc hℓ) x hx)

/-- Graph node GT-CT-MAIN#rho-extension (a), sup bounds:
`‖E₂f‖_(C²([0,1])) ≤ (5/2)‖f‖_(C²([0,ρ_*]))` for `0 < ρ_*` (only `x − ρ_* ≤ 1` on `[0,1]` is used). -/
theorem ext2_ckNorm {ρ : ℝ} {f : ℝ → ℝ} (hρ : 0 < ρ)
    (hf : ContDiffOn ℝ 2 f (Icc 0 ρ)) :
    ckNorm 2 1 (ext2 ρ f) ≤ 5 / 2 * ckNorm 2 ρ f := by
  set N := ckNorm 2 ρ f with hN
  have hN0 : 0 ≤ N := ckNorm_nonneg
  have hb (j : ℕ) (hj : j ≤ 2) (x : ℝ) (hx : x ∈ Icc 0 ρ) :
      |iteratedDerivWithin j f (Icc 0 ρ) x| ≤ N := abs_le_ckNorm hf hj hx
  have hpin0 := ext2_eqOn hρ hf
  have hpin1 := (taylorExtension_jets hρ hf).2.2.2.2
  have hρmem : ρ ∈ Icc (0 : ℝ) ρ := ⟨hρ.le, le_rfl⟩
  have ha : |taylorFirst ρ f ρ| ≤ N := by
    rw [hpin1 hρmem]
    simpa only [iteratedDerivWithin_one] using hb 1 (by omega) ρ hρmem
  have hbb : |taylorSecond ρ f ρ| ≤ N := by
    rw [taylorSecond_of_ge hρ.le le_rfl]
    exact hb 2 le_rfl ρ hρmem
  have hfρ : |f ρ| ≤ N := by simpa only [iteratedDerivWithin_zero] using hb 0 (by omega) ρ hρmem
  apply ckNorm_le (by linarith)
  intro j hj x hx
  have h01 : (0 : ℝ) < 1 := one_pos
  interval_cases j
  · simp only [iteratedDerivWithin_zero]
    rcases le_or_gt x ρ with hxρ | hxρ
    · rw [ext2_eqOn hρ hf ⟨hx.1, hxρ⟩]
      have := hb 0 (by omega) x ⟨hx.1, hxρ⟩
      simp only [iteratedDerivWithin_zero] at this
      linarith
    · rw [ext2_of_ge hρ hf hxρ.le]
      have hs0 : 0 ≤ x - ρ := by linarith
      have hs1 : x - ρ ≤ 1 := by linarith [hx.2]
      calc |f ρ + taylorFirst ρ f ρ * (x - ρ) + taylorSecond ρ f ρ * (x - ρ) ^ 2 / 2|
          ≤ |f ρ| + |taylorFirst ρ f ρ| * (x - ρ) + |taylorSecond ρ f ρ| * (x - ρ) ^ 2 / 2 := by
            refine (abs_add_three _ _ _).trans ?_
            rw [abs_mul, abs_of_nonneg hs0, abs_div, abs_mul, abs_of_nonneg (by positivity :
              (0 : ℝ) ≤ (x - ρ) ^ 2), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ N + N * 1 + N * 1 / 2 := by
            have h1 : (x - ρ) ^ 2 ≤ 1 := by nlinarith
            have h2 : |taylorFirst ρ f ρ| * (x - ρ) ≤ N * 1 :=
              mul_le_mul ha hs1 hs0 hN0
            have h3 : |taylorSecond ρ f ρ| * (x - ρ) ^ 2 ≤ N * 1 :=
              mul_le_mul hbb h1 (by positivity) hN0
            linarith
        _ = 5 / 2 * N := by ring
  · rw [ext2_iter1 hρ h01 hf hx]
    rcases le_or_gt x ρ with hxρ | hxρ
    · rw [hpin1 ⟨hx.1, hxρ⟩]
      have := hb 1 (by omega) x ⟨hx.1, hxρ⟩
      simp only [iteratedDerivWithin_one] at this
      linarith
    · rw [taylorFirst_of_ge hρ hf hxρ.le]
      have hs0 : 0 ≤ x - ρ := by linarith
      have hs1 : x - ρ ≤ 1 := by linarith [hx.2]
      calc |taylorFirst ρ f ρ + taylorSecond ρ f ρ * (x - ρ)|
          ≤ |taylorFirst ρ f ρ| + |taylorSecond ρ f ρ| * (x - ρ) := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_of_nonneg hs0]
        _ ≤ N + N * 1 := add_le_add ha (mul_le_mul hbb hs1 hs0 hN0)
        _ ≤ 5 / 2 * N := by linarith
  · rw [ext2_iter2 hρ h01 hf hx, taylorSecond_of_nonneg hρ.le hx.1]
    have := hb 2 le_rfl (min ρ x) ⟨le_min hρ.le hx.1, min_le_left _ _⟩
    linarith

/-- Graph node GT-CT-MAIN#rho-extension (a), weighted seminorm:
`[E₂f]_𝒴([0,1]) ≤ √2 [f]_𝒴([0,ρ_*])`, with the quotient set bounded. -/
theorem ext2_ySemi {α ρ : ℝ} {f : ℝ → ℝ} (hα : 0 ≤ α) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hf : MemY α ρ f) :
    BddAbove (wSet 2 α 1 (ext2 ρ f)) ∧ ySemi α 1 (ext2 ρ f) ≤ Real.sqrt 2 * ySemi α ρ f := by
  set S := ySemi α ρ f with hS
  have hS0 : 0 ≤ S := ySemi_nonneg
  have hsq1 : 1 ≤ Real.sqrt 2 := by
    rw [Real.one_le_sqrt]; norm_num
  have hsq0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have he2 := ext2_iter2 hρ one_pos hf.1
  set q := iteratedDerivWithin 2 f (Icc 0 ρ) with hq
  refine wSemi_le (by positivity) ?_
  intro x y hx0 hx1 hy0 hy1 hxy hxy2
  rw [he2 ⟨hx0.le, hx1⟩, he2 ⟨hy0, hy1⟩, taylorSecond_of_nonneg hρ.le hx0.le,
    taylorSecond_of_nonneg hρ.le hy0]
  have hxh : 0 ≤ x ^ (1 / 2 : ℝ) := Real.rpow_nonneg hx0.le _
  have hpow0 : 0 ≤ |x - y| ^ α := Real.rpow_nonneg (abs_nonneg _) _
  -- the admissible pair gives `x/2 ≤ y ≤ 3x/2`
  have hyx : x / 2 ≤ y := by
    rcases le_or_gt y x with h | h
    · rw [abs_of_nonneg (by linarith)] at hxy2; linarith
    · linarith
  have hxy3 : y ≤ 3 * x / 2 := by
    rcases le_or_gt y x with h | h
    · linarith
    · rw [abs_of_neg (by linarith)] at hxy2; linarith
  rcases le_or_gt x ρ with hxρ | hxρ <;> rcases le_or_gt y ρ with hyρ | hyρ
  · -- (i) both in `[0,ρ]`
    rw [min_eq_right hxρ, min_eq_right hyρ]
    have := le_wSemi hf.2 hx0 hxρ hy0 hyρ hxy hxy2
    calc x ^ (1 / 2 : ℝ) * |q x - q y| ≤ S * |x - y| ^ α := this
      _ ≤ Real.sqrt 2 * S * |x - y| ^ α :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hS0 hsq1) hpow0
  · -- (iv) `x ≤ ρ < y`: the difference is `q(ρ) − q(x)`, pair `(x, ρ)` admissible
    rw [min_eq_right hxρ, min_eq_left hyρ.le]
    rcases hxρ.lt_or_eq with hxρ' | hxρ'
    · have hd : 0 < |x - ρ| := abs_pos.mpr (sub_ne_zero.mpr hxρ'.ne)
      have hd2 : |x - ρ| ≤ x / 2 := by
        rw [abs_of_neg (by linarith)]
        rw [abs_of_neg (by linarith)] at hxy2
        linarith
      have := le_wSemi hf.2 hx0 hxρ (le_refl 0 |>.trans hρ.le) le_rfl hd hd2
      have hle : |x - ρ| ^ α ≤ |x - y| ^ α := by
        apply Real.rpow_le_rpow (abs_nonneg _) _ hα
        rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
        linarith
      calc x ^ (1 / 2 : ℝ) * |q x - q ρ| ≤ S * |x - ρ| ^ α := this
        _ ≤ S * |x - y| ^ α := mul_le_mul_of_nonneg_left hle hS0
        _ ≤ Real.sqrt 2 * S * |x - y| ^ α :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hS0 hsq1) hpow0
    · subst hxρ'
      simp only [sub_self, abs_zero, mul_zero]
      positivity
  · -- (iii) `y ≤ ρ < x`: the difference is `q(ρ) − q(y)`, pair `(ρ, y)` admissible
    rw [min_eq_left hxρ.le, min_eq_right hyρ]
    rcases hyρ.lt_or_eq with hyρ' | hyρ'
    · have hd : 0 < |ρ - y| := abs_pos.mpr (sub_ne_zero.mpr hyρ'.ne')
      have hd2 : |ρ - y| ≤ ρ / 2 := by
        rw [abs_of_pos (by linarith)]
        linarith
      have hmain := le_wSemi hf.2 hρ le_rfl hy0 hyρ hd hd2
      have hle : |ρ - y| ^ α ≤ |x - y| ^ α := by
        apply Real.rpow_le_rpow (abs_nonneg _) _ hα
        rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
        linarith
      -- `x ≤ 2y ≤ 2ρ`, so `x^½ ≤ √2 ρ^½`
      have hx2ρ : x ≤ 2 * ρ := by linarith
      have hxρh : x ^ (1 / 2 : ℝ) ≤ Real.sqrt 2 * ρ ^ (1 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.mul_rpow (by norm_num) hρ.le]
        exact Real.rpow_le_rpow hx0.le hx2ρ (by norm_num)
      have hρh : 0 ≤ ρ ^ (1 / 2 : ℝ) := Real.rpow_nonneg hρ.le _
      calc x ^ (1 / 2 : ℝ) * |q ρ - q y|
          ≤ Real.sqrt 2 * ρ ^ (1 / 2 : ℝ) * |q ρ - q y| :=
            mul_le_mul_of_nonneg_right hxρh (abs_nonneg _)
        _ = Real.sqrt 2 * (ρ ^ (1 / 2 : ℝ) * |q ρ - q y|) := by ring
        _ ≤ Real.sqrt 2 * (S * |ρ - y| ^ α) := mul_le_mul_of_nonneg_left hmain hsq0
        _ ≤ Real.sqrt 2 * (S * |x - y| ^ α) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle hS0) hsq0
        _ = Real.sqrt 2 * S * |x - y| ^ α := by ring
    · subst hyρ'
      simp only [sub_self, abs_zero, mul_zero]
      positivity
  · -- (ii) both beyond `ρ`: the difference vanishes
    rw [min_eq_left hxρ.le, min_eq_left hyρ.le]
    simp only [sub_self, abs_zero, mul_zero]
    positivity

/-- Graph node GT-CT-MAIN#rho-extension (a) (proof L.177-L.206):
for `0 < ρ_* ≤ 1` and `f ∈ 𝒴_α([0,ρ_*])`, `E₂f ∈ 𝒴_α([0,1])`, `E₂f = f` on `[0,ρ_*]`,
`‖E₂f‖_(C²([0,1])) ≤ (5/2)‖f‖_(C²)`, `[E₂f]_𝒴 ≤ √2 [f]_𝒴` and
`‖E₂f‖_(𝒴([0,1])) ≤ (5/2)‖f‖_(𝒴([0,ρ_*]))`. -/
theorem gtCtMainRhoExtension_ext2 {α ρ : ℝ} {f : ℝ → ℝ} (hα : 0 ≤ α) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hf : MemY α ρ f) :
    MemY α 1 (ext2 ρ f) ∧ EqOn (ext2 ρ f) f (Icc 0 ρ) ∧
    ckNorm 2 1 (ext2 ρ f) ≤ 5 / 2 * ckNorm 2 ρ f ∧
    ySemi α 1 (ext2 ρ f) ≤ Real.sqrt 2 * ySemi α ρ f ∧
    yNorm α 1 (ext2 ρ f) ≤ 5 / 2 * yNorm α ρ f := by
  obtain ⟨hbdd, hsemi⟩ := ext2_ySemi hα hρ hρ1 hf
  have hck := ext2_ckNorm hρ hf.1
  refine ⟨⟨(ext2_contDiff hρ hf.1).contDiffOn, hbdd⟩, ext2_eqOn hρ hf.1, hck, hsemi, ?_⟩
  have hS0 : 0 ≤ ySemi α ρ f := ySemi_nonneg
  have hsq : Real.sqrt 2 ≤ 5 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  unfold yNorm
  nlinarith

/-- `E₂f` is pinned at the vertex: `(E₂f)(0) = f(0)`. -/
theorem ext2_zero {ρ : ℝ} {f : ℝ → ℝ} (hρ : 0 < ρ) (hf : ContDiffOn ℝ 2 f (Icc 0 ρ)) :
    ext2 ρ f 0 = f 0 :=
  ext2_eqOn hρ hf ⟨le_rfl, hρ.le⟩

end CriticalCollapse.Rho254

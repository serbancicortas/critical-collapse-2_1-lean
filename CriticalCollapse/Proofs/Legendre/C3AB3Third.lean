module

public import CriticalCollapse.Proofs.Centre.AB3Formula
public import CriticalCollapse.Proofs.Centre.C3AB3HHolder
public import CriticalCollapse.Proofs.Abel2.SupBounds

/-!
# C3-AB3#formula: the exact third-order Abel inversion formula `F‴ = 𝔐₃[q]`

Source: §2.2, C3-AB3, display L.184–186 and proof
steps 1 and 3, L.194–203. `F := 𝔄⁻¹f` is the `abelInverse` ((★), GT-CT-AB0);
`I[h]` is `abelI`, the Marchaud derivative is GT-CT-AB1 (`gtCtAb1_marchaud`); the substitution
`σ = τx` is `Centre.marchaud_subst` (GT-CT-AB3 interior formula file); `h(σ) = σ²q(σ)` is
`Centre.c3h`, `α`-Hölder by C3-AB3#h-holder (`Centre.c3Ab3_hHolder`). Derivatives of `F` and
`f` are within-domain derivatives on `[0,ℓ]`.

Step 1 (L.194): `F = f(0) + τH`, `H^{(i)}(τ) = ∫₀¹ x^i f^{(i+1)}(τx)k(x)dx` (`i ≤ 2`), so
`F′ = H + τH′`, `F″ = 2H′ + τH″`, `F‴ = 3H″ + τH‴`, and `H″ = τ^{−5/2} I[h]`.
Step 3 (L.199–203): `F‴ = ½H″ + τ^{−3/2} I[h]′ = 𝔐₃[q]`.
-/

@[expose] public section

namespace CriticalCollapse.C3Formula

open Real Set MeasureTheory intervalIntegral Filter Topology
open CriticalCollapse.Abel CriticalCollapse.Abel2 CriticalCollapse.Centre CriticalCollapse.YClass

/-- `𝔐₃[q](τ) := (8/3)q(τ) + ½∫₀¹x²q(τx)k(x)dx + ½∫₀¹x²(q(τ) − q(τx))(1−x)^{−3/2}dx`,
`k(x) = (1−x)^{−1/2} τ = 0` the same expression equals
`(16/5)q(0)` (`abelM3_zero`), the source's definition `𝔐₃[q](0) := (16/5)q(0)` (L.186). -/
noncomputable def abelM3 (q : ℝ → ℝ) (τ : ℝ) : ℝ :=
  (8 / 3) * q τ + (1 / 2) * (∫ x in (0 : ℝ)..1, x ^ 2 * q (τ * x) * (1 - x) ^ (-(1 / 2 : ℝ))) +
    (1 / 2) * ∫ x in (0 : ℝ)..1, x ^ 2 * (q τ - q (τ * x)) * (1 - x) ^ (-(3 / 2 : ℝ))

/-- The weighted kernel integral `∫₀¹ x^i g(τx) k(x) dx`; with `g = f^{(i+1)}` this is `H^{(i)}`
of. -/
noncomputable def kPsi (i : ℕ) (g : ℝ → ℝ) (τ : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, x ^ i * g (τ * x) * (1 - x) ^ (-(1 / 2 : ℝ))

/-- Helper: `d/dτ ∫₀¹ x^i G(τx)k(x)dx = ∫₀¹ x^{i+1} G′(τx)k(x)dx` for a globally `C¹` `G`. -/
lemma hasDerivAt_kPsi (i : ℕ) {G G' : ℝ → ℝ} (hG : ∀ y, HasDerivAt G (G' y) y)
    (hG' : Continuous G') (τ₀ : ℝ) : HasDerivAt (kPsi i G) (kPsi (i + 1) G' τ₀) τ₀ := by
  have hGc : Continuous G := continuous_iff_continuousAt.2 fun y => (hG y).continuousAt
  have hk : AEStronglyMeasurable (fun x : ℝ => (1 - x) ^ (-(1 / 2 : ℝ))) volume :=
    ((measurable_const.sub measurable_id).pow_const _).aestronglyMeasurable
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-(|τ₀| + 1)) (|τ₀| + 1)) hG'.continuousOn
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := 1)
    (F := fun τ x => x ^ i * G (τ * x) * (1 - x) ^ (-(1 / 2 : ℝ)))
    (F' := fun τ x => x ^ (i + 1) * G' (τ * x) * (1 - x) ^ (-(1 / 2 : ℝ)))
    (bound := fun x => B * (1 - x) ^ (-(1 / 2 : ℝ)))
    (x₀ := τ₀) (s := Ioo (τ₀ - 1) (τ₀ + 1))
    (Ioo_mem_nhds (show τ₀ - 1 < τ₀ by linarith) (show τ₀ < τ₀ + 1 by linarith))
    (Eventually.of_forall fun τ =>
      ((((continuous_pow i).mul (hGc.comp (continuous_const.mul continuous_id))).aestronglyMeasurable).mul
        hk).restrict)
    (intervalIntegrable_one_sub_rpow.continuousOn_mul
      ((continuous_pow i).mul (hGc.comp (continuous_const.mul continuous_id))).continuousOn)
    ((((continuous_pow (i + 1)).mul
      (hG'.comp (continuous_const.mul continuous_id))).aestronglyMeasurable.mul hk).restrict)
    (Eventually.of_forall fun t ht τ hτ => by
      rw [uIoc_of_le zero_le_one] at ht
      have hmem : τ * t ∈ Icc (-(|τ₀| + 1)) (|τ₀| + 1) := by
        have h1 : |τ| ≤ |τ₀| + 1 := by
          rw [abs_le]; constructor <;> cases abs_cases τ₀ <;> linarith [hτ.1, hτ.2]
        have h2 : |τ * t| ≤ |τ₀| + 1 := by
          rw [abs_mul, abs_of_pos ht.1]
          nlinarith [abs_nonneg τ, ht.2]
        exact abs_le.1 h2
      have hkn := rpow_neg_half_nonneg (1 - t)
      have htp : 0 ≤ t ^ (i + 1) := pow_nonneg ht.1.le _
      have ht1 : t ^ (i + 1) ≤ 1 := pow_le_one₀ ht.1.le ht.2
      have hb0 := hB _ hmem
      simp only [norm_mul, Real.norm_eq_abs] at hb0 ⊢
      rw [abs_of_nonneg htp, abs_of_nonneg hkn]
      have hb : t ^ (i + 1) * |G' (τ * t)| ≤ B := by nlinarith [abs_nonneg (G' (τ * t))]
      exact mul_le_mul_of_nonneg_right hb hkn)
    (intervalIntegrable_one_sub_rpow.const_mul B)
    (Eventually.of_forall fun t _ τ _ => by
      have h1 : HasDerivAt (fun y : ℝ => y * t) t τ := by
        simpa using (hasDerivAt_id τ).mul_const t
      have h2 := (hG (τ * t)).comp τ h1
      exact ((h2.const_mul (t ^ i)).mul_const ((1 - t) ^ (-(1 / 2 : ℝ)))).congr_deriv (by ring))
  exact h.2

lemma mul_mem_Icc {ℓ τ x : ℝ} (hτ : τ ∈ Icc 0 ℓ) (hx : x ∈ uIcc (0 : ℝ) 1) :
    τ * x ∈ Icc 0 ℓ := by
  rw [uIcc_of_le zero_le_one] at hx
  exact ⟨mul_nonneg hτ.1 hx.1, by nlinarith [hτ.1, hτ.2, hx.1, hx.2]⟩

lemma kPsi_congr {ℓ : ℝ} {g g' : ℝ → ℝ} (i : ℕ) {τ : ℝ} (hτ : τ ∈ Icc 0 ℓ)
    (h : ∀ y ∈ Icc 0 ℓ, g y = g' y) : kPsi i g τ = kPsi i g' τ :=
  intervalIntegral.integral_congr fun x hx => by
    simp only [h _ (mul_mem_Icc hτ hx)]

/-- Helper: differentiation of `kPsi i g` within `[0,ℓ]` for `g ∈ C¹([0,ℓ])` (via the affine
`C¹` extension `c1Extend`). -/
lemma hasDerivWithinAt_kPsi {ℓ : ℝ} (hℓ : 0 < ℓ) (i : ℕ) {g g' : ℝ → ℝ}
    (hg : ∀ y ∈ Icc 0 ℓ, HasDerivWithinAt g (g' y) (Icc 0 ℓ) y)
    (hg' : ContinuousOn g' (Icc 0 ℓ)) {τ : ℝ} (hτ : τ ∈ Icc 0 ℓ) :
    HasDerivWithinAt (kPsi i g) (kPsi (i + 1) g' τ) (Icc 0 ℓ) τ := by
  have hec : Continuous fun y => g' (projIcc 0 ℓ hℓ.le y) :=
    hg'.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      (fun y => (projIcc 0 ℓ hℓ.le y).2)
  have hD := hasDerivAt_c1Extend hℓ hg
  have := (hasDerivAt_kPsi i hD hec τ).hasDerivWithinAt (s := Icc 0 ℓ)
  have e1 : ∀ y ∈ Icc 0 ℓ, kPsi i g y = kPsi i (c1Extend ℓ g g') y := fun y hy =>
    kPsi_congr i hy (fun z hz => (c1Extend_eq hz).symm)
  have e2 : kPsi (i + 1) (fun y => g' (projIcc 0 ℓ hℓ.le y)) τ = kPsi (i + 1) g' τ :=
    kPsi_congr (i + 1) hτ (fun z hz => by simp only [projIcc_of_mem hℓ.le hz])
  rw [e2] at this
  exact this.congr e1 (e1 τ hτ)

/-- `∫₀¹ x²(1−x)^{−1/2} dx = B(3,½) = 16/15`. -/
lemma integral_x2_kernel : ∫ x in (0 : ℝ)..1, x ^ 2 * (1 - x) ^ (-(1 / 2 : ℝ)) = 16 / 15 := by
  have h := intervalIntegral.integral_comp_sub_left
    (fun x : ℝ => (1 - x) ^ 2 * x ^ (-(1 / 2 : ℝ))) (a := 0) (b := 1) 1
  simp only [sub_zero, sub_self, sub_sub_cancel] at h
  rw [h]
  have e : ∀ x ∈ uIcc (0 : ℝ) 1, (1 - x) ^ 2 * x ^ (-(1 / 2 : ℝ)) =
      x ^ (-(1 / 2 : ℝ)) - 2 * x ^ (1 / 2 : ℝ) + x ^ (3 / 2 : ℝ) := by
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    rcases hx.1.lt_or_eq with hx0 | hx0
    · have h1 : x ^ (1 / 2 : ℝ) = x * x ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_one_add' hx0.le (by norm_num)]; norm_num
      have h3 : x ^ (3 / 2 : ℝ) = x ^ 2 * x ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hx0]; norm_num
      rw [h1, h3]; ring
    · subst hx0; simp [Real.zero_rpow]
  rw [intervalIntegral.integral_congr e, intervalIntegral.integral_add
    ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).sub
      ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul 2))
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)),
    intervalIntegral.integral_sub (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
      ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul 2),
    intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by norm_num)), integral_rpow (Or.inl (by norm_num)),
    integral_rpow (Or.inl (by norm_num))]
  norm_num

/-- `𝔐₃[c] = (16/5)c 8/3 + ½B(3,½) = 16/5`). -/
lemma abelM3_const (c τ : ℝ) : abelM3 (fun _ => c) τ = (16 / 5) * c := by
  simp only [abelM3, sub_self, mul_zero, zero_mul, intervalIntegral.integral_zero]
  have : ∫ x in (0 : ℝ)..1, x ^ 2 * c * (1 - x) ^ (-(1 / 2 : ℝ)) = c * (16 / 15) := by
    rw [← integral_x2_kernel, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ => by ring
  rw [this]; ring

/-- `𝔐₃[q](0) = (16/5)q(0)` (the source's convention at the vertex, L.186). -/
lemma abelM3_zero (q : ℝ → ℝ) : abelM3 q 0 = (16 / 5) * q 0 := by
  have : abelM3 q 0 = abelM3 (fun _ => q 0) 0 := by simp only [abelM3, zero_mul]
  rw [this, abelM3_const]

/-- Helper: `h = c3h ℓ f` satisfies the Hölder hypothesis of GT-CT-AB1 (from C3-AB3#h-holder). -/
lemma c3h_holder {α ℓ : ℝ} (hα : 1 / 2 < α ∧ α < 1) (hℓ1 : ℓ ≤ 1) {f : ℝ → ℝ}
    (hf : MemY3 α ℓ f) :
    ∃ C, ∀ x ∈ Icc 0 ℓ, ∀ y ∈ Icc 0 ℓ, |c3h ℓ f x - c3h ℓ f y| ≤ C * |x - y| ^ α := by
  obtain ⟨hb, -⟩ := c3Ab3_hHolder hα hℓ1 hf
  refine ⟨holderSemi α ℓ (c3h ℓ f), fun x hx y hy => ?_⟩
  rcases eq_or_ne x y with rfl | hxy
  · simp [Real.zero_rpow (by linarith : α ≠ 0)]
  · have hpos : 0 < |x - y| ^ α := Real.rpow_pos_of_pos (abs_pos.2 (sub_ne_zero.2 hxy)) α
    have := le_csSup hb ⟨x, hx, y, hy, hxy, rfl⟩
    rwa [div_le_iff₀ hpos] at this

/-- Step 1 of, exported for the vertex-bound consumer:
`abelInverse ℓ f` is `C²` on the closed interval `[0,ℓ]`. -/
lemma abelInverse_contDiffOn_two_of_memY3 {α ℓ : ℝ} (hℓ : 0 < ℓ) {f : ℝ → ℝ}
    (hf : MemY3 α ℓ f) : ContDiffOn ℝ 2 (abelInverse ℓ f) (Icc 0 ℓ) := by
  let U := Icc (0 : ℝ) ℓ
  have hU : UniqueDiffOn ℝ U := uniqueDiffOn_Icc hℓ
  have hf3 := hf.1
  let g1 := derivWithin f U
  let g2 := derivWithin g1 U
  let g3 := derivWithin g2 U
  have g1C2 : ContDiffOn ℝ 2 g1 U := hf3.derivWithin hU (by norm_num)
  have g2C1 : ContDiffOn ℝ 1 g2 U := g1C2.derivWithin hU (by norm_num)
  have hg1d : ∀ y ∈ U, HasDerivWithinAt g1 (g2 y) U y := fun y hy =>
    ((g1C2.differentiableOn (by norm_num)) y hy).hasDerivWithinAt
  have hg2d : ∀ y ∈ U, HasDerivWithinAt g2 (g3 y) U y := fun y hy =>
    ((g2C1.differentiableOn (by norm_num)) y hy).hasDerivWithinAt
  have hg2c : ContinuousOn g2 U := g2C1.continuousOn
  have hg3c : ContinuousOn g3 U := g2C1.continuousOn_derivWithin hU le_rfl
  let F1 : ℝ → ℝ := fun t => kPsi 0 g1 t + t * kPsi 1 g2 t
  let F2 : ℝ → ℝ := fun t => 2 * kPsi 1 g2 t + t * kPsi 2 g3 t
  have hF : ∀ t, abelInverse ℓ f t = f 0 + t * kPsi 0 g1 t := by
    intro t
    simp only [abelInverse, kPsi, pow_zero, one_mul]
    rfl
  have dF : ∀ t ∈ U, HasDerivWithinAt (abelInverse ℓ f) (F1 t) U t := by
    intro t ht
    have := ((hasDerivWithinAt_id t U).mul
      (hasDerivWithinAt_kPsi hℓ 0 hg1d hg2c ht)).const_add (f 0)
    refine (this.congr (fun y _ => hF y) (hF t)).congr_deriv ?_
    simp [F1]
  have dF1 : ∀ t ∈ U, HasDerivWithinAt F1 (F2 t) U t := by
    intro t ht
    have := (hasDerivWithinAt_kPsi hℓ 0 hg1d hg2c ht).add
      ((hasDerivWithinAt_id t U).mul (hasDerivWithinAt_kPsi hℓ 1 hg2d hg3c ht))
    refine this.congr_deriv ?_
    simp only [F2, id]
    norm_num
    ring
  have hPsi1 : ContinuousOn (kPsi 1 g2) U := by
    intro t ht
    exact (hasDerivWithinAt_kPsi hℓ 1 hg2d hg3c ht).continuousWithinAt
  have hPsi2 : ContinuousOn (kPsi 2 g3) U := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hg3c
    let g3e : ℝ → ℝ := fun y => g3 (projIcc 0 ℓ hℓ.le y)
    have hg3e : Continuous g3e := hg3c.comp_continuous
      (continuous_subtype_val.comp continuous_projIcc) (fun y => (projIcc 0 ℓ hℓ.le y).2)
    have hg3B : ∀ y, ‖g3e y‖ ≤ B := fun y => hB _ (projIcc 0 ℓ hℓ.le y).2
    have hk : AEStronglyMeasurable (fun x : ℝ => (1 - x) ^ (-(1 / 2 : ℝ))) volume :=
      ((measurable_const.sub measurable_id).pow_const _).aestronglyMeasurable
    have hcont : Continuous fun t => ∫ x in (0 : ℝ)..1,
        x ^ 2 * g3e (t * x) * (1 - x) ^ (-(1 / 2 : ℝ)) := by
      refine intervalIntegral.continuous_of_dominated_interval
        (bound := fun x => B * (1 - x) ^ (-(1 / 2 : ℝ))) (fun t => ?_) (fun t => ?_)
        (intervalIntegrable_one_sub_rpow.const_mul B) ?_
      · exact ((continuous_pow 2).mul (hg3e.comp (continuous_const.mul continuous_id))).aestronglyMeasurable.mul hk |>.restrict
      · refine Filter.Eventually.of_forall fun x hx => ?_
        rw [uIoc_of_le zero_le_one] at hx
        have hkx := rpow_neg_half_nonneg (1 - x)
        have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
        have hx2le : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
        simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg hx2, abs_of_nonneg hkx]
        have hb : x ^ 2 * ‖g3e (t * x)‖ ≤ B := by
          nlinarith [norm_nonneg (g3e (t * x)), hg3B (t * x)]
        exact mul_le_mul_of_nonneg_right hb hkx
      · exact Filter.Eventually.of_forall fun x _ => by fun_prop
    refine ContinuousOn.congr (f := fun t => ∫ x in (0 : ℝ)..1,
      x ^ 2 * g3e (t * x) * (1 - x) ^ (-(1 / 2 : ℝ))) hcont.continuousOn ?_
    intro t ht
    unfold kPsi
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    have htx : t * x ∈ U := ⟨mul_nonneg ht.1 hx.1,
      by nlinarith [ht.1, ht.2, hx.1, hx.2]⟩
    simp only [g3e, projIcc_of_mem hℓ.le htx]
  have hF2c : ContinuousOn F2 U := by
    exact (hPsi1.const_mul 2).add (continuousOn_id.mul hPsi2)
  have hderF : ∀ t ∈ U, derivWithin (abelInverse ℓ f) U t = F1 t := by
    intro t ht
    exact (dF t ht).derivWithin (hU t ht)
  have hderF1 : ∀ t ∈ U, derivWithin F1 U t = F2 t := by
    intro t ht
    exact (dF1 t ht).derivWithin (hU t ht)
  have hF1C1 : ContDiffOn ℝ 1 F1 U := by
    change ContDiffOn ℝ (0 + 1) F1 U
    rw [contDiffOn_succ_iff_derivWithin (n := 0) hU]
    refine ⟨?_, by simp, ?_⟩
    · intro t ht
      exact (dF1 t ht).differentiableWithinAt
    · exact (contDiffOn_zero.mpr hF2c).congr hderF1
  change ContDiffOn ℝ (1 + 1) (abelInverse ℓ f) U
  rw [contDiffOn_succ_iff_derivWithin (n := 1) hU]
  refine ⟨?_, by simp, ?_⟩
  · intro t ht
    exact (dF t ht).differentiableWithinAt
  · exact hF1C1.congr hderF

/-- Integrability of the Marchaud kernel required by the holder-bound consumer. -/
lemma c3Ab3_marchaud_integrable {α ℓ : ℝ} (hα : 1 / 2 < α ∧ α < 1) (hℓ1 : ℓ ≤ 1)
    {f : ℝ → ℝ} (hf : MemY3 α ℓ f) {τ : ℝ} (hτ : τ ∈ Ioc 0 ℓ) :
    IntervalIntegrable (fun x => x ^ 2 * (iteratedDerivWithin 3 f (Icc 0 ℓ) τ -
      iteratedDerivWithin 3 f (Icc 0 ℓ) (τ * x)) * (1 - x) ^ (-(3 / 2 : ℝ))) volume 0 1 := by
  have hℓ : 0 < ℓ := hτ.1.trans_le hτ.2
  let U := Icc (0 : ℝ) ℓ
  have hf3 := hf.1
  let g1 := derivWithin f U
  let g2 := derivWithin g1 U
  let g3 := derivWithin g2 U
  have hq : iteratedDerivWithin 3 f U = g3 := by
    rw [iteratedDerivWithin_succ', iteratedDerivWithin_succ', iteratedDerivWithin_one]
  have hHol := c3h_holder hα hℓ1 hf
  obtain ⟨-, -, -, hIint⟩ := gtCtAb1_marchaud hα.1 hHol
  let h : ℝ → ℝ := c3h ℓ f
  have hhq : ∀ σ, c3h ℓ f σ = σ ^ 2 * g3 σ := fun σ => by
    simp only [c3h]
    exact congrArg (σ ^ 2 * ·) (congrFun hq σ)
  let k3 : ℝ → ℝ := fun x => (1 - x) ^ (-(3 / 2 : ℝ))
  have hA : IntervalIntegrable (fun x => (g3 τ - x ^ 2 * g3 (τ * x)) * k3 x) volume 0 1 := by
    have h0 := (hIint τ hτ).comp_mul_left (c := τ)
    rw [zero_div, div_self hτ.1.ne'] at h0
    have hu : 0 < τ ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos hτ.1 _
    refine (h0.const_mul ((τ ^ 2 * τ ^ (-(3 / 2 : ℝ)))⁻¹)).congr_uIoo fun x hx => ?_
    rw [uIoo_of_le zero_le_one] at hx
    simp_rw [show τ - τ * x = τ * (1 - x) by ring]
    rw [Real.mul_rpow hτ.1.le (by linarith [hx.2]), hhq, hhq]
    field_simp [hτ.1.ne']
    ring
  have hC : IntervalIntegrable (fun x : ℝ => (1 + x) * (1 - x) ^ (-(1 / 2 : ℝ))) volume 0 1 :=
    intervalIntegrable_one_sub_rpow.continuousOn_mul (by fun_prop)
  have hsplit : ∀ x ∈ uIcc (0 : ℝ) 1,
      (g3 τ - x ^ 2 * g3 (τ * x)) * k3 x =
        x ^ 2 * (g3 τ - g3 (τ * x)) * k3 x +
          g3 τ * ((1 + x) * (1 - x) ^ (-(1 / 2 : ℝ))) := by
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    simp only [k3]
    rcases hx.2.lt_or_eq with hx1 | hx1
    · have hpos : 0 < 1 - x := by linarith
      have e : (1 - x) ^ (-(1 / 2 : ℝ)) =
          (1 - x) * (1 - x) ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.rpow_one_add' hpos.le (by norm_num)]; norm_num
      rw [e]; ring
    · subst hx1; simp [Real.zero_rpow]
  have hB : IntervalIntegrable (fun x => x ^ 2 * (g3 τ - g3 (τ * x)) * k3 x) volume 0 1 := by
    refine (hA.sub (hC.const_mul (g3 τ))).congr_uIoo fun x hx => ?_
    have hx' : x ∈ uIcc (0 : ℝ) 1 := by
      rw [uIoo_of_le zero_le_one] at hx
      rw [uIcc_of_le zero_le_one]
      exact ⟨hx.1.le, hx.2.le⟩
    simp only
    rw [hsplit x hx']
    ring
  have heq : (fun x => x ^ 2 * (iteratedDerivWithin 3 f U τ -
      iteratedDerivWithin 3 f U (τ * x)) * (1 - x) ^ (-(3 / 2 : ℝ))) =
      (fun x => x ^ 2 * (g3 τ - g3 (τ * x)) * k3 x) := by
    funext x
    simp only [k3]
    rw [show iteratedDerivWithin 3 f U = g3 from hq]
  exact hB.congr_uIoo fun x hx => by
    rw [show iteratedDerivWithin 3 f U = g3 from hq]

/-- C3-AB3#formula (proof steps 1 and 3,
L.194–203): for `α ∈ (½,1)`, `ℓ ≤ 1`, `f ∈ 𝒴³_α([0,ℓ])`, `q := f‴` and `F := 𝔄⁻¹f`, at every
`τ ∈ (0,ℓ]` the function `F` is three times differentiable within `[0,ℓ]` and
`F‴(τ) = 𝔐₃[q](τ) = (8/3)q(τ) + ½∫₀¹x²q(τx)k dx + ½∫₀¹x²(q(τ)−q(τx))(1−x)^{−3/2}dx`;
moreover `𝔐₃[c] = (16/5)c` for constants, `𝔐₃[q](0) = (16/5)q(0)`, `F ∈ C²([0,ℓ])`,
and the Marchaud integrand is interval-integrable for each `τ ∈ (0,ℓ]`. -/
theorem c3Ab3_formula {α ℓ : ℝ} (hα : 1 / 2 < α ∧ α < 1) (hℓ1 : ℓ ≤ 1) {f : ℝ → ℝ}
    (hf : MemY3 α ℓ f) :
    (∀ τ ∈ Ioc 0 ℓ,
      HasDerivWithinAt (abelInverse ℓ f)
        (iteratedDerivWithin 1 (abelInverse ℓ f) (Icc 0 ℓ) τ) (Icc 0 ℓ) τ ∧
      HasDerivWithinAt (iteratedDerivWithin 1 (abelInverse ℓ f) (Icc 0 ℓ))
        (iteratedDerivWithin 2 (abelInverse ℓ f) (Icc 0 ℓ) τ) (Icc 0 ℓ) τ ∧
      HasDerivWithinAt (iteratedDerivWithin 2 (abelInverse ℓ f) (Icc 0 ℓ))
        (abelM3 (iteratedDerivWithin 3 f (Icc 0 ℓ)) τ) (Icc 0 ℓ) τ ∧
      iteratedDerivWithin 3 (abelInverse ℓ f) (Icc 0 ℓ) τ =
        abelM3 (iteratedDerivWithin 3 f (Icc 0 ℓ)) τ) ∧
    (∀ c τ : ℝ, abelM3 (fun _ => c) τ = (16 / 5) * c) ∧
    abelM3 (iteratedDerivWithin 3 f (Icc 0 ℓ)) 0 =
      (16 / 5) * iteratedDerivWithin 3 f (Icc 0 ℓ) 0 ∧
    ContDiffOn ℝ 2 (abelInverse ℓ f) (Icc 0 ℓ) ∧
    (∀ τ ∈ Ioc 0 ℓ, IntervalIntegrable
      (fun x => x ^ 2 * (iteratedDerivWithin 3 f (Icc 0 ℓ) τ -
        iteratedDerivWithin 3 f (Icc 0 ℓ) (τ * x)) * (1 - x) ^ (-(3 / 2 : ℝ))) volume 0 1) := by
  refine ⟨?_, abelM3_const, abelM3_zero _, ?_, ?_⟩
  intro τ hτ
  have hℓ : 0 < ℓ := hτ.1.trans_le hτ.2
  have hτ0 : 0 < τ := hτ.1
  have hτU : τ ∈ Icc 0 ℓ := ⟨hτ0.le, hτ.2⟩
  have hHol := c3h_holder hα hℓ1 hf
  obtain ⟨-, -, hIder, hIint⟩ := gtCtAb1_marchaud hα.1 hHol
  set U := Icc (0 : ℝ) ℓ with hUdef
  have hU : UniqueDiffOn ℝ U := uniqueDiffOn_Icc hℓ
  have hf3 := hf.1
  set g1 := derivWithin f U with hg1def
  set g2 := derivWithin g1 U with hg2def
  set g3 := derivWithin g2 U with hg3def
  have hq : iteratedDerivWithin 3 f U = g3 := by
    rw [iteratedDerivWithin_succ', iteratedDerivWithin_succ', iteratedDerivWithin_one]
  have g1C2 : ContDiffOn ℝ 2 g1 U := hf3.derivWithin hU (by norm_num)
  have g2C1 : ContDiffOn ℝ 1 g2 U := g1C2.derivWithin hU (by norm_num)
  have hg1d : ∀ y ∈ U, HasDerivWithinAt g1 (g2 y) U y := fun y hy =>
    ((g1C2.differentiableOn (by norm_num)) y hy).hasDerivWithinAt
  have hg2d : ∀ y ∈ U, HasDerivWithinAt g2 (g3 y) U y := fun y hy =>
    ((g2C1.differentiableOn (by norm_num)) y hy).hasDerivWithinAt
  have hg2c : ContinuousOn g2 U := g2C1.continuousOn
  have hg3c : ContinuousOn g3 U := g2C1.continuousOn_derivWithin hU le_rfl
  -- step 1: F = f(0) + τH and the first two derivatives (on all of `[0,ℓ]`)
  set F := abelInverse ℓ f with hFdef
  have hF : ∀ t, F t = f 0 + t * kPsi 0 g1 t := fun t => by
    simp only [hFdef, abelInverse, kPsi, pow_zero, one_mul]
    rfl
  set F1 : ℝ → ℝ := fun t => kPsi 0 g1 t + t * kPsi 1 g2 t with hF1def
  set F2 : ℝ → ℝ := fun t => 2 * kPsi 1 g2 t + t * kPsi 2 g3 t with hF2def
  have dF : ∀ t ∈ U, HasDerivWithinAt F (F1 t) U t := by
    intro t ht
    have := ((hasDerivWithinAt_id t U).mul (hasDerivWithinAt_kPsi hℓ 0 hg1d hg2c ht)).const_add
      (f 0)
    refine (this.congr (fun y _ => hF y) (hF t)).congr_deriv ?_
    simp [hF1def]
  have dF1 : ∀ t ∈ U, HasDerivWithinAt F1 (F2 t) U t := by
    intro t ht
    have := (hasDerivWithinAt_kPsi hℓ 0 hg1d hg2c ht).add
      ((hasDerivWithinAt_id t U).mul (hasDerivWithinAt_kPsi hℓ 1 hg2d hg3c ht))
    refine this.congr_deriv ?_
    simp only [hF2def, id]
    norm_num
    ring
  -- `h(σ) = σ² q(σ)` and `H″ = τ^{-5/2} I[h]`
  set h := c3h ℓ f with hhdef
  have hhq : ∀ σ, h σ = σ ^ 2 * g3 σ := fun σ => by
    simp only [hhdef, c3h]
    exact congrArg (σ ^ 2 * ·) (congrFun hq σ)
  have hPsi2 : ∀ s, 0 < s → kPsi 2 g3 s = s ^ (-(5 / 2 : ℝ)) * abelI h s := by
    intro s hs
    rw [abelI_eq_psi h hs]
    have e : abelPsi h s = s ^ 2 * kPsi 2 g3 s := by
      rw [abelPsi, kPsi, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ => ?_
      simp only [hhq]; ring
    rw [e]
    have : s ^ (-(5 / 2 : ℝ)) * (s ^ (1 / 2 : ℝ) * s ^ 2) = 1 := by
      rw [← Real.rpow_natCast s 2, ← Real.rpow_add hs, ← Real.rpow_add hs]; norm_num
    linear_combination (-(kPsi 2 g3 s)) * this
  -- step 3: the derivative of `H″` within `(0,ℓ]`
  set D : ℝ := (-(5 / 2 : ℝ)) * τ ^ (-(5 / 2 : ℝ) - 1) * abelI h τ +
    τ ^ (-(5 / 2 : ℝ)) * marchaudRHS h τ with hDdef
  have hR : HasDerivWithinAt (kPsi 2 g3) D (Ioc 0 ℓ) τ := by
    have hp : HasDerivAt (fun s : ℝ => s ^ (-(5 / 2 : ℝ))) ((-(5 / 2)) * τ ^ (-(5 / 2 : ℝ) - 1)) τ :=
      Real.hasDerivAt_rpow_const (Or.inl hτ0.ne')
    have := hp.hasDerivWithinAt.mul (hIder τ hτ)
    exact this.congr (fun s hs => hPsi2 s hs.1) (hPsi2 τ hτ0)
  have dF2 : HasDerivWithinAt F2 (2 * kPsi 2 g3 τ + (1 * kPsi 2 g3 τ + τ * D)) (Ioc 0 ℓ) τ := by
    have h1 := ((hasDerivWithinAt_kPsi hℓ 1 hg2d hg3c hτU).mono Ioc_subset_Icc_self).const_mul 2
    have h2 := (hasDerivWithinAt_id τ (Ioc 0 ℓ)).mul hR
    exact h1.add h2
  -- the Marchaud term in the variable `x = σ/τ`
  set k3 : ℝ → ℝ := fun x => (1 - x) ^ (-(3 / 2 : ℝ)) with hk3
  set J1 : ℝ := ∫ x in (0 : ℝ)..1, (g3 τ - x ^ 2 * g3 (τ * x)) * k3 x with hJ1
  set J2 : ℝ := ∫ x in (0 : ℝ)..1, x ^ 2 * (g3 τ - g3 (τ * x)) * k3 x with hJ2
  have hJx : ∫ x in (0 : ℝ)..1, (h τ - h (τ * x)) * (1 - x) ^ (-(3 / 2 : ℝ)) = τ ^ 2 * J1 := by
    rw [hJ1, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [hhq, hk3]; ring
  have hM : marchaudRHS h τ =
      τ ^ 2 * g3 τ * τ ^ (-(1 / 2 : ℝ)) + (1 / 2) * (τ ^ (-(1 / 2 : ℝ)) * (τ ^ 2 * J1)) := by
    rw [marchaudRHS, marchaud_subst h hτ0, hJx, hhq τ]
  -- integrability of the pieces and the split `J1 = (10/3) q(τ) + J2`
  have hA : IntervalIntegrable (fun x => (g3 τ - x ^ 2 * g3 (τ * x)) * k3 x) volume 0 1 := by
    have h0 := (hIint τ hτ).comp_mul_left (c := τ)
    rw [zero_div, div_self hτ0.ne'] at h0
    have hu : 0 < τ ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos hτ0 _
    refine (h0.const_mul ((τ ^ 2 * τ ^ (-(3 / 2 : ℝ)))⁻¹)).congr_uIoo fun x hx => ?_
    rw [uIoo_of_le zero_le_one] at hx
    simp only [hk3]
    rw [show τ - τ * x = τ * (1 - x) by ring, Real.mul_rpow hτ0.le (by linarith [hx.2]), hhq, hhq]
    field_simp
  have hC : IntervalIntegrable (fun x : ℝ => (1 + x) * (1 - x) ^ (-(1 / 2 : ℝ))) volume 0 1 :=
    intervalIntegrable_one_sub_rpow.continuousOn_mul (by fun_prop)
  have hsplit : ∀ x ∈ uIcc (0 : ℝ) 1, (g3 τ - x ^ 2 * g3 (τ * x)) * k3 x =
      x ^ 2 * (g3 τ - g3 (τ * x)) * k3 x + g3 τ * ((1 + x) * (1 - x) ^ (-(1 / 2 : ℝ))) := by
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    simp only [hk3]
    rcases hx.2.lt_or_eq with hx1 | hx1
    · have hpos : 0 < 1 - x := by linarith
      have e : (1 - x) ^ (-(1 / 2 : ℝ)) = (1 - x) * (1 - x) ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.rpow_one_add' hpos.le (by norm_num)]; norm_num
      rw [e]; ring
    · subst hx1; simp [Real.zero_rpow]
  have hB : IntervalIntegrable (fun x => x ^ 2 * (g3 τ - g3 (τ * x)) * k3 x) volume 0 1 := by
    refine (hA.sub (hC.const_mul (g3 τ))).congr_uIoo fun x hx => ?_
    have hx' : x ∈ uIcc (0 : ℝ) 1 := by
      rw [uIoo_of_le zero_le_one] at hx; rw [uIcc_of_le zero_le_one]; exact ⟨hx.1.le, hx.2.le⟩
    simp only
    rw [hsplit x hx']; ring
  have hJsplit : J1 = (10 / 3) * g3 τ + J2 := by
    rw [hJ1, intervalIntegral.integral_congr hsplit, intervalIntegral.integral_add hB
      (hC.const_mul (g3 τ)), intervalIntegral.integral_const_mul]
    have e10 : ∫ x in (0 : ℝ)..1, (1 + x) * (1 - x) ^ (-(1 / 2 : ℝ)) = 10 / 3 := by
      have e : ∀ x ∈ uIcc (0 : ℝ) 1, (1 + x) * (1 - x) ^ (-(1 / 2 : ℝ)) =
          (1 - x) ^ (-(1 / 2 : ℝ)) + x * (1 - x) ^ (-(1 / 2 : ℝ)) := fun x _ => by ring
      have hxk : IntervalIntegrable (fun x : ℝ => x * (1 - x) ^ (-(1 / 2 : ℝ))) volume 0 1 :=
        intervalIntegrable_one_sub_rpow.continuousOn_mul continuous_id.continuousOn
      rw [intervalIntegral.integral_congr e, intervalIntegral.integral_add
        intervalIntegrable_one_sub_rpow hxk,
        integral_kernel_eq_two, integral_x_kernel]
      norm_num
    rw [e10, hJ2]; ring
  -- the value: `3H″ + τH‴ = ½H″ + τ^{-3/2}I[h]′ = 𝔐₃[q]`
  have e1 : τ * τ ^ (-(5 / 2 : ℝ) - 1) = τ ^ (-(5 / 2 : ℝ)) := by
    conv_lhs => arg 1; rw [← Real.rpow_one τ]
    rw [← Real.rpow_add hτ0]; norm_num
  have e2 : τ ^ (-(5 / 2 : ℝ)) * abelI h τ = kPsi 2 g3 τ := (hPsi2 τ hτ0).symm
  have e3 : τ * τ ^ (-(5 / 2 : ℝ)) * τ ^ 2 * τ ^ (-(1 / 2 : ℝ)) = 1 := by
    rw [← Real.rpow_natCast τ 2]
    conv_lhs => arg 1; arg 1; arg 1; rw [← Real.rpow_one τ]
    rw [← Real.rpow_add hτ0, ← Real.rpow_add hτ0, ← Real.rpow_add hτ0]; norm_num
  have hval : 2 * kPsi 2 g3 τ + (1 * kPsi 2 g3 τ + τ * D) = abelM3 g3 τ := by
    rw [hDdef, hM, abelM3]
    have hJ2' : J2 = ∫ x in (0 : ℝ)..1, x ^ 2 * (g3 τ - g3 (τ * x)) * (1 - x) ^ (-(3 / 2 : ℝ)) :=
      rfl
    rw [← hJ2']
    simp only [kPsi]
    simp only [kPsi] at e2
    linear_combination (-(5 / 2) * abelI h τ) * e1 + (-(5 / 2 : ℝ)) * e2 +
      (g3 τ + J1 / 2) * e3 + (1 / 2) * hJsplit
  -- upgrade `(0,ℓ]` to `[0,ℓ]` at `τ > 0` and identify the iterated derivatives
  have hIocU : Ioc 0 ℓ ∈ 𝓝[U] τ :=
    Filter.mem_of_superset (inter_mem_nhdsWithin U (Ioi_mem_nhds hτ0))
      (fun x hx => ⟨hx.2, hx.1.2⟩)
  have dF2U : HasDerivWithinAt F2 (abelM3 g3 τ) U τ :=
    (dF2.congr_deriv hval).mono_of_mem_nhdsWithin hIocU
  have hd1 : ∀ s ∈ U, iteratedDerivWithin 1 F U s = F1 s := fun s hs => by
    rw [iteratedDerivWithin_one]; exact (dF s hs).derivWithin (hU s hs)
  have hd2 : ∀ s ∈ U, iteratedDerivWithin 2 F U s = F2 s := fun s hs => by
    rw [iteratedDerivWithin_succ, derivWithin_congr (fun y hy => hd1 y hy) (hd1 s hs)]
    exact (dF1 s hs).derivWithin (hU s hs)
  have c3 : HasDerivWithinAt (iteratedDerivWithin 2 F U) (abelM3 g3 τ) U τ :=
    dF2U.congr (fun y hy => hd2 y hy) (hd2 τ hτU)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hd1 τ hτU]; exact dF τ hτU
  · rw [hd2 τ hτU]; exact (dF1 τ hτU).congr (fun y hy => hd1 y hy) (hd1 τ hτU)
  · rw [hq]; exact c3
  · rw [hq, iteratedDerivWithin_succ]; exact c3.derivWithin (hU τ hτU)
  · by_cases hℓ : 0 < ℓ
    · exact abelInverse_contDiffOn_two_of_memY3 hℓ hf
    · have hℓ0 : ℓ ≤ 0 := le_of_not_gt hℓ
      have heq : EqOn (abelInverse ℓ f) (fun _ => f 0) (Icc 0 ℓ) := by
        intro t ht
        have ht0 : t = 0 := le_antisymm (ht.2.trans hℓ0) ht.1
        subst t
        simp [abelInverse]
      exact contDiffOn_const.congr heq
  · intro τ hτ
    exact c3Ab3_marchaud_integrable hα hℓ1 hf hτ

end CriticalCollapse.C3Formula

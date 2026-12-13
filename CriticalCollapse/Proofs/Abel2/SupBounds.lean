module

public import CriticalCollapse.Proofs.Abel.AbelInversion
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import CriticalCollapse.Proofs.Abel2.C1Extend

/-!
# GT-CT-AB2#sup-bounds, clause (i) (Lemma B-1 (i) of)

Source: §3.1 L.112, §3.2 L.135–136.
-/

@[expose] public section

namespace CriticalCollapse.Abel2

open Real Set MeasureTheory intervalIntegral CriticalCollapse.Abel

/-- `∫₀¹ (1−x)^{−1/2} dx = 2 ∫₀¹ k = 2`). -/
lemma integral_kernel_eq_two : ∫ x in (0 : ℝ)..1, (1 - x) ^ (-(1 / 2 : ℝ)) = 2 := by
  have h := intervalIntegral.integral_comp_sub_left
    (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) (a := 0) (b := 1) 1
  simp only [sub_zero, sub_self] at h
  rw [h, integral_rpow (Or.inl (by norm_num))]
  norm_num

/-- Graph node GT-CT-AB2#sup-bounds, clause (i) ( Lemma B-1 (i), L.112): for
`0 < ℓ ≤ 1` and `f ∈ C¹([0,ℓ])`, `F := 𝔄⁻¹f` satisfies `‖F‖_{C⁰} ≤ 3‖f‖_{C¹}`. The `C¹` norm
(max of the sup norms of `f`, `f′`, CT L.95) is encoded by any common bound `M` of `|f|` and
`|f′|` on `[0,ℓ]`. -/
theorem gtCtAb2_supBound_C0 {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) {f : ℝ → ℝ}
    (_hf : ContDiffOn ℝ 1 f (Icc 0 ℓ)) {M : ℝ} (hf0 : ∀ x ∈ Icc 0 ℓ, |f x| ≤ M)
    (hf1 : ∀ x ∈ Icc 0 ℓ, |derivWithin f (Icc 0 ℓ) x| ≤ M) :
    ∀ τ ∈ Icc 0 ℓ, |abelInverse ℓ f τ| ≤ 3 * M := by
  intro τ hτ
  have hM : 0 ≤ M := (abs_nonneg _).trans (hf0 0 ⟨le_rfl, hℓ.le⟩)
  have hI : |∫ x in (0 : ℝ)..1, derivWithin f (Icc 0 ℓ) (τ * x) * (1 - x) ^ (-(1 / 2 : ℝ))|
      ≤ ∫ x in (0 : ℝ)..1, M * (1 - x) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Filter.Eventually.of_forall fun x hx => ?_)
      (intervalIntegrable_one_sub_rpow.const_mul M)
    have hmem : τ * x ∈ Icc 0 ℓ := ⟨mul_nonneg hτ.1 hx.1.le,
      by nlinarith [hτ.1, hτ.2, hx.1, hx.2]⟩
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (rpow_neg_half_nonneg _)]
    exact mul_le_mul_of_nonneg_right (hf1 _ hmem) (rpow_neg_half_nonneg _)
  rw [intervalIntegral.integral_const_mul, integral_kernel_eq_two] at hI
  have hτ1 : τ ≤ 1 := hτ.2.trans hℓ1
  calc |abelInverse ℓ f τ|
      ≤ |f 0| + τ * |∫ x in (0 : ℝ)..1,
          derivWithin f (Icc 0 ℓ) (τ * x) * (1 - x) ^ (-(1 / 2 : ℝ))| := by
        unfold abelInverse
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg hτ.1]
    _ ≤ M + 1 * (M * 2) := by
        gcongr
        exact hf0 0 ⟨le_rfl, hℓ.le⟩
    _ = 3 * M := by ring


/-- `∫₀¹ x (1−x)^{−1/2} dx = 4/3 ∫₀¹ x k = B(2,½) = 4/3`). -/
lemma integral_x_kernel : ∫ x in (0 : ℝ)..1, x * (1 - x) ^ (-(1 / 2 : ℝ)) = 4 / 3 := by
  have h := intervalIntegral.integral_comp_sub_left
    (fun x : ℝ => (1 - x) * x ^ (-(1 / 2 : ℝ))) (a := 0) (b := 1) 1
  simp only [sub_zero, sub_self, sub_sub_cancel] at h
  rw [h]
  have e : ∀ x ∈ uIcc (0 : ℝ) 1, (1 - x) * x ^ (-(1 / 2 : ℝ)) =
      x ^ (-(1 / 2 : ℝ)) - x ^ (1 / 2 : ℝ) := by
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    rcases hx.1.lt_or_eq with hx0 | hx0
    · have : x ^ (1 / 2 : ℝ) = x * x ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_one_add' hx0.le (by norm_num)]; norm_num
      rw [this]; ring
    · subst hx0; simp [Real.zero_rpow]
  rw [intervalIntegral.integral_congr e, intervalIntegral.integral_sub
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)),
    integral_rpow (Or.inl (by norm_num)), integral_rpow (Or.inl (by norm_num))]
  norm_num

/-- Graph node GT-CT-AB2#sup-bounds, clause (ii) ( Lemma B-1 (ii), L.113, proof
L.135–137): for `0 < ℓ ≤ 1` and `f ∈ C²([0,ℓ])`, `F := 𝔄⁻¹f ∈ C¹([0,ℓ])`, with
`F′(τ) = ∫₀¹ f′(τx)k dx + τ∫₀¹ x f″(τx)k dx` (derivatives within `[0,ℓ]`), and
`‖F′‖_{C⁰} ≤ (10/3)‖f‖_{C²}` (the `C²` norm encoded by any common bound `M` of `|f|, |f′|, |f″|`). -/
theorem gtCtAb2_supBound_C1 {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc 0 ℓ)) :
    (∀ τ ∈ Icc 0 ℓ, HasDerivWithinAt (abelInverse ℓ f)
      ((∫ x in (0 : ℝ)..1, derivWithin f (Icc 0 ℓ) (τ * x) * (1 - x) ^ (-(1 / 2 : ℝ))) +
        τ * ∫ x in (0 : ℝ)..1,
          x * derivWithin (derivWithin f (Icc 0 ℓ)) (Icc 0 ℓ) (τ * x) * (1 - x) ^ (-(1 / 2 : ℝ)))
      (Icc 0 ℓ) τ) ∧
    ContDiffOn ℝ 1 (abelInverse ℓ f) (Icc 0 ℓ) ∧
    ∀ M : ℝ, (∀ x ∈ Icc 0 ℓ, |f x| ≤ M) → (∀ x ∈ Icc 0 ℓ, |derivWithin f (Icc 0 ℓ) x| ≤ M) →
      (∀ x ∈ Icc 0 ℓ, |derivWithin (derivWithin f (Icc 0 ℓ)) (Icc 0 ℓ) x| ≤ M) →
      ∀ τ ∈ Icc 0 ℓ, |derivWithin (abelInverse ℓ f) (Icc 0 ℓ) τ| ≤ 10 / 3 * M := by
  have hU : UniqueDiffOn ℝ (Icc 0 ℓ) := uniqueDiffOn_Icc hℓ
  set g := derivWithin f (Icc 0 ℓ) with hgdef
  set h := derivWithin g (Icc 0 ℓ) with hhdef
  have hg1 : ContDiffOn ℝ 1 g (Icc 0 ℓ) := hf.derivWithin hU (by norm_num)
  have hgd : ∀ y ∈ Icc 0 ℓ, HasDerivWithinAt g (h y) (Icc 0 ℓ) y := fun y hy =>
    ((hg1.differentiableOn (by norm_num)) y hy).hasDerivWithinAt
  have hhc : ContinuousOn h (Icc 0 ℓ) := hg1.continuousOn_derivWithin hU le_rfl
  set he : ℝ → ℝ := fun y => h (projIcc 0 ℓ hℓ.le y) with hhe
  have hec : Continuous he :=
    hhc.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      (fun y => (projIcc 0 ℓ hℓ.le y).2)
  have hD : ∀ y, HasDerivAt (c1Extend ℓ g h) (he y) y := hasDerivAt_c1Extend hℓ hgd
  set ge := c1Extend ℓ g h
  have hgec : Continuous ge := continuous_iff_continuousAt.2 fun y => (hD y).continuousAt
  set k : ℝ → ℝ := fun x => (1 - x) ^ (-(1 / 2 : ℝ)) with hk
  set G1 : ℝ → ℝ := fun τ => ∫ x in (0 : ℝ)..1, ge (τ * x) * k x
  set G2 : ℝ → ℝ := fun τ => ∫ x in (0 : ℝ)..1, x * he (τ * x) * k x
  have hG1 : ∀ τ, HasDerivAt G1 (G2 τ) τ := fun τ => hasDerivAt_kernelIntegral hD hec τ
  set Fe : ℝ → ℝ := fun τ => f 0 + τ * G1 τ
  have hFe : ∀ τ, HasDerivAt Fe (G1 τ + τ * G2 τ) τ := fun τ => by
    refine (((hasDerivAt_id τ).mul (hG1 τ)).const_add (f 0)).congr_deriv ?_
    simp
  -- agreement on `[0,ℓ]`
  have hmem : ∀ τ ∈ Icc 0 ℓ, ∀ x ∈ uIcc (0 : ℝ) 1, τ * x ∈ Icc 0 ℓ := by
    intro τ hτ x hx
    rw [uIcc_of_le zero_le_one] at hx
    exact ⟨mul_nonneg hτ.1 hx.1, by nlinarith [hτ.1, hτ.2, hx.1, hx.2]⟩
  have eG1 : ∀ τ ∈ Icc 0 ℓ, G1 τ = ∫ x in (0 : ℝ)..1, g (τ * x) * k x := fun τ hτ =>
    intervalIntegral.integral_congr fun x hx => by
      simp only [ge, c1Extend_eq (hmem τ hτ x hx)]
  have eG2 : ∀ τ ∈ Icc 0 ℓ, G2 τ = ∫ x in (0 : ℝ)..1, x * h (τ * x) * k x := fun τ hτ =>
    intervalIntegral.integral_congr fun x hx => by
      simp only [hhe, projIcc_of_mem hℓ.le (hmem τ hτ x hx)]
  have eF : ∀ τ ∈ Icc 0 ℓ, abelInverse ℓ f τ = Fe τ := fun τ hτ => by
    show _ = f 0 + τ * G1 τ
    rw [eG1 τ hτ]; rfl
  have hder : ∀ τ ∈ Icc 0 ℓ, HasDerivWithinAt (abelInverse ℓ f) (G1 τ + τ * G2 τ) (Icc 0 ℓ) τ :=
    fun τ hτ => (hFe τ).hasDerivWithinAt.congr (fun y hy => eF y hy) (eF τ hτ)
  refine ⟨fun τ hτ => ?_, ?_, ?_⟩
  · rw [← eG1 τ hτ, ← eG2 τ hτ]; exact hder τ hτ
  · -- `Fe` is `C¹` on `ℝ`
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hhc
    have hBe : ∀ y, ‖he y‖ ≤ B := fun y => hB _ (projIcc 0 ℓ hℓ.le y).2
    have hkm : AEStronglyMeasurable k volume :=
      ((measurable_const.sub measurable_id).pow_const _).aestronglyMeasurable
    have hG2c : Continuous G2 := by
      refine intervalIntegral.continuous_of_dominated_interval
        (bound := fun x => B * k x) (fun τ => ?_) (fun τ => ?_)
        (intervalIntegrable_one_sub_rpow.const_mul B) ?_
      · exact ((continuous_id.mul (hec.comp (continuous_const.mul continuous_id))).aestronglyMeasurable.mul
          hkm).restrict
      · refine Filter.Eventually.of_forall fun x hx => ?_
        rw [uIoc_of_le zero_le_one] at hx
        have hkn : 0 ≤ k x := rpow_neg_half_nonneg _
        rw [norm_mul, norm_mul, Real.norm_eq_abs x, abs_of_pos hx.1, Real.norm_eq_abs (k x),
          abs_of_nonneg hkn]
        have hb : x * ‖he (τ * x)‖ ≤ B := by nlinarith [norm_nonneg (he (τ * x)), hBe (τ * x), hx.2]
        exact mul_le_mul_of_nonneg_right hb hkn
      · exact Filter.Eventually.of_forall fun x _ =>
          (continuous_const.mul (hec.comp (continuous_id.mul continuous_const))).mul continuous_const
    have hG1c : Continuous G1 := continuous_iff_continuousAt.2 fun τ => (hG1 τ).continuousAt
    have hFe1 : ContDiff ℝ 1 Fe := by
      rw [contDiff_one_iff_deriv]
      refine ⟨fun τ => (hFe τ).differentiableAt, ?_⟩
      have : deriv Fe = fun τ => G1 τ + τ * G2 τ := funext fun τ => (hFe τ).deriv
      rw [this]
      exact hG1c.add (continuous_id.mul hG2c)
    exact hFe1.contDiffOn.congr (fun y hy => eF y hy)
  · intro M hf0 hf1 hf2 τ hτ
    have hM : 0 ≤ M := (abs_nonneg _).trans (hf0 0 ⟨le_rfl, hℓ.le⟩)
    rw [(hder τ hτ).derivWithin (hU τ hτ), eG1 τ hτ, eG2 τ hτ]
    have hkn : ∀ x, 0 ≤ k x := fun x => rpow_neg_half_nonneg _
    have hI1 : |∫ x in (0 : ℝ)..1, g (τ * x) * k x| ≤ ∫ x in (0 : ℝ)..1, M * k x := by
      rw [← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
        (Filter.Eventually.of_forall fun x hx => ?_) (intervalIntegrable_one_sub_rpow.const_mul M)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hkn x)]
      have hxm : x ∈ uIcc (0 : ℝ) 1 := by
        rw [uIcc_of_le zero_le_one]; exact Ioc_subset_Icc_self hx
      exact mul_le_mul_of_nonneg_right (hf1 _ (hmem τ hτ x hxm)) (hkn x)
    have hI2 : |∫ x in (0 : ℝ)..1, x * h (τ * x) * k x| ≤ ∫ x in (0 : ℝ)..1, M * (x * k x) := by
      rw [← Real.norm_eq_abs]
      have hint : IntervalIntegrable (fun x => x * k x) volume 0 1 :=
        intervalIntegrable_one_sub_rpow.continuousOn_mul continuous_id.continuousOn
      refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
        (Filter.Eventually.of_forall fun x hx => ?_) (hint.const_mul M)
      have hx' : x ∈ Ioc (0 : ℝ) 1 := hx
      have hxm : x ∈ uIcc (0 : ℝ) 1 := by
        rw [uIcc_of_le zero_le_one]; exact Ioc_subset_Icc_self hx'
      rw [norm_mul, norm_mul, Real.norm_eq_abs x, abs_of_pos hx'.1, Real.norm_eq_abs (k x),
        abs_of_nonneg (hkn x), Real.norm_eq_abs]
      have := hf2 _ (hmem τ hτ x hxm)
      have hxk : 0 ≤ x * k x := mul_nonneg hx'.1.le (hkn x)
      nlinarith
    rw [intervalIntegral.integral_const_mul, integral_kernel_eq_two] at hI1
    rw [intervalIntegral.integral_const_mul, integral_x_kernel] at hI2
    have hτ1 : τ ≤ 1 := hτ.2.trans hℓ1
    calc |(∫ x in (0 : ℝ)..1, g (τ * x) * k x) + τ * ∫ x in (0 : ℝ)..1, x * h (τ * x) * k x|
        ≤ |∫ x in (0 : ℝ)..1, g (τ * x) * k x| + τ * |∫ x in (0 : ℝ)..1, x * h (τ * x) * k x| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_of_nonneg hτ.1]
      _ ≤ M * 2 + 1 * (M * (4 / 3)) := by gcongr
      _ = 10 / 3 * M := by ring


/-- Graph node GT-CT-AB2#sup-bounds ( Lemma B-1 (i)–(ii), L.112–113; proof
L.135–137): for `0 < ℓ ≤ 1` and `F := 𝔄⁻¹f`: (i) if `f ∈ C¹([0,ℓ])`, `‖F‖_{C⁰} ≤ 3‖f‖_{C¹}`;
(ii) if `f ∈ C²([0,ℓ])`, `F ∈ C¹([0,ℓ])`, `F′(τ) = ∫₀¹ f′(τx)k dx + τ∫₀¹ x f″(τx)k dx`, and
`‖F′‖_{C⁰} ≤ (10/3)‖f‖_{C²}`. Norms are encoded by common bounds `M` of the derivatives. -/
theorem gtCtAb2_supBounds {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) (f : ℝ → ℝ) :
    (ContDiffOn ℝ 1 f (Icc 0 ℓ) → ∀ M : ℝ, (∀ x ∈ Icc 0 ℓ, |f x| ≤ M) →
      (∀ x ∈ Icc 0 ℓ, |derivWithin f (Icc 0 ℓ) x| ≤ M) →
      ∀ τ ∈ Icc 0 ℓ, |abelInverse ℓ f τ| ≤ 3 * M) ∧
    (ContDiffOn ℝ 2 f (Icc 0 ℓ) →
      (∀ τ ∈ Icc 0 ℓ, HasDerivWithinAt (abelInverse ℓ f)
        ((∫ x in (0 : ℝ)..1, derivWithin f (Icc 0 ℓ) (τ * x) * (1 - x) ^ (-(1 / 2 : ℝ))) +
          τ * ∫ x in (0 : ℝ)..1,
            x * derivWithin (derivWithin f (Icc 0 ℓ)) (Icc 0 ℓ) (τ * x) * (1 - x) ^ (-(1 / 2 : ℝ)))
        (Icc 0 ℓ) τ) ∧
      ContDiffOn ℝ 1 (abelInverse ℓ f) (Icc 0 ℓ) ∧
      ∀ M : ℝ, (∀ x ∈ Icc 0 ℓ, |f x| ≤ M) → (∀ x ∈ Icc 0 ℓ, |derivWithin f (Icc 0 ℓ) x| ≤ M) →
        (∀ x ∈ Icc 0 ℓ, |derivWithin (derivWithin f (Icc 0 ℓ)) (Icc 0 ℓ) x| ≤ M) →
        ∀ τ ∈ Icc 0 ℓ, |derivWithin (abelInverse ℓ f) (Icc 0 ℓ) τ| ≤ 10 / 3 * M) :=
  ⟨fun hf _ hf0 hf1 => gtCtAb2_supBound_C0 hℓ hℓ1 hf hf0 hf1,
    fun hf => gtCtAb2_supBound_C1 hℓ hℓ1 hf⟩

end CriticalCollapse.Abel2

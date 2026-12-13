module

public import CriticalCollapse.Proofs.GAb1.Primitive

@[expose] public section

namespace CriticalCollapse.GAb1

open Real Set MeasureTheory intervalIntegral Filter Topology YClass
  Abel Abel2 Centre Flat Ab3H Ab3Full

/-- The exact vertex constant C_a1 in. -/
noncomputable def ctxAb1Ca (α : ℝ) : ℝ :=
  2 * yc1 α + (2 : ℝ) ^ (-1 - (α - 1/2)) / (α - 1/2) + yc2 α / 2

/-- The exact Hölder constant C_M1 in. -/
noncomputable def ctxAb1CM (α : ℝ) : ℝ :=
  max ((2 : ℝ) ^ (1 + (α - 1/2)) * ctxAb1Ca α)
    (2 * yc2 α + 1 / (α - 1/2) + 2)

/-- The exact sum-norm constant C_A1 in. -/
noncomputable def ctxAb1CA (α : ℝ) : ℝ := 4 + ctxAb1Ca α + ctxAb1CM α

/-- Graph node CTX-AB1: the far portion of the
singular kernel has integral at most one. -/
lemma ctxAb1_far_kernel :
    (∫ x in (0 : ℝ)..(1/2), (1-x) ^ (-(3/2 : ℝ))) ≤ 1 := by
  have h := intervalIntegral.integral_comp_sub_left
    (fun u : ℝ => u ^ (-(3/2 : ℝ))) (a := 0) (b := 1/2) 1
  rw [h]
  norm_num only [sub_zero, show (1 : ℝ) - 1/2 = 1/2 by norm_num]
  rw [integral_rpow (Or.inr ⟨by norm_num, (by norm_num : (0 : ℝ) ∉ uIcc (1/2) 1)⟩)]
  norm_num
  have hp : ((1/2 : ℝ) ^ (-(1/2 : ℝ))) ^ (2 : ℕ) = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hn : 0 ≤ (1/2 : ℝ) ^ (-(1/2 : ℝ)) := Real.rpow_nonneg (by norm_num) _
  nlinarith

/-- Graph node CTX-AB1: the exact
source vertex estimate for the weighted Marchaud expression. -/
theorem ctxAb1_M1_vertex {α ℓ : ℝ} (hα : 1/2 < α ∧ α < 1) (hℓ : 0 < ℓ)
    {f : ℝ → ℝ} (hf : MemY1 α ℓ f) {τ : ℝ} (hτ : τ ∈ Icc 0 ℓ) :
    |abelM1 (derivWithin f (Icc 0 ℓ)) τ - 2 * derivWithin f (Icc 0 ℓ) 0| ≤
      ctxAb1Ca α * y1Semi α ℓ f * τ ^ (α-1/2) := by
  let q := derivWithin f (Icc 0 ℓ)
  let S := y1Semi α ℓ f
  let β := α - 1/2
  have hβ : 0 < β := by dsimp [β]; linarith [hα.1]
  have hS : 0 ≤ S := wSemi_nonneg
  have hc1 : 0 ≤ yc1 α := yc1_nonneg hα.1
  have hc2 : 0 ≤ yc2 α := zero_le_one.trans one_le_yc2
  rcases hτ.1.eq_or_lt with h0 | hτ0
  · subst τ
    rw [gtCtAb3_M1_zero]
    simp only [sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg (by unfold ctxAb1Ca; positivity) hS)
      (Real.rpow_nonneg le_rfl _)
  have hτβ : 0 ≤ τ ^ β := Real.rpow_nonneg hτ0.le _
  have hqc : ContinuousOn q (Icc 0 ℓ) :=
    hf.1.continuousOn_derivWithin (uniqueDiffOn_Icc hℓ) le_rfl
  have hmem : ∀ x ∈ uIcc (0 : ℝ) 1, τ*x ∈ Icc 0 ℓ := by
    intro x hx
    exact mul_mem hτ (by rwa [uIcc_of_le zero_le_one] at hx)
  have hqτx : ContinuousOn (fun x => q (τ*x)) (uIcc (0 : ℝ) 1) :=
    hqc.comp (by fun_prop) (fun x hx => hmem x hx)
  have hY1 : ∀ y ∈ Icc 0 ℓ, |q y-q 0| ≤ yc1 α * S * y ^ β :=
    fun _ hy => ctxAb1_q_vertex hα hℓ hf hy
  have hY2 : ∀ x ∈ Icc 0 ℓ, ∀ y ∈ Icc 0 ℓ,
      |q x-q y| ≤ yc2 α * S * |x-y| ^ β :=
    fun _ hx _ hy => ctxAb1_q_holder hα hℓ hf hx hy
  have hk := intervalIntegrable_one_sub_rpow
  have hGi : IntervalIntegrable (fun x => q (τ*x) * (1-x) ^ (-(1/2 : ℝ))) volume 0 1 :=
    hk.continuousOn_mul hqτx
  let T := ∫ x in (0 : ℝ)..1, q (τ*x) * (1-x) ^ (-(1/2 : ℝ))
  have hT : T - 2 * q 0 =
      ∫ x in (0 : ℝ)..1, (q (τ*x)-q 0) * (1-x) ^ (-(1/2 : ℝ)) := by
    have he : (∫ x in (0 : ℝ)..1, (q (τ*x)-q 0) * (1-x) ^ (-(1/2 : ℝ))) =
        T - q 0 * ∫ x in (0 : ℝ)..1, (1-x) ^ (-(1/2 : ℝ)) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hGi (hk.const_mul _)]
      apply intervalIntegral.integral_congr; intro x _; ring
    rw [he, integral_kernel_eq_two]; ring
  have hTb : |T - 2*q 0| ≤ 2 * (yc1 α * S * τ ^ β) := by
    rw [hT]
    have hb := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) zero_le_one
      (f := fun x => (q (τ*x)-q 0) * (1-x) ^ (-(1/2 : ℝ)))
      (g := fun x => (yc1 α * S * τ ^ β) * (1-x) ^ (-(1/2 : ℝ)))
      (Eventually.of_forall fun x hx => by
        have hx' : x ∈ uIcc (0 : ℝ) 1 := by
          rw [uIcc_of_le zero_le_one]; exact ⟨hx.1.le, hx.2⟩
        have hm := hmem x hx'
        have hp : (τ*x) ^ β ≤ τ ^ β :=
          Real.rpow_le_rpow hm.1 (by nlinarith [hx.1, hx.2]) hβ.le
        have hq := (hY1 _ hm).trans (mul_le_mul_of_nonneg_left hp (mul_nonneg hc1 hS))
        have hk0 := Real.rpow_nonneg (by linarith [hx.2] : 0 ≤ 1-x) (-(1/2 : ℝ))
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hk0]
        exact mul_le_mul_of_nonneg_right hq hk0)
      (hk.const_mul _)
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, integral_kernel_eq_two] at hb
    linarith
  let K : ℝ → ℝ := fun x => (q τ-q (τ*x)) * (1-x) ^ (-(3/2 : ℝ))
  have hKb_pt : ∀ x ∈ Ioc (1/2 : ℝ) 1,
      ‖K x‖ ≤ S * τ ^ β * (1-x) ^ (β-1) := by
    intro x hx
    have hx' : x ∈ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le zero_le_one]; exact ⟨by linarith [hx.1], hx.2⟩
    have hm := hmem x hx'
    rcases hx.2.lt_or_eq with hx1 | hx1
    · have hpos : 0 < 1-x := by linarith
      have hd : |τ-τ*x| = τ*(1-x) := by
        rw [show τ-τ*x = τ*(1-x) by ring, abs_of_pos (mul_pos hτ0 hpos)]
      have hw := le_wSemi (m := 1) hf.2 hτ0 hτ.2 hm.1 hm.2
        (by rw [hd]; exact mul_pos hτ0 hpos) (by rw [hd]; nlinarith [hx.1])
      rw [hd, iteratedDerivWithin_one] at hw
      change τ ^ (1/2 : ℝ) * |q τ-q (τ*x)| ≤ S * (τ*(1-x)) ^ α at hw
      have hτh := Real.rpow_pos_of_pos hτ0 (1/2 : ℝ)
      have hq : |q τ-q (τ*x)| ≤ S * τ ^ β * (1-x) ^ α := by
        rw [Real.mul_rpow hτ0.le hpos.le] at hw
        have he : τ ^ α = τ ^ (1/2 : ℝ) * τ ^ β := by
          rw [← Real.rpow_add hτ0]; congr 1; dsimp [β]; ring
        rw [he] at hw
        exact le_of_mul_le_mul_left (by nlinarith [hw]) hτh
      have hp : (1-x) ^ α * (1-x) ^ (-(3/2 : ℝ)) = (1-x) ^ (β-1) := by
        rw [← Real.rpow_add hpos]; congr 1; dsimp [β]; ring
      have hk0 := Real.rpow_nonneg hpos.le (-(3/2 : ℝ))
      dsimp only [K]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hk0]
      calc _ ≤ (S * τ ^ β * (1-x) ^ α) * (1-x) ^ (-(3/2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hq hk0
        _ = S * τ ^ β * (1-x) ^ (β-1) := by rw [mul_assoc, hp]
    · subst x
      simp only [K, mul_one, sub_self, zero_mul, norm_zero]
      exact mul_nonneg (mul_nonneg hS hτβ) (Real.rpow_nonneg le_rfl _)
  have hKa_pt : ∀ x ∈ Ioc (0 : ℝ) (1/2),
      ‖K x‖ ≤ (yc2 α * S * τ ^ β) * (1-x) ^ (-(3/2 : ℝ)) := by
    intro x hx
    have hx' : x ∈ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le zero_le_one]; exact ⟨hx.1.le, by linarith [hx.2]⟩
    have hv := hY2 τ hτ (τ*x) (hmem x hx')
    have hd : |τ-τ*x| ≤ τ := by
      rw [show τ-τ*x = τ*(1-x) by ring, abs_of_nonneg (by nlinarith [hx.2])]
      nlinarith [hx.1]
    have hp := Real.rpow_le_rpow (abs_nonneg (τ-τ*x)) hd hβ.le
    have hq := hv.trans (mul_le_mul_of_nonneg_left hp (mul_nonneg hc2 hS))
    have hk0 := Real.rpow_nonneg (by linarith [hx.2] : 0 ≤ 1-x) (-(3/2 : ℝ))
    dsimp only [K]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hk0]
    exact mul_le_mul_of_nonneg_right hq hk0
  have hKbi : IntervalIntegrable K volume (1/2) 1 := by
    have hc : ContinuousOn (fun x => q τ-q (τ*x)) (uIcc (1/2 : ℝ) 1) := by
      refine continuousOn_const.sub (hqτx.mono ?_)
      rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
      exact Icc_subset_Icc (by norm_num) le_rfl
    refine ((intervalIntegrable_half_one_sub_rpow hβ).const_mul (S * τ ^ β)).mono_fun ?_ ?_
    · exact ((hc.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc).mul
        ((measurable_const.sub measurable_id).pow_const _).aestronglyMeasurable
    · rw [EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
      refine Eventually.of_forall fun x hx => ?_
      rw [uIoc_of_le (by norm_num)] at hx
      have ht := hKb_pt x hx
      have hn : 0 ≤ S * τ ^ β * (1-x) ^ (β-1) :=
        mul_nonneg (mul_nonneg hS hτβ) (Real.rpow_nonneg (by linarith [hx.2]) _)
      simpa only [Real.norm_eq_abs, abs_of_nonneg hn] using ht
  have hKcont : ContinuousOn K (uIcc (0 : ℝ) (1/2)) := by
    rw [uIcc_of_le (by norm_num)]
    refine (continuousOn_const.sub (hqτx.mono ?_)).mul ?_
    · rw [uIcc_of_le zero_le_one]; exact Icc_subset_Icc le_rfl (by norm_num)
    · exact ContinuousOn.rpow_const (by fun_prop) (fun x hx => Or.inl (by linarith [hx.2]))
  have hKai : IntervalIntegrable K volume 0 (1/2) := hKcont.intervalIntegrable
  have hKsplit := (intervalIntegral.integral_add_adjacent_intervals hKai hKbi).symm
  have hKa : |∫ x in (0 : ℝ)..(1/2), K x| ≤ yc2 α * S * τ ^ β := by
    have hk3 : IntervalIntegrable (fun x : ℝ => (1-x) ^ (-(3/2 : ℝ))) volume 0 (1/2) := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le (by norm_num)]
      exact ContinuousOn.rpow_const (by fun_prop) (fun x hx => Or.inl (by linarith [hx.2]))
    have hb := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (by norm_num)
      (f := K) (g := fun x => (yc2 α * S * τ ^ β) * (1-x) ^ (-(3/2 : ℝ)))
      (Eventually.of_forall fun x hx => hKa_pt x hx) (hk3.const_mul _)
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul] at hb
    exact hb.trans (by simpa using mul_le_mul_of_nonneg_left ctxAb1_far_kernel (by positivity : 0 ≤ yc2 α * S * τ ^ β))
  have hKb : |∫ x in (1/2 : ℝ)..1, K x| ≤ S * τ ^ β * ((2 : ℝ) ^ (-β) / β) := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (by norm_num)
      (f := K) (g := fun x => S * τ ^ β * (1-x) ^ (β-1))
      (Eventually.of_forall fun x hx => hKb_pt x hx)
      ((intervalIntegrable_half_one_sub_rpow hβ).const_mul _)
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, integral_half_one_sub_rpow hβ] at hb
    exact hb
  have hM : abelM1 q τ - 2*q 0 = (q τ-q 0) + (1/2)*(T-2*q 0) +
      (1/2)*((∫ x in (0 : ℝ)..(1/2), K x) + ∫ x in (1/2 : ℝ)..1, K x) := by
    rw [← hKsplit]
    dsimp only [abelM1, T, K]; ring
  have hq0 := hY1 τ hτ
  have hpβ : (2 : ℝ) ^ (-1-β) = (1/2)*(2 : ℝ) ^ (-β) := by
    rw [show -1-β = -1 + -β by ring, Real.rpow_add (by norm_num)]; norm_num
  have hC : ctxAb1Ca α * S * τ ^ β =
      2*(yc1 α * S * τ ^ β) + (1/2)*(S * τ ^ β * ((2 : ℝ) ^ (-β) / β)) +
        (1/2)*(yc2 α * S * τ ^ β) := by
    unfold ctxAb1Ca
    change (2 * yc1 α + (2 : ℝ) ^ (-1-β) / β + yc2 α / 2) * S * τ ^ β = _
    rw [hpβ]; ring
  change |abelM1 q τ - 2*q 0| ≤ ctxAb1Ca α * S * τ ^ β
  rw [hM, hC]
  have ht1 := abs_add_le ((q τ-q 0) + (1/2)*(T-2*q 0))
    ((1/2)*((∫ x in (0 : ℝ)..(1/2), K x) + ∫ x in (1/2 : ℝ)..1, K x))
  have ht2 := abs_add_le (q τ-q 0) ((1/2)*(T-2*q 0))
  have ht3 := abs_add_le (∫ x in (0 : ℝ)..(1/2), K x) (∫ x in (1/2 : ℝ)..1, K x)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1/2)] at ht1 ht2
  linarith

end CriticalCollapse.GAb1

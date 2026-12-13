module

public import CriticalCollapse.Proofs.Flat.GTCTAB2

/-!
# GT-CT-AB2, step 5: the vertex estimate `|𝔐[f″](τ) − (8/3)f″(0)| ≤ C_a[f]_𝒴 τ^β`

Source: L.415–419 (constants) and L.436–439 (step 5).
-/

@[expose] public section

namespace CriticalCollapse.Flat

open Real Set MeasureTheory intervalIntegral YClass CriticalCollapse.Abel CriticalCollapse.Abel2

/-- The vertex constant `C_a := (8/3)c₁ + 2^{−1−β}/β + c₂/4`, `β = α − 1/2`
. -/
noncomputable def gtCtAb2Ca (α : ℝ) : ℝ :=
  (8 / 3) * yc1 α + (2 : ℝ) ^ (-1 - (α - 1 / 2)) / (α - 1 / 2) + yc2 α / 4

/-- `∫_{1/2}^1 (1−x)^{β−1} dx = 2^{−β}/β` for `β > 0`. -/
lemma integral_half_one_sub_rpow {β : ℝ} (hβ : 0 < β) :
    ∫ x in (1 / 2 : ℝ)..1, (1 - x) ^ (β - 1) = (2 : ℝ) ^ (-β) / β := by
  have h := intervalIntegral.integral_comp_sub_left
    (fun u : ℝ => u ^ (β - 1)) (a := 1 / 2) (b := 1) 1
  rw [h, show (1 : ℝ) - 1 = 0 by ring, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring,
    integral_rpow (Or.inl (by linarith))]
  rw [show β - 1 + 1 = β by ring, Real.zero_rpow hβ.ne', sub_zero, Real.rpow_neg (by norm_num),
    Real.div_rpow (by norm_num) (by norm_num), Real.one_rpow, one_div]

lemma intervalIntegrable_half_one_sub_rpow {β : ℝ} (hβ : 0 < β) :
    IntervalIntegrable (fun x : ℝ => (1 - x) ^ (β - 1)) volume (1 / 2) 1 := by
  have h : IntervalIntegrable (fun u : ℝ => u ^ (β - 1)) volume (1 - 1) (1 - 1 / 2) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have := (h.comp_sub_left 1).symm
  simpa using this

/-- `(1−x)^{−3/2} ≤ 3` on `[0,1/2]`. -/
lemma one_sub_rpow_neg_three_halves_le {x : ℝ} (hx : x ≤ 1 / 2) :
    (1 - x) ^ (-(3 / 2 : ℝ)) ≤ 3 := by
  have h1 : (1 - x) ^ (-(3 / 2 : ℝ)) ≤ (1 / 2 : ℝ) ^ (-(3 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith) (by norm_num)
  have h2 : ((1 / 2 : ℝ) ^ (-(3 / 2 : ℝ))) ^ (2 : ℕ) = 8 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h3 : 0 ≤ (1 / 2 : ℝ) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (by norm_num) _
  nlinarith

/-- Graph node GT-CT-AB2, step 5: for `f ∈ 𝒴_α([0,ℓ])`,
`α ∈ (1/2,1)`, and `τ ∈ [0,ℓ]`, `|𝔐[f″](τ) − (8/3)f″(0)| ≤ C_a[f]_𝒴 τ^β`. -/
theorem gtCtAb2_vertexBound {α ℓ : ℝ} (hα : 1 / 2 < α ∧ α < 1) (hℓ : 0 < ℓ) {f : ℝ → ℝ}
    (hf : MemY α ℓ f) {τ : ℝ} (hτ : τ ∈ Icc 0 ℓ) :
    |gtCtAb2M (iteratedDerivWithin 2 f (Icc 0 ℓ)) τ -
        (8 / 3) * iteratedDerivWithin 2 f (Icc 0 ℓ) 0| ≤
      gtCtAb2Ca α * ySemi α ℓ f * τ ^ (α - 1 / 2) := by
  set q := iteratedDerivWithin 2 f (Icc 0 ℓ) with hqdef
  set S := ySemi α ℓ f
  set β := α - 1 / 2 with hβdef
  have hβ : 0 < β := by rw [hβdef]; linarith [hα.1]
  have hS : 0 ≤ S := ySemi_nonneg
  have hc1 : 0 ≤ yc1 α := yc1_nonneg hα.1
  have hc2 : 0 ≤ yc2 α := zero_le_one.trans one_le_yc2
  have hCa0 : 0 ≤ gtCtAb2Ca α := by unfold gtCtAb2Ca; positivity
  rcases hτ.1.eq_or_lt with h0 | hτ0
  · subst h0
    simp [gtCtAb2M, Real.zero_rpow hβ.ne']
  have hτβ : 0 ≤ τ ^ β := Real.rpow_nonneg hτ0.le _
  have hU : UniqueDiffOn ℝ (Icc 0 ℓ) := uniqueDiffOn_Icc hℓ
  have hqc : ContinuousOn q (Icc 0 ℓ) := by
    have h2 := hf.1.continuousOn_iteratedDerivWithin (m := 2) le_rfl hU
    simpa [hqdef] using h2
  have hmem : ∀ x ∈ uIcc (0 : ℝ) 1, τ * x ∈ Icc 0 ℓ := by
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    exact ⟨mul_nonneg hτ.1 hx.1, by nlinarith [hτ.1, hτ.2, hx.1, hx.2]⟩
  have hqτx : ContinuousOn (fun x => q (τ * x)) (uIcc (0 : ℝ) 1) :=
    hqc.comp (by fun_prop) (fun x hx => hmem x hx)
  -- vertex bound and Hölder bound of `q` (GT-CT-Y1)
  have hY1 : ∀ y ∈ Icc 0 ℓ, |q y - q 0| ≤ yc1 α * S * y ^ β := fun y hy =>
    gtCtY1_vertexBound hα hf hy
  have hY2 : ∀ x ∈ Icc 0 ℓ, ∀ y ∈ Icc 0 ℓ, |q x - q y| ≤ yc2 α * S * |x - y| ^ β :=
    fun x hx y hy => gtCtY1_holder hα hf hx hy
  have hτI : τ ∈ Icc 0 ℓ := hτ
  -- integrability
  have hk : IntervalIntegrable (fun x : ℝ => (1 - x) ^ (-(1 / 2 : ℝ))) volume 0 1 :=
    intervalIntegrable_one_sub_rpow
  have hxk : IntervalIntegrable (fun x : ℝ => x * (1 - x) ^ (-(1 / 2 : ℝ))) volume 0 1 :=
    hk.continuousOn_mul (by fun_prop)
  have hG2i : IntervalIntegrable (fun x => x * q (τ * x) * (1 - x) ^ (-(1 / 2 : ℝ))) volume 0 1 :=
    hk.continuousOn_mul (f := fun x => (1 - x) ^ (-(1 / 2 : ℝ))) (g := fun x => x * q (τ * x))
      (continuousOn_id.mul hqτx)
  -- second term: `∫ x q(τx) k − (4/3) q 0 = ∫ x (q(τx) − q 0) k`
  set T2 : ℝ := ∫ x in (0 : ℝ)..1, x * q (τ * x) * (1 - x) ^ (-(1 / 2 : ℝ))
  have hT2 : T2 - (4 / 3) * q 0 =
      ∫ x in (0 : ℝ)..1, x * (q (τ * x) - q 0) * (1 - x) ^ (-(1 / 2 : ℝ)) := by
    have e : (∫ x in (0 : ℝ)..1, x * (q (τ * x) - q 0) * (1 - x) ^ (-(1 / 2 : ℝ))) =
        T2 - q 0 * ∫ x in (0 : ℝ)..1, x * (1 - x) ^ (-(1 / 2 : ℝ)) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hG2i
        (hxk.const_mul _)]
      refine intervalIntegral.integral_congr fun x _ => ?_
      ring
    rw [e, integral_x_kernel]; ring
  have hT2b : |T2 - (4 / 3) * q 0| ≤ (4 / 3) * (yc1 α * S * τ ^ β) := by
    rw [hT2]
    have hb := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) zero_le_one
      (f := fun x => x * (q (τ * x) - q 0) * (1 - x) ^ (-(1 / 2 : ℝ)))
      (g := fun x => (yc1 α * S * τ ^ β) * (x * (1 - x) ^ (-(1 / 2 : ℝ))))
      (Filter.Eventually.of_forall fun x hx => by
        have hx' : x ∈ uIcc (0 : ℝ) 1 := by
          rw [uIcc_of_le zero_le_one]; exact ⟨hx.1.le, hx.2⟩
        have hxI := hmem x hx'
        have hv := hY1 (τ * x) hxI
        have hpow : (τ * x) ^ β ≤ τ ^ β :=
          Real.rpow_le_rpow hxI.1 (by nlinarith [hx.1, hx.2]) hβ.le
        have hk0 : 0 ≤ (1 - x) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith [hx.2]) _
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hx.1.le, abs_of_nonneg hk0]
        have : |q (τ * x) - q 0| ≤ yc1 α * S * τ ^ β :=
          hv.trans (mul_le_mul_of_nonneg_left hpow (mul_nonneg hc1 hS))
        calc x * |q (τ * x) - q 0| * (1 - x) ^ (-(1 / 2 : ℝ))
            ≤ x * (yc1 α * S * τ ^ β) * (1 - x) ^ (-(1 / 2 : ℝ)) := by
              gcongr; exact hx.1.le
          _ = _ := by ring)
      (hxk.const_mul _)
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, integral_x_kernel] at hb
    linarith
  -- third term, split at `x = 1/2`
  set K1f : ℝ → ℝ := fun x => x * (q τ - q (τ * x)) * (1 - x) ^ (-(3 / 2 : ℝ)) with hK1f
  -- bound on `[1/2,1]`
  have hKb_pt : ∀ x ∈ Ioc (1 / 2 : ℝ) 1, ‖K1f x‖ ≤ S * τ ^ β * (1 - x) ^ (β - 1) := by
    intro x hx
    have hx' : x ∈ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le zero_le_one]; exact ⟨by linarith [hx.1], hx.2⟩
    have hxI := hmem x hx'
    rcases hx.2.lt_or_eq with hx1 | hx1
    · have hpos : 0 < 1 - x := by linarith
      have hd : |τ - τ * x| = τ * (1 - x) := by
        rw [show τ - τ * x = τ * (1 - x) by ring, abs_of_pos (mul_pos hτ0 hpos)]
      have hw := le_wSemi (m := 2) (α := α) (ℓ := ℓ) (f := f) hf.2 hτ0 hτ.2 hxI.1 hxI.2
        (by rw [hd]; exact mul_pos hτ0 hpos) (by rw [hd]; nlinarith [hx.1])
      rw [hd] at hw
      change τ ^ (1 / 2 : ℝ) * |q τ - q (τ * x)| ≤ S * (τ * (1 - x)) ^ α at hw
      have hτh : 0 < τ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hτ0 _
      have hq : |q τ - q (τ * x)| ≤ S * τ ^ β * (1 - x) ^ α := by
        rw [Real.mul_rpow hτ0.le hpos.le] at hw
        have e : τ ^ α = τ ^ (1 / 2 : ℝ) * τ ^ β := by
          rw [← Real.rpow_add hτ0]; congr 1; rw [hβdef]; ring
        rw [e] at hw
        have : τ ^ (1 / 2 : ℝ) * |q τ - q (τ * x)| ≤
            τ ^ (1 / 2 : ℝ) * (S * τ ^ β * (1 - x) ^ α) := by linarith
        exact le_of_mul_le_mul_left this hτh
      have hcomb : (1 - x) ^ α * (1 - x) ^ (-(3 / 2 : ℝ)) = (1 - x) ^ (β - 1) := by
        rw [← Real.rpow_add hpos]; congr 1; rw [hβdef]; ring
      have hk0 : 0 ≤ (1 - x) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg hpos.le _
      have hx0 : 0 ≤ x := by linarith [hx.1]
      simp only [hK1f]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hx0, abs_of_nonneg hk0]
      calc x * |q τ - q (τ * x)| * (1 - x) ^ (-(3 / 2 : ℝ))
          ≤ 1 * (S * τ ^ β * (1 - x) ^ α) * (1 - x) ^ (-(3 / 2 : ℝ)) := by
            gcongr
        _ = S * τ ^ β * ((1 - x) ^ α * (1 - x) ^ (-(3 / 2 : ℝ))) := by ring
        _ = S * τ ^ β * (1 - x) ^ (β - 1) := by rw [hcomb]
    · subst hx1
      simp [hK1f, Real.zero_rpow (show (-(3 / 2 : ℝ)) ≠ 0 by norm_num)]
      exact mul_nonneg (mul_nonneg hS hτβ) (Real.rpow_nonneg le_rfl _)
  -- bound on `[0,1/2]`
  have hKa_pt : ∀ x ∈ Ioc (0 : ℝ) (1 / 2), ‖K1f x‖ ≤ (3 * (yc2 α * S * τ ^ β)) * x := by
    intro x hx
    have hx' : x ∈ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le zero_le_one]; exact ⟨hx.1.le, by linarith [hx.2]⟩
    have hxI := hmem x hx'
    have hv := hY2 τ hτI (τ * x) hxI
    have hd : |τ - τ * x| ≤ τ := by
      rw [show τ - τ * x = τ * (1 - x) by ring, abs_of_nonneg (by nlinarith [hx.2])]
      nlinarith [hx.1]
    have hpow : |τ - τ * x| ^ β ≤ τ ^ β := Real.rpow_le_rpow (abs_nonneg _) hd hβ.le
    have hq : |q τ - q (τ * x)| ≤ yc2 α * S * τ ^ β :=
      hv.trans (mul_le_mul_of_nonneg_left hpow (mul_nonneg hc2 hS))
    have hk3 := one_sub_rpow_neg_three_halves_le hx.2
    have hk0 : 0 ≤ (1 - x) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (by linarith [hx.2]) _
    simp only [hK1f]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hx.1.le, abs_of_nonneg hk0]
    calc x * |q τ - q (τ * x)| * (1 - x) ^ (-(3 / 2 : ℝ))
        ≤ x * (yc2 α * S * τ ^ β) * 3 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hq hx.1.le) hk3 hk0
            (mul_nonneg hx.1.le (by positivity))
      _ = 3 * (yc2 α * S * τ ^ β) * x := by ring
  -- integrability of the pieces
  have hKbi : IntervalIntegrable K1f volume (1 / 2) 1 := by
    have hcont : ContinuousOn (fun x => x * (q τ - q (τ * x))) (uIcc (1 / 2 : ℝ) 1) := by
      refine continuousOn_id.mul (continuousOn_const.sub (hqτx.mono ?_))
      rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
      exact Icc_subset_Icc (by norm_num) le_rfl
    -- dominated by an integrable function
    have hdom : IntervalIntegrable (fun x => S * τ ^ β * (1 - x) ^ (β - 1)) volume (1 / 2) 1 :=
      (intervalIntegrable_half_one_sub_rpow hβ).const_mul _
    refine hdom.mono_fun ?_ ?_
    · exact ((hcont.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc).mul
        ((measurable_const.sub measurable_id).pow_const _).aestronglyMeasurable
    · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
      refine Filter.Eventually.of_forall fun x hx => ?_
      rw [uIoc_of_le (by norm_num)] at hx
      have := hKb_pt x hx
      have h0 : 0 ≤ S * τ ^ β * (1 - x) ^ (β - 1) :=
        mul_nonneg (mul_nonneg hS hτβ) (Real.rpow_nonneg (by linarith [hx.2]) _)
      simp only [Real.norm_eq_abs] at this ⊢
      rw [abs_of_nonneg h0]
      exact this
  have hKai : IntervalIntegrable K1f volume 0 (1 / 2) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (by norm_num)]
    refine (continuousOn_id.mul (continuousOn_const.sub (hqτx.mono ?_))).mul ?_
    · rw [uIcc_of_le zero_le_one]; exact Icc_subset_Icc le_rfl (by norm_num)
    · refine ContinuousOn.rpow_const (by fun_prop) (fun x hx => Or.inl ?_)
      linarith [hx.2]
  have hKsplit : (∫ x in (0 : ℝ)..1, K1f x) =
      (∫ x in (0 : ℝ)..(1 / 2), K1f x) + ∫ x in (1 / 2 : ℝ)..1, K1f x :=
    (intervalIntegral.integral_add_adjacent_intervals hKai hKbi).symm
  have hKa : |∫ x in (0 : ℝ)..(1 / 2), K1f x| ≤ (3 / 8) * (yc2 α * S * τ ^ β) := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (by norm_num)
      (f := K1f) (g := fun x => (3 * (yc2 α * S * τ ^ β)) * x)
      (Filter.Eventually.of_forall fun x hx => hKa_pt x hx)
      ((continuous_const.mul continuous_id).intervalIntegrable _ _)
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, integral_id] at hb
    norm_num at hb
    linarith
  have hKb : |∫ x in (1 / 2 : ℝ)..1, K1f x| ≤ S * τ ^ β * ((2 : ℝ) ^ (-β) / β) := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (by norm_num)
      (f := K1f) (g := fun x => S * τ ^ β * (1 - x) ^ (β - 1))
      (Filter.Eventually.of_forall fun x hx => hKb_pt x hx)
      ((intervalIntegrable_half_one_sub_rpow hβ).const_mul _)
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul,
      integral_half_one_sub_rpow hβ] at hb
    exact hb
  -- assemble
  have hMval : gtCtAb2M q τ - (8 / 3) * q 0 =
      2 * (q τ - q 0) + (1 / 2) * (T2 - (4 / 3) * q 0) +
        (1 / 2) * ((∫ x in (0 : ℝ)..(1 / 2), K1f x) + ∫ x in (1 / 2 : ℝ)..1, K1f x) := by
    rw [← hKsplit]
    simp only [gtCtAb2M, hτ0.ne', ite_false, T2, hK1f]
    ring
  have hq0 := hY1 τ hτI
  have hpowβ : (2 : ℝ) ^ (-1 - β) = (1 / 2) * (2 : ℝ) ^ (-β) := by
    rw [show -1 - β = -1 + -β by ring, Real.rpow_add (by norm_num)]; norm_num
  rw [hMval]
  have e3 : gtCtAb2Ca α * S * τ ^ β =
      2 * (yc1 α * S * τ ^ β) + (1 / 2) * ((4 / 3) * (yc1 α * S * τ ^ β)) +
        (1 / 2) * (S * τ ^ β * ((2 : ℝ) ^ (-β) / β)) + (1 / 4) * (yc2 α * S * τ ^ β) := by
    unfold gtCtAb2Ca
    rw [← hβdef, hpowβ]
    field_simp
    ring
  rw [e3]
  set Ka := ∫ x in (0 : ℝ)..(1 / 2), K1f x
  set Kb := ∫ x in (1 / 2 : ℝ)..1, K1f x
  have t1 := abs_add_le (2 * (q τ - q 0) + (1 / 2) * (T2 - (4 / 3) * q 0)) ((1 / 2) * (Ka + Kb))
  have t2 := abs_add_le (2 * (q τ - q 0)) ((1 / 2) * (T2 - (4 / 3) * q 0))
  have t3 := abs_add_le Ka Kb
  have e1 : |2 * (q τ - q 0)| = 2 * |q τ - q 0| := by rw [abs_mul, abs_two]
  have e2 : |(1 / 2 : ℝ) * (T2 - (4 / 3) * q 0)| = (1 / 2) * |T2 - (4 / 3) * q 0| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have e4 : |(1 / 2 : ℝ) * (Ka + Kb)| = (1 / 2) * |Ka + Kb| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hc2t : 0 ≤ yc2 α * S * τ ^ β := by positivity
  linarith
end CriticalCollapse.Flat

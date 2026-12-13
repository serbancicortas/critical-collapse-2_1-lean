module

public import CriticalCollapse.Proofs.Legendre.C3AB3Third
public import CriticalCollapse.Proofs.Flat.AB2Vertex

/-!
# C3-AB3#vertex-bound: `|F‴(τ) − (16/5)q(0)| ≤ C_a³[f]_𝒴³ τ^β`, and `F ∈ C³([0,ℓ])`

Source: §2.2, C3-AB3, step 4, L.204–209 (constant at
L.188). `F := 𝔄⁻¹f = abelInverse ℓ f`, `q := f‴` (within-domain derivatives on `[0,ℓ]`),
`[f] = y3Semi α ℓ f`, `c₁ = yc1 α` (GT-CT-Y1, applied to `q` through C3-CLASSES,
`Centre.c3Classes_y1`), `β = α − 1/2`. The formula `F‴ = 𝔐₃[q]` on `(0,ℓ]`, `F ∈ C²([0,ℓ])` and
the integrability of the Marchaud integrand are C3-AB3#formula (`C3Formula.c3Ab3_formula`).

Step 4: write `q = q(0) + q̃`; the Marchaud term annihilates constants; the pieces are
`(8/3)c₁`, `(8/15)c₁`, the Marchaud integral over `x < 1/2` (here bounded by `c₁/8`, using
`(1−x)^(−3/2) ≤ 3`; the source's sharper `< 0.09 c₁` is not needed since
`8/3 + 8/15 + 1/8 ≤ 10/3`) and over `x ≥ 1/2` (`≤ ½·2^(−β)/β` by the `𝒴³` bound at base `τ`).
`F‴` extends continuously to `0` and `F ∈ C³([0,ℓ])` by the mean value theorem
(`hasDerivWithinAt_Ici_of_tendsto_deriv`); continuity of `𝔐₃[q]` on `(0,ℓ]` (implicit in the
source) is proved by dominated convergence, with the same two pointwise bounds.
-/

@[expose] public section

namespace CriticalCollapse.LegendreK

open Real Set MeasureTheory intervalIntegral Filter Topology YClass CriticalCollapse.Abel
  CriticalCollapse.Abel2 CriticalCollapse.Centre CriticalCollapse.C3Formula CriticalCollapse.Flat
open scoped Interval

/-- The vertex constant `C_a³ := (10/3)c₁ + 2^(−1−β)/β`, `β = α − 1/2`
. -/
noncomputable def c3Ab3Ca (α : ℝ) : ℝ :=
  (10 / 3) * yc1 α + (2 : ℝ) ^ (-1 - (α - 1 / 2)) / (α - 1 / 2)

/-- Helper (L.208): the `𝒴³` bound at base `τ` on `x ∈ (1/2, 1]`:
`|x²(q(τ) − q(τx))(1−x)^(−3/2)| ≤ [f] τ^β (1−x)^(β−1)`. -/
lemma c3_marchaud_near_pt {α ℓ : ℝ} {f : ℝ → ℝ} (hf : MemY3 α ℓ f) {τ : ℝ} (hτ0 : 0 < τ)
    (hτℓ : τ ≤ ℓ) {x : ℝ} (hx : x ∈ Ioc (1 / 2 : ℝ) 1) :
    |x ^ 2 * (iteratedDerivWithin 3 f (Icc 0 ℓ) τ - iteratedDerivWithin 3 f (Icc 0 ℓ) (τ * x)) *
        (1 - x) ^ (-(3 / 2 : ℝ))| ≤
      y3Semi α ℓ f * τ ^ (α - 1 / 2) * (1 - x) ^ (α - 1 / 2 - 1) := by
  set q := iteratedDerivWithin 3 f (Icc 0 ℓ) with hqdef
  set S := y3Semi α ℓ f
  set β := α - 1 / 2 with hβdef
  have hS : 0 ≤ S := wSemi_nonneg
  have hτβ : 0 ≤ τ ^ β := Real.rpow_nonneg hτ0.le _
  have hx0 : 0 ≤ x := by linarith [hx.1]
  have hxI : τ * x ∈ Icc 0 ℓ := ⟨mul_nonneg hτ0.le hx0, by nlinarith [hx.2]⟩
  rcases hx.2.lt_or_eq with hx1 | hx1
  · have hpos : 0 < 1 - x := by linarith
    have hd : |τ - τ * x| = τ * (1 - x) := by
      rw [show τ - τ * x = τ * (1 - x) by ring, abs_of_pos (mul_pos hτ0 hpos)]
    have hw := le_wSemi (m := 3) (α := α) (ℓ := ℓ) (f := f) hf.2 hτ0 hτℓ hxI.1 hxI.2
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
    have hx2 : x ^ 2 ≤ 1 := pow_le_one₀ hx0 hx.2
    rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hx0 2), abs_of_nonneg hk0]
    calc x ^ 2 * |q τ - q (τ * x)| * (1 - x) ^ (-(3 / 2 : ℝ))
        ≤ 1 * (S * τ ^ β * (1 - x) ^ α) * (1 - x) ^ (-(3 / 2 : ℝ)) := by
          gcongr
      _ = S * τ ^ β * ((1 - x) ^ α * (1 - x) ^ (-(3 / 2 : ℝ))) := by ring
      _ = S * τ ^ β * (1 - x) ^ (β - 1) := by rw [hcomb]
  · subst hx1
    simp [Real.zero_rpow (show (-(3 / 2 : ℝ)) ≠ 0 by norm_num)]
    exact mul_nonneg (mul_nonneg hS hτβ) (Real.rpow_nonneg le_rfl _)

/-- Helper: on `x ∈ [0, 1/2]`, `|x²(q(τ) − q(τx))(1−x)^(−3/2)| ≤ 3x²|q(τ) − q(τx)|`. -/
lemma c3_marchaud_far_pt {q : ℝ → ℝ} {τ x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    |x ^ 2 * (q τ - q (τ * x)) * (1 - x) ^ (-(3 / 2 : ℝ))| ≤ 3 * (x ^ 2 * |q τ - q (τ * x)|) := by
  have hk3 := one_sub_rpow_neg_three_halves_le hx
  have hk0 : 0 ≤ (1 - x) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
  rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hx0 2), abs_of_nonneg hk0]
  have : 0 ≤ x ^ 2 * |q τ - q (τ * x)| := by positivity
  nlinarith

/-- Step 4 (L.204–209): the vertex estimate for `𝔐₃[q]`, `τ ∈ (0,ℓ]`. -/
lemma c3Ab3_M3_vertex {α ℓ : ℝ} (hα : 1 / 2 < α ∧ α < 1) (hℓ1 : ℓ ≤ 1) {f : ℝ → ℝ}
    (hf : MemY3 α ℓ f) {τ : ℝ} (hτ : τ ∈ Ioc 0 ℓ) :
    |abelM3 (iteratedDerivWithin 3 f (Icc 0 ℓ)) τ - (16 / 5) * iteratedDerivWithin 3 f (Icc 0 ℓ) 0|
      ≤ c3Ab3Ca α * y3Semi α ℓ f * τ ^ (α - 1 / 2) := by
  set q := iteratedDerivWithin 3 f (Icc 0 ℓ) with hqdef
  set S := y3Semi α ℓ f
  set β := α - 1 / 2 with hβdef
  have hτ0 : 0 < τ := hτ.1
  have hℓ : 0 < ℓ := hτ0.trans_le hτ.2
  have hτI : τ ∈ Icc 0 ℓ := ⟨hτ0.le, hτ.2⟩
  have hβ : 0 < β := by rw [hβdef]; linarith [hα.1]
  have hS : 0 ≤ S := wSemi_nonneg
  have hc1 : 0 ≤ yc1 α := yc1_nonneg hα.1
  have hτβ : 0 ≤ τ ^ β := Real.rpow_nonneg hτ0.le _
  have hU : UniqueDiffOn ℝ (Icc 0 ℓ) := uniqueDiffOn_Icc hℓ
  have hqc : ContinuousOn q (Icc 0 ℓ) := hf.1.continuousOn_iteratedDerivWithin le_rfl hU
  have hmem : ∀ x ∈ uIcc (0 : ℝ) 1, τ * x ∈ Icc 0 ℓ := by
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    exact ⟨mul_nonneg hτ0.le hx.1, by nlinarith [hτ.2, hx.1, hx.2]⟩
  have hqτx : ContinuousOn (fun x => q (τ * x)) (uIcc (0 : ℝ) 1) :=
    hqc.comp (by fun_prop) (fun x hx => hmem x hx)
  have hY1 : ∀ y ∈ Icc 0 ℓ, |q y - q 0| ≤ yc1 α * S * y ^ β :=
    (c3Classes_y1 hα hℓ hf).1
  have hc1t : 0 ≤ yc1 α * S * τ ^ β := by positivity
  -- integrability
  have hk : IntervalIntegrable (fun x : ℝ => (1 - x) ^ (-(1 / 2 : ℝ))) volume 0 1 :=
    intervalIntegrable_one_sub_rpow
  have hx2k : IntervalIntegrable (fun x : ℝ => x ^ 2 * (1 - x) ^ (-(1 / 2 : ℝ))) volume 0 1 :=
    hk.continuousOn_mul (by fun_prop)
  have hG2i : IntervalIntegrable (fun x => x ^ 2 * q (τ * x) * (1 - x) ^ (-(1 / 2 : ℝ)))
      volume 0 1 :=
    hk.continuousOn_mul (f := fun x => (1 - x) ^ (-(1 / 2 : ℝ))) (g := fun x => x ^ 2 * q (τ * x))
      ((continuousOn_pow 2).mul hqτx)
  -- second term: `∫ x² q(τx) k − (16/15) q 0 = ∫ x² (q(τx) − q 0) k`
  set T2 : ℝ := ∫ x in (0 : ℝ)..1, x ^ 2 * q (τ * x) * (1 - x) ^ (-(1 / 2 : ℝ))
  have hT2 : T2 - (16 / 15) * q 0 =
      ∫ x in (0 : ℝ)..1, x ^ 2 * (q (τ * x) - q 0) * (1 - x) ^ (-(1 / 2 : ℝ)) := by
    have e : (∫ x in (0 : ℝ)..1, x ^ 2 * (q (τ * x) - q 0) * (1 - x) ^ (-(1 / 2 : ℝ))) =
        T2 - q 0 * ∫ x in (0 : ℝ)..1, x ^ 2 * (1 - x) ^ (-(1 / 2 : ℝ)) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hG2i
        (hx2k.const_mul _)]
      refine intervalIntegral.integral_congr fun x _ => ?_
      ring
    rw [e, integral_x2_kernel]; ring
  have hT2b : |T2 - (16 / 15) * q 0| ≤ (16 / 15) * (yc1 α * S * τ ^ β) := by
    rw [hT2]
    have hb := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) zero_le_one
      (f := fun x => x ^ 2 * (q (τ * x) - q 0) * (1 - x) ^ (-(1 / 2 : ℝ)))
      (g := fun x => (yc1 α * S * τ ^ β) * (x ^ 2 * (1 - x) ^ (-(1 / 2 : ℝ))))
      (Filter.Eventually.of_forall fun x hx => by
        have hx' : x ∈ uIcc (0 : ℝ) 1 := by
          rw [uIcc_of_le zero_le_one]; exact ⟨hx.1.le, hx.2⟩
        have hxI := hmem x hx'
        have hv := hY1 (τ * x) hxI
        have hpow : (τ * x) ^ β ≤ τ ^ β :=
          Real.rpow_le_rpow hxI.1 (by nlinarith [hx.1, hx.2]) hβ.le
        have hk0 : 0 ≤ (1 - x) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith [hx.2]) _
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hx.1.le 2),
          abs_of_nonneg hk0]
        have : |q (τ * x) - q 0| ≤ yc1 α * S * τ ^ β :=
          hv.trans (mul_le_mul_of_nonneg_left hpow (mul_nonneg hc1 hS))
        calc x ^ 2 * |q (τ * x) - q 0| * (1 - x) ^ (-(1 / 2 : ℝ))
            ≤ x ^ 2 * (yc1 α * S * τ ^ β) * (1 - x) ^ (-(1 / 2 : ℝ)) := by
              gcongr
          _ = _ := by ring)
      (hx2k.const_mul _)
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, integral_x2_kernel] at hb
    linarith
  -- third term (Marchaud), split at `x = 1/2`
  set K1f : ℝ → ℝ := fun x => x ^ 2 * (q τ - q (τ * x)) * (1 - x) ^ (-(3 / 2 : ℝ)) with hK1f
  have hKb_pt : ∀ x ∈ Ioc (1 / 2 : ℝ) 1, ‖K1f x‖ ≤ S * τ ^ β * (1 - x) ^ (β - 1) := fun x hx =>
    c3_marchaud_near_pt hf hτ0 hτ.2 hx
  have hKa_pt : ∀ x ∈ Ioc (0 : ℝ) (1 / 2), ‖K1f x‖ ≤ (6 * (yc1 α * S * τ ^ β)) * x ^ 2 := by
    intro x hx
    have hx' : x ∈ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le zero_le_one]; exact ⟨hx.1.le, by linarith [hx.2]⟩
    have hxI := hmem x hx'
    have h1 := hY1 τ hτI
    have h2 := hY1 (τ * x) hxI
    have hpow : (τ * x) ^ β ≤ τ ^ β :=
      Real.rpow_le_rpow hxI.1 (by nlinarith [hx.1, hx.2]) hβ.le
    have h2' : |q (τ * x) - q 0| ≤ yc1 α * S * τ ^ β :=
      h2.trans (mul_le_mul_of_nonneg_left hpow (mul_nonneg hc1 hS))
    have hq : |q τ - q (τ * x)| ≤ 2 * (yc1 α * S * τ ^ β) := by
      have := abs_sub_le (q τ) (q 0) (q (τ * x))
      rw [abs_sub_comm (q 0)] at this
      linarith
    have hp := c3_marchaud_far_pt (q := q) (τ := τ) hx.1.le hx.2
    rw [Real.norm_eq_abs]
    have hx2 : 0 ≤ x ^ 2 := pow_nonneg hx.1.le 2
    calc |K1f x| ≤ 3 * (x ^ 2 * |q τ - q (τ * x)|) := hp
      _ ≤ 3 * (x ^ 2 * (2 * (yc1 α * S * τ ^ β))) := by gcongr
      _ = (6 * (yc1 α * S * τ ^ β)) * x ^ 2 := by ring
  have hKint : IntervalIntegrable K1f volume 0 1 := (c3Ab3_formula hα hℓ1 hf).2.2.2.2 τ hτ
  have hsb : uIcc (1 / 2 : ℝ) 1 ⊆ uIcc 0 1 := by
    rw [uIcc_of_le zero_le_one, uIcc_of_le (by norm_num)]
    exact Icc_subset_Icc (by norm_num) le_rfl
  have hsa : uIcc (0 : ℝ) (1 / 2) ⊆ uIcc 0 1 := by
    rw [uIcc_of_le zero_le_one, uIcc_of_le (by norm_num)]
    exact Icc_subset_Icc le_rfl (by norm_num)
  have hKbi : IntervalIntegrable K1f volume (1 / 2) 1 := hKint.mono_set hsb
  have hKai : IntervalIntegrable K1f volume 0 (1 / 2) := hKint.mono_set hsa
  have hKsplit : (∫ x in (0 : ℝ)..1, K1f x) =
      (∫ x in (0 : ℝ)..(1 / 2), K1f x) + ∫ x in (1 / 2 : ℝ)..1, K1f x :=
    (intervalIntegral.integral_add_adjacent_intervals hKai hKbi).symm
  have hKa : |∫ x in (0 : ℝ)..(1 / 2), K1f x| ≤ (1 / 4) * (yc1 α * S * τ ^ β) := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (by norm_num)
      (f := K1f) (g := fun x => (6 * (yc1 α * S * τ ^ β)) * x ^ 2)
      (Filter.Eventually.of_forall fun x hx => hKa_pt x hx)
      ((continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _)
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, integral_pow] at hb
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
  have hMval : abelM3 q τ - (16 / 5) * q 0 =
      (8 / 3) * (q τ - q 0) + (1 / 2) * (T2 - (16 / 15) * q 0) +
        (1 / 2) * ((∫ x in (0 : ℝ)..(1 / 2), K1f x) + ∫ x in (1 / 2 : ℝ)..1, K1f x) := by
    rw [← hKsplit]
    simp only [abelM3, T2, hK1f]
    ring
  have hq0 := hY1 τ hτI
  have hpowβ : (2 : ℝ) ^ (-1 - β) = (1 / 2) * (2 : ℝ) ^ (-β) := by
    rw [show -1 - β = -1 + -β by ring, Real.rpow_add (by norm_num)]; norm_num
  rw [hMval]
  have e3 : c3Ab3Ca α * S * τ ^ β =
      (8 / 3) * (yc1 α * S * τ ^ β) + (1 / 2) * ((16 / 15) * (yc1 α * S * τ ^ β)) +
        (1 / 2) * ((1 / 4) * (yc1 α * S * τ ^ β)) +
        (1 / 2) * (S * τ ^ β * ((2 : ℝ) ^ (-β) / β)) + (1 / 120) * (yc1 α * S * τ ^ β) := by
    unfold c3Ab3Ca
    rw [← hβdef, hpowβ]
    field_simp
    ring
  rw [e3]
  set Ka := ∫ x in (0 : ℝ)..(1 / 2), K1f x
  set Kb := ∫ x in (1 / 2 : ℝ)..1, K1f x
  have t1 := abs_add_le ((8 / 3) * (q τ - q 0) + (1 / 2) * (T2 - (16 / 15) * q 0))
    ((1 / 2) * (Ka + Kb))
  have t2 := abs_add_le ((8 / 3) * (q τ - q 0)) ((1 / 2) * (T2 - (16 / 15) * q 0))
  have t3 := abs_add_le Ka Kb
  have e1 : |(8 / 3 : ℝ) * (q τ - q 0)| = (8 / 3) * |q τ - q 0| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8 / 3)]
  have e2 : |(1 / 2 : ℝ) * (T2 - (16 / 15) * q 0)| = (1 / 2) * |T2 - (16 / 15) * q 0| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have e4 : |(1 / 2 : ℝ) * (Ka + Kb)| = (1 / 2) * |Ka + Kb| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith

/-- Continuity of `𝔐₃[q]` on `[0,ℓ]` (dominated convergence; implicit in L.209). -/
lemma c3Ab3_M3_continuousOn {α ℓ : ℝ} (hα : 1 / 2 < α ∧ α < 1) (hℓ1 : ℓ ≤ 1) (hℓ : 0 < ℓ)
    {f : ℝ → ℝ} (hf : MemY3 α ℓ f) :
    ContinuousOn (abelM3 (iteratedDerivWithin 3 f (Icc 0 ℓ))) (Icc 0 ℓ) := by
  set q := iteratedDerivWithin 3 f (Icc 0 ℓ) with hqdef
  set S := y3Semi α ℓ f
  set β := α - 1 / 2 with hβdef
  have hβ : 0 < β := by rw [hβdef]; linarith [hα.1]
  have hS : 0 ≤ S := wSemi_nonneg
  have hU : UniqueDiffOn ℝ (Icc 0 ℓ) := uniqueDiffOn_Icc hℓ
  have hqc : ContinuousOn q (Icc 0 ℓ) := hf.1.continuousOn_iteratedDerivWithin le_rfl hU
  obtain ⟨Q, hQ⟩ := isCompact_Icc.exists_bound_of_continuousOn hqc
  have hQ0 : 0 ≤ Q := (norm_nonneg _).trans (hQ 0 ⟨le_rfl, hℓ.le⟩)
  have hQ' : ∀ y ∈ Icc 0 ℓ, |q y| ≤ Q := fun y hy => by simpa using hQ y hy
  have hInt := (c3Ab3_formula hα hℓ1 hf).2.2.2.2
  have hk : IntervalIntegrable (fun x : ℝ => (1 - x) ^ (-(1 / 2 : ℝ))) volume 0 1 :=
    intervalIntegrable_one_sub_rpow
  have hmaps : ∀ x ∈ Icc (0 : ℝ) 1, MapsTo (fun τ => τ * x) (Icc 0 ℓ) (Icc 0 ℓ) :=
    fun x hx τ hτ => ⟨mul_nonneg hτ.1 hx.1, by nlinarith [hτ.1, hτ.2, hx.1, hx.2]⟩
  have hqx : ∀ x ∈ Icc (0 : ℝ) 1, ContinuousOn (fun τ => q (τ * x)) (Icc 0 ℓ) :=
    fun x hx => hqc.comp (by fun_prop) (hmaps x hx)
  have hIoc : ∀ x ∈ Ι (0 : ℝ) 1, x ∈ Icc (0 : ℝ) 1 := fun x hx => by
    rw [uIoc_of_le zero_le_one] at hx; exact ⟨hx.1.le, hx.2⟩
  intro τ₀ hτ₀
  -- the kernel term
  have hT2 : ContinuousWithinAt
      (fun τ => ∫ x in (0 : ℝ)..1, x ^ 2 * q (τ * x) * (1 - x) ^ (-(1 / 2 : ℝ))) (Icc 0 ℓ) τ₀ := by
    refine intervalIntegral.continuousWithinAt_of_dominated_interval
      (bound := fun x => Q * (1 - x) ^ (-(1 / 2 : ℝ))) ?_ ?_ (hk.const_mul Q) ?_
    · refine eventually_nhdsWithin_of_forall fun τ hτ => ?_
      have hc : ContinuousOn (fun x => x ^ 2 * q (τ * x)) (uIcc (0 : ℝ) 1) := by
        rw [uIcc_of_le zero_le_one]
        exact (continuousOn_pow 2).mul (hqc.comp (by fun_prop)
          fun x hx => (hmaps x hx) hτ)
      exact (hk.continuousOn_mul hc).def'.aestronglyMeasurable
    · refine eventually_nhdsWithin_of_forall fun τ hτ => Eventually.of_forall fun x hx => ?_
      have hx' := hIoc x hx
      have hk0 : 0 ≤ (1 - x) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith [hx'.2]) _
      have hx2 : x ^ 2 ≤ 1 := pow_le_one₀ hx'.1 hx'.2
      have hq := hQ' _ (hmaps x hx' hτ)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hx'.1 2),
        abs_of_nonneg hk0]
      have : x ^ 2 * |q (τ * x)| ≤ Q := by nlinarith [abs_nonneg (q (τ * x)), pow_nonneg hx'.1 2]
      exact mul_le_mul_of_nonneg_right this hk0
    · refine Eventually.of_forall fun x hx => ?_
      exact ((continuousWithinAt_const.mul ((hqx x (hIoc x hx)) τ₀ hτ₀)).mul
        continuousWithinAt_const)
  -- the Marchaud term
  have hb1 : IntervalIntegrable (fun x : ℝ => (1 - x) ^ (β - 1)) volume 0 1 := by
    have h : IntervalIntegrable (fun u : ℝ => u ^ (β - 1)) volume (1 - 1) (1 - 0) :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have := (h.comp_sub_left 1).symm
    simpa using this
  have hJ : ContinuousWithinAt
      (fun τ => ∫ x in (0 : ℝ)..1, x ^ 2 * (q τ - q (τ * x)) * (1 - x) ^ (-(3 / 2 : ℝ)))
      (Icc 0 ℓ) τ₀ := by
    refine intervalIntegral.continuousWithinAt_of_dominated_interval
      (bound := fun x => 6 * Q + S * (1 - x) ^ (β - 1)) ?_ ?_
      (intervalIntegrable_const.add (hb1.const_mul S)) ?_
    · refine eventually_nhdsWithin_of_forall fun τ hτ => ?_
      rcases hτ.1.eq_or_lt with h0 | hτ0
      · subst h0
        have e : (fun x : ℝ => x ^ 2 * (q 0 - q (0 * x)) * (1 - x) ^ (-(3 / 2 : ℝ))) =
            fun _ => 0 := by funext x; simp
        rw [e]; exact aestronglyMeasurable_const
      · exact (hInt τ ⟨hτ0, hτ.2⟩).def'.aestronglyMeasurable
    · refine eventually_nhdsWithin_of_forall fun τ hτ => Eventually.of_forall fun x hx => ?_
      have hx' := hIoc x hx
      have hb0 : 0 ≤ S * (1 - x) ^ (β - 1) :=
        mul_nonneg hS (Real.rpow_nonneg (by linarith [hx'.2]) _)
      rw [Real.norm_eq_abs]
      rcases le_or_gt x (1 / 2) with hxh | hxh
      · have hp := c3_marchaud_far_pt (q := q) (τ := τ) hx'.1 hxh
        have h1 := hQ' τ hτ
        have h2 := hQ' _ (hmaps x hx' hτ)
        have hd : |q τ - q (τ * x)| ≤ 2 * Q := by
          have := abs_sub (q τ) (q (τ * x)); linarith
        have hx2 : x ^ 2 ≤ 1 := pow_le_one₀ hx'.1 hx'.2
        have : x ^ 2 * |q τ - q (τ * x)| ≤ 2 * Q := by
          nlinarith [abs_nonneg (q τ - q (τ * x)), pow_nonneg hx'.1 2]
        linarith
      · rcases hτ.1.eq_or_lt with h0 | hτ0
        · subst h0
          simp only [zero_mul, sub_self, mul_zero, zero_mul, abs_zero]
          positivity
        · have hp := c3_marchaud_near_pt hf hτ0 hτ.2 ⟨hxh, hx'.2⟩
          have hτβ : τ ^ (α - 1 / 2) ≤ 1 :=
            Real.rpow_le_one hτ0.le (hτ.2.trans hℓ1) hβ.le
          have hr0 : 0 ≤ (1 - x) ^ (α - 1 / 2 - 1) := Real.rpow_nonneg (by linarith [hx'.2]) _
          have : S * τ ^ (α - 1 / 2) * (1 - x) ^ (α - 1 / 2 - 1) ≤ S * (1 - x) ^ (β - 1) := by
            rw [hβdef, mul_assoc, mul_comm (τ ^ (α - 1 / 2)), ← mul_assoc]
            calc S * (1 - x) ^ (α - 1 / 2 - 1) * τ ^ (α - 1 / 2)
                ≤ S * (1 - x) ^ (α - 1 / 2 - 1) * 1 := by gcongr
              _ = _ := mul_one _
          linarith
    · refine Eventually.of_forall fun x hx => ?_
      exact (continuousWithinAt_const.mul ((hqc τ₀ hτ₀).sub ((hqx x (hIoc x hx)) τ₀ hτ₀))).mul
        continuousWithinAt_const
  exact (((hqc τ₀ hτ₀).const_mul (8 / 3)).add (hT2.const_mul (1 / 2))).add (hJ.const_mul (1 / 2))

/-- Graph node C3-AB3#vertex-bound (C3-AB3 step 4, L.204–209; constant
L.188): for `α ∈ (1/2,1)`, `β = α − 1/2`, `ℓ ≤ 1`, `f ∈ 𝒴³_α([0,ℓ])`, `q := f‴` and
`F := 𝔄⁻¹f`: for every `τ ∈ (0,ℓ]`,
`|F‴(τ) − (16/5)q(0)| ≤ C_a³[f]_𝒴³ τ^β` with `C_a³ = (10/3)c₁ + 2^(−1−β)/β`;
`F‴` extends continuously to `0` (limit `(16/5)q(0)` along `(0,ℓ]`, and for `ℓ > 0` the
one-sided derivative at the vertex has this value); and `F ∈ C³([0,ℓ])`. Derivatives are
within `[0,ℓ]`. -/
theorem c3Ab3_vertexBound {α ℓ : ℝ} (hα : 1 / 2 < α ∧ α < 1) (hℓ1 : ℓ ≤ 1) {f : ℝ → ℝ}
    (hf : MemY3 α ℓ f) :
    (∀ τ ∈ Ioc 0 ℓ,
      |iteratedDerivWithin 3 (abelInverse ℓ f) (Icc 0 ℓ) τ -
          (16 / 5) * iteratedDerivWithin 3 f (Icc 0 ℓ) 0| ≤
        c3Ab3Ca α * y3Semi α ℓ f * τ ^ (α - 1 / 2)) ∧
    Tendsto (iteratedDerivWithin 3 (abelInverse ℓ f) (Icc 0 ℓ)) (𝓝[Ioc 0 ℓ] 0)
      (𝓝 ((16 / 5) * iteratedDerivWithin 3 f (Icc 0 ℓ) 0)) ∧
    (0 < ℓ → iteratedDerivWithin 3 (abelInverse ℓ f) (Icc 0 ℓ) 0 =
      (16 / 5) * iteratedDerivWithin 3 f (Icc 0 ℓ) 0) ∧
    ContDiffOn ℝ 3 (abelInverse ℓ f) (Icc 0 ℓ) := by
  obtain ⟨hform, -, hM0, hC2, -⟩ := c3Ab3_formula hα hℓ1 hf
  set F := abelInverse ℓ f with hFdef
  set q := iteratedDerivWithin 3 f (Icc 0 ℓ) with hqdef
  set M := abelM3 q with hMdef
  have hvert : ∀ τ ∈ Ioc 0 ℓ, |iteratedDerivWithin 3 F (Icc 0 ℓ) τ - (16 / 5) * q 0| ≤
      c3Ab3Ca α * y3Semi α ℓ f * τ ^ (α - 1 / 2) := fun τ hτ => by
    rw [(hform τ hτ).2.2.2]; exact c3Ab3_M3_vertex hα hℓ1 hf hτ
  rcases le_or_gt ℓ 0 with hℓ0 | hℓ
  · refine ⟨hvert, ?_, fun h => absurd h (not_lt.2 hℓ0), ?_⟩
    · rw [Ioc_eq_empty (not_lt.2 hℓ0), nhdsWithin_empty]; exact tendsto_bot
    · have heq : EqOn F (fun _ => f 0) (Icc 0 ℓ) := by
        intro t ht
        have ht0 : t = 0 := le_antisymm (ht.2.trans hℓ0) ht.1
        subst t
        simp [hFdef, abelInverse]
      exact contDiffOn_const.congr heq
  have hU : UniqueDiffOn ℝ (Icc 0 ℓ) := uniqueDiffOn_Icc hℓ
  have hMc : ContinuousOn M (Icc 0 ℓ) := c3Ab3_M3_continuousOn hα hℓ1 hℓ hf
  set F2 := iteratedDerivWithin 2 F (Icc 0 ℓ) with hF2def
  have hF2c : ContinuousOn F2 (Icc 0 ℓ) := hC2.continuousOn_iteratedDerivWithin le_rfl hU
  -- `F″` has derivative `𝔐₃[q]` at every point of `[0,ℓ]` (at `0`: mean value theorem)
  have hD : ∀ τ ∈ Icc 0 ℓ, HasDerivWithinAt F2 (M τ) (Icc 0 ℓ) τ := by
    intro τ hτ
    rcases hτ.1.eq_or_lt with h0 | hτ0
    · subst h0
      have hIoo : ∀ y ∈ Ioo (0 : ℝ) ℓ, HasDerivAt F2 (M y) y := fun y hy =>
        ((hform y ⟨hy.1, hy.2.le⟩).2.2.1).hasDerivAt (Icc_mem_nhds hy.1 hy.2)
      have hdiff : DifferentiableOn ℝ F2 (Ioo 0 ℓ) := fun y hy =>
        (hIoo y hy).differentiableAt.differentiableWithinAt
      have hcont : ContinuousWithinAt F2 (Ioo 0 ℓ) 0 :=
        (hF2c 0 ⟨le_rfl, hℓ.le⟩).mono Ioo_subset_Icc_self
      have hMt : Tendsto M (𝓝[>] 0) (𝓝 (M 0)) := by
        have h1 : Tendsto M (𝓝[Icc 0 ℓ] 0) (𝓝 (M 0)) := hMc 0 ⟨le_rfl, hℓ.le⟩
        refine h1.mono_left ?_
        rw [← nhdsWithin_Ioo_eq_nhdsGT hℓ]
        exact nhdsWithin_mono _ Ioo_subset_Icc_self
      have hlim' : Tendsto (fun x => deriv F2 x) (𝓝[>] 0) (𝓝 (M 0)) := by
        refine hMt.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hℓ] with y hy
        exact ((hIoo y hy).deriv).symm
      exact (hasDerivWithinAt_Ici_of_tendsto_deriv hdiff hcont (Ioo_mem_nhdsGT hℓ) hlim').mono
        Icc_subset_Ici_self
    · exact (hform τ ⟨hτ0, hτ.2⟩).2.2.1
  have hF3 : ∀ τ ∈ Icc 0 ℓ, iteratedDerivWithin 3 F (Icc 0 ℓ) τ = M τ := fun τ hτ => by
    rw [iteratedDerivWithin_succ]; exact (hD τ hτ).derivWithin (hU τ hτ)
  have h0mem : (0 : ℝ) ∈ Icc 0 ℓ := ⟨le_rfl, hℓ.le⟩
  refine ⟨hvert, ?_, fun _ => by rw [hF3 0 h0mem]; exact hM0, ?_⟩
  · rw [← hM0]
    have h1 : Tendsto M (𝓝[Icc 0 ℓ] 0) (𝓝 (M 0)) := hMc 0 h0mem
    refine (h1.mono_left (nhdsWithin_mono _ Ioc_subset_Icc_self)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (hF3 y (Ioc_subset_Icc_self hy)).symm
  · have key : ContDiffOn ℝ ((3 : ℕ∞) : WithTop ℕ∞) F (Icc 0 ℓ) := by
      rw [contDiffOn_iff_continuousOn_differentiableOn_deriv hU]
      refine ⟨fun m hm => ?_, fun m hm => ?_⟩
      · have hm' : m ≤ 3 := by exact_mod_cast hm
        interval_cases m
        · exact hC2.continuousOn_iteratedDerivWithin (by norm_num) hU
        · exact hC2.continuousOn_iteratedDerivWithin (by norm_num) hU
        · exact hC2.continuousOn_iteratedDerivWithin (by norm_num) hU
        · exact hMc.congr hF3
      · have hm' : m < 3 := by exact_mod_cast hm
        interval_cases m
        · exact hC2.differentiableOn_iteratedDerivWithin (by norm_num) hU
        · exact hC2.differentiableOn_iteratedDerivWithin (by norm_num) hU
        · exact fun τ hτ => (hD τ hτ).differentiableWithinAt
    exact key

end CriticalCollapse.LegendreK

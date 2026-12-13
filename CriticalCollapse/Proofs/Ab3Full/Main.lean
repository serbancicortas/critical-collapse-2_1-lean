module

public import CriticalCollapse.Proofs.Flat.AB2Holder
public import CriticalCollapse.Proofs.Ab3H.LowOrderVertex

/-!
# Full low-order Abel inversion on short intervals

, amended by. The Hölder estimate
reuses AB2 step 6 (L.440–444) on a primitive of the datum.
-/

@[expose] public section

namespace CriticalCollapse.Ab3Full

open Real Set MeasureTheory intervalIntegral Filter Topology YClass
  CriticalCollapse.Abel CriticalCollapse.Abel2 CriticalCollapse.Centre
  CriticalCollapse.Flat CriticalCollapse.Ab3H

/-- Classical C¹,γ on [0,ℓ], as in:
C¹ up to both endpoints and bounded γ-Hölder quotients of the within derivative. -/
def MemC1Holder (γ ℓ : ℝ) (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 f (Icc 0 ℓ) ∧
    BddAbove (holderSet γ ℓ (derivWithin f (Icc 0 ℓ)))

/-- The C¹,γ norm from and L.454. -/
noncomputable def c1HolderNorm (γ ℓ : ℝ) (f : ℝ → ℝ) : ℝ :=
  ckNorm 1 ℓ f + holderSemi γ ℓ (derivWithin f (Icc 0 ℓ))

/-- Graph node GT-CT-AB3 (L.450): a bounded Hölder quotient set gives the
pointwise estimate, including equal arguments. -/
lemma holder_pointwise {γ ℓ : ℝ} {q : ℝ → ℝ}
    (hq : BddAbove (holderSet γ ℓ q)) {x y : ℝ}
    (hx : x ∈ Icc 0 ℓ) (hy : y ∈ Icc 0 ℓ) :
    |q x - q y| ≤ holderSemi γ ℓ q * |x - y| ^ γ := by
  by_cases hxy : x = y
  · subst y
    simp only [sub_self, abs_zero]
    exact mul_nonneg (Real.sSup_nonneg (by rintro r ⟨a, -, b, -, -, rfl⟩; positivity))
      (Real.rpow_nonneg (le_refl 0) _)
  have hp := Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hxy)) γ
  exact (div_le_iff₀ hp).mp (le_csSup hq ⟨x, hx, y, hy, hxy, rfl⟩)

/-- Graph node GT-CT-AB3 (L.456, reuse of AB2 step 6): a C¹ datum has a
C² primitive whose second within derivative is f′, with Y seminorm ≤ [f′]α
on 0 < ℓ ≤ 1. -/
lemma primitive_y {α ℓ S : ℝ} (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Icc 0 ℓ)) (hS : 0 ≤ S)
    (hq : ∀ x ∈ Icc 0 ℓ, ∀ y ∈ Icc 0 ℓ,
      |derivWithin f (Icc 0 ℓ) x - derivWithin f (Icc 0 ℓ) y| ≤ S * |x-y| ^ α) :
    ∃ g : ℝ → ℝ, MemY α ℓ g ∧
      EqOn (iteratedDerivWithin 2 g (Icc 0 ℓ)) (derivWithin f (Icc 0 ℓ)) (Icc 0 ℓ) ∧
      ySemi α ℓ g ≤ S := by
  let fe : ℝ → ℝ := fun x => f (projIcc 0 ℓ hℓ.le x)
  have hfe : Continuous fe := hf.continuousOn.comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) (fun x => (projIcc 0 ℓ hℓ.le x).2)
  let g : ℝ → ℝ := fun t => ∫ x in (0 : ℝ)..t, fe x
  have hd : ∀ t, HasDerivAt g (fe t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hfe.intervalIntegrable 0 t) hfe.stronglyMeasurable.stronglyMeasurableAtFilter hfe.continuousAt
  have heq : EqOn (derivWithin g (Icc 0 ℓ)) f (Icc 0 ℓ) := by
    intro x hx
    rw [(hd x).hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc hℓ) x hx)]
    simp only [fe, projIcc_of_mem hℓ.le hx]
  have hg : ContDiffOn ℝ 2 g (Icc 0 ℓ) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num,
      contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hℓ)]
    exact ⟨fun x _ => (hd x).differentiableAt.differentiableWithinAt, by simp,
      hf.congr heq⟩
  have heq2 : EqOn (iteratedDerivWithin 2 g (Icc 0 ℓ))
      (derivWithin f (Icc 0 ℓ)) (Icc 0 ℓ) := by
    intro x hx
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
    exact derivWithin_congr heq (heq hx)
  have hw := wSemi_le (m := 2) (α := α) (ℓ := ℓ) (f := g) hS
    (fun x y hx hxl hy hyl hxy _ => by
      rw [heq2 ⟨hx.le, hxl⟩, heq2 ⟨hy, hyl⟩]
      have hb := hq x ⟨hx.le, hxl⟩ y ⟨hy, hyl⟩
      have hp : x ^ (1 / 2 : ℝ) ≤ 1 :=
        Real.rpow_le_one hx.le (hxl.trans hℓ1) (by norm_num)
      calc x ^ (1 / 2 : ℝ) * |derivWithin f (Icc 0 ℓ) x - derivWithin f (Icc 0 ℓ) y|
          ≤ 1 * (S * |x-y| ^ α) := mul_le_mul hp hb (abs_nonneg _) (by norm_num)
        _ = _ := by ring)
  exact ⟨g, ⟨hg, hw.1⟩, heq2, hw.2⟩


/-- Graph node GT-CT-AB3 (L.456): multiplication by x preserves the interval. -/
lemma mul_mem {ℓ τ x : ℝ} (hτ : τ ∈ Icc 0 ℓ) (hx : x ∈ Icc (0 : ℝ) 1) :
    τ * x ∈ Icc 0 ℓ :=
  ⟨mul_nonneg hτ.1 hx.1, by nlinarith [hτ.1, hτ.2, hx.1, hx.2]⟩

/-- The regular correction integral relating AB2 and AB3 (L.412 and L.452). -/
noncomputable def correction (q : ℝ → ℝ) (τ : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, x * q (τ*x) * (1-x) ^ (-(1/2 : ℝ))

/-- Graph node GT-CT-AB3 (L.456): the low-order Marchaud expression is the
AB2 expression minus half the regular correction integral. -/
lemma M1_eq_M_sub {α ℓ : ℝ} (hα : 1/2 < α ∧ α < 1) (hℓ : 0 < ℓ)
    (hℓ1 : ℓ ≤ 1) {g : ℝ → ℝ} (hg : MemY α ℓ g) {τ : ℝ}
    (hτ : τ ∈ Icc 0 ℓ) :
    abelM1 (iteratedDerivWithin 2 g (Icc 0 ℓ)) τ =
      gtCtAb2M (iteratedDerivWithin 2 g (Icc 0 ℓ)) τ -
        (1/2) * correction (iteratedDerivWithin 2 g (Icc 0 ℓ)) τ := by
  let q := iteratedDerivWithin 2 g (Icc 0 ℓ)
  have hqc : ContinuousOn q (Icc 0 ℓ) :=
    hg.1.continuousOn_iteratedDerivWithin (m := 2) le_rfl (uniqueDiffOn_Icc hℓ)
  have hcomp : ContinuousOn (fun x => q (τ*x)) (uIcc (0 : ℝ) 1) :=
    hqc.comp (by fun_prop) (fun x hx => mul_mem hτ (by rwa [uIcc_of_le zero_le_one] at hx))
  have hG : IntervalIntegrable (fun x => q (τ*x) * (1-x) ^ (-(1/2 : ℝ))) volume 0 1 :=
    intervalIntegrable_one_sub_rpow.continuousOn_mul hcomp
  have hk : IntervalIntegrable (fun x : ℝ => q τ * (1-x) ^ (-(1/2 : ℝ))) volume 0 1 :=
    intervalIntegrable_one_sub_rpow.const_mul _
  by_cases ht : τ = 0
  · subst τ
    rw [gtCtAb3_M1_zero]
    simp only [gtCtAb2M, ite_true, correction, zero_mul]
    have e : (∫ x in (0 : ℝ)..1, x * q 0 * (1-x) ^ (-(1/2 : ℝ))) = (4/3) * q 0 := by
      simp_rw [show ∀ x : ℝ, x * q 0 * (1-x) ^ (-(1/2 : ℝ)) =
        q 0 * (x * (1-x) ^ (-(1/2 : ℝ))) by intro x; ring]
      rw [intervalIntegral.integral_const_mul, integral_x_kernel]; ring
    change 2 * q 0 = (8/3) * q 0 - (1/2) * _
    rw [e]; ring
  have hK := gtCtAb2_K1_integrable hα hℓ1 hg ⟨lt_of_le_of_ne hτ.1 (Ne.symm ht), hτ.2⟩
  have he : ∀ x ∈ uIcc (0 : ℝ) 1,
      (q τ - q (τ*x)) * (1-x) ^ (-(3/2 : ℝ)) =
        x * (q τ - q (τ*x)) * (1-x) ^ (-(3/2 : ℝ)) +
        q τ * (1-x) ^ (-(1/2 : ℝ)) - q (τ*x) * (1-x) ^ (-(1/2 : ℝ)) := by
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    have e : (1-x) ^ (-(1/2 : ℝ)) = (1-x) * (1-x) ^ (-(3/2 : ℝ)) := by
      rcases hx.2.lt_or_eq with hx1 | hx1
      · have hp := Real.rpow_add (by linarith : 0 < 1-x) 1 (-(3/2 : ℝ))
        rw [Real.rpow_one] at hp
        rw [← hp]; norm_num
      · subst x; norm_num
    rw [e]; ring
  have hI : (∫ x in (0 : ℝ)..1, (q τ - q (τ*x)) * (1-x) ^ (-(3/2 : ℝ))) =
      (∫ x in (0 : ℝ)..1, x * (q τ - q (τ*x)) * (1-x) ^ (-(3/2 : ℝ))) +
      2 * q τ - (∫ x in (0 : ℝ)..1, q (τ*x) * (1-x) ^ (-(1/2 : ℝ))) := by
    rw [intervalIntegral.integral_congr he,
      intervalIntegral.integral_sub (hK.add hk) hG,
      intervalIntegral.integral_add hK hk,
      intervalIntegral.integral_const_mul, integral_kernel_eq_two]
    ring
  change (1/2) * _ + q τ + (1/2) * _ = _
  rw [hI]
  simp only [gtCtAb2M, ht, ite_false, correction]
  ring

/-- Graph node GT-CT-AB3 (L.456, regular term in AB2 step 6): the correction
integral preserves a pointwise Hölder bound, with constant 4/3. -/
lemma correction_holder {γ ℓ S : ℝ} (hγ : 0 ≤ γ) {q : ℝ → ℝ}
    (hqc : ContinuousOn q (Icc 0 ℓ)) (hS : 0 ≤ S)
    (hq : ∀ x ∈ Icc 0 ℓ, ∀ y ∈ Icc 0 ℓ, |q x-q y| ≤ S * |x-y| ^ γ)
    {a b : ℝ} (ha : a ∈ Icc 0 ℓ) (hb : b ∈ Icc 0 ℓ) :
    |correction q a - correction q b| ≤ (4/3) * S * |a-b| ^ γ := by
  have hG : ∀ t ∈ Icc 0 ℓ,
      IntervalIntegrable (fun x => x * q (t*x) * (1-x) ^ (-(1/2 : ℝ))) volume 0 1 := by
    intro t ht
    apply intervalIntegrable_one_sub_rpow.continuousOn_mul
    exact continuousOn_id.mul (hqc.comp (by fun_prop)
      (fun x hx => mul_mem ht (by rwa [uIcc_of_le zero_le_one] at hx)))
  have he : correction q a - correction q b =
      ∫ x in (0 : ℝ)..1, x * (q (a*x)-q (b*x)) * (1-x) ^ (-(1/2 : ℝ)) := by
    rw [correction, correction, ← intervalIntegral.integral_sub (hG a ha) (hG b hb)]
    apply intervalIntegral.integral_congr; intro x _; ring
  rw [he]
  have hxk : IntervalIntegrable (fun x : ℝ => x * (1-x) ^ (-(1/2 : ℝ))) volume 0 1 :=
    intervalIntegrable_one_sub_rpow.continuousOn_mul continuousOn_id
  have hint := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) zero_le_one
    (f := fun x => x * (q (a*x)-q (b*x)) * (1-x) ^ (-(1/2 : ℝ)))
    (g := fun x => (S * |a-b| ^ γ) * (x * (1-x) ^ (-(1/2 : ℝ))))
    (Eventually.of_forall fun x hx => by
      have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
      have hdist : |a*x-b*x| ≤ |a-b| := by
        rw [← sub_mul, abs_mul, abs_of_nonneg hx.1.le]
        exact mul_le_of_le_one_right (abs_nonneg _) hx.2
      have hpow := Real.rpow_le_rpow (abs_nonneg (a*x-b*x)) hdist hγ
      rw [norm_mul, norm_mul, Real.norm_eq_abs x, abs_of_nonneg hx.1.le,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith [hx.2]) _)]
      have ht := (hq _ (mul_mem ha hxI) _ (mul_mem hb hxI)).trans
        (mul_le_mul_of_nonneg_left hpow hS)
      have hk0 : 0 ≤ (1-x) ^ (-(1/2 : ℝ)) := Real.rpow_nonneg (by linarith [hx.2]) _
      nlinarith [mul_le_mul_of_nonneg_left ht (mul_nonneg hx.1.le hk0)])
    (hxk.const_mul _)
  rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, integral_x_kernel] at hint
  nlinarith


/-- Graph node GT-CT-AB3 (L.452): M₁ depends only on q on the data interval. -/
lemma M1_congr {ℓ : ℝ} {q r : ℝ → ℝ} (he : EqOn q r (Icc 0 ℓ))
    {τ : ℝ} (hτ : τ ∈ Icc 0 ℓ) : abelM1 q τ = abelM1 r τ := by
  have h0 : (∫ x in (0 : ℝ)..1, q (τ*x) * (1-x) ^ (-(1/2 : ℝ))) =
      ∫ x in (0 : ℝ)..1, r (τ*x) * (1-x) ^ (-(1/2 : ℝ)) := by
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp only
    rw [he (mul_mem hτ (by rwa [uIcc_of_le zero_le_one] at hx))]
  have h1 : (∫ x in (0 : ℝ)..1, (q τ-q (τ*x)) * (1-x) ^ (-(3/2 : ℝ))) =
      ∫ x in (0 : ℝ)..1, (r τ-r (τ*x)) * (1-x) ^ (-(3/2 : ℝ)) := by
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp only
    rw [he hτ, he (mul_mem hτ (by rwa [uIcc_of_le zero_le_one] at hx))]
  unfold abelM1
  rw [h0, h1, he hτ]

/-- A constant depending only on α for the derivative Hölder bound in
, reusing the AB2 constant of L.419. -/
noncomputable def gtCtAb3CH (α : ℝ) : ℝ := gtCtAb2CM α + (2/3) * yc2 α

/-- Graph node GT-CT-AB3 (L.454): the chosen Hölder constant is nonnegative. -/
lemma gtCtAb3CH_nonneg {α : ℝ} (hα : 1/2 < α ∧ α < 1) : 0 ≤ gtCtAb3CH α := by
  have hc1 := yc1_nonneg hα.1
  have hc2 : 0 ≤ yc2 α := zero_le_one.trans one_le_yc2
  have hβ : 0 < α - 1/2 := by linarith [hα.1]
  unfold gtCtAb3CH gtCtAb2CM gtCtAb2Ca
  positivity

/-- Graph node GT-CT-AB3 (L.456, AB2 step 6): the full M₁ expression is
β-Hölder up to both endpoints, with a length-independent constant. -/
theorem gtCtAb3_M1_holder {α ℓ : ℝ} (hα : 1/2 < α ∧ α < 1)
    (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) {f : ℝ → ℝ} (hf : MemC1Holder α ℓ f)
    {x y : ℝ} (hx : x ∈ Icc 0 ℓ) (hy : y ∈ Icc 0 ℓ) :
    |abelM1 (derivWithin f (Icc 0 ℓ)) x - abelM1 (derivWithin f (Icc 0 ℓ)) y| ≤
      gtCtAb3CH α * holderSemi α ℓ (derivWithin f (Icc 0 ℓ)) * |x-y| ^ (α-1/2) := by
  let S := holderSemi α ℓ (derivWithin f (Icc 0 ℓ))
  have hS : 0 ≤ S := Real.sSup_nonneg (by rintro r ⟨a, -, b, -, -, rfl⟩; positivity)
  obtain ⟨g, hg, he, hs⟩ := primitive_y hℓ hℓ1 hf.1 hS
    (fun a ha b hb => holder_pointwise hf.2 ha hb)
  let q := iteratedDerivWithin 2 g (Icc 0 ℓ)
  have hb : 0 < α-1/2 := by linarith [hα.1]
  have hq : ContinuousOn q (Icc 0 ℓ) :=
    hg.1.continuousOn_iteratedDerivWithin (m := 2) le_rfl (uniqueDiffOn_Icc hℓ)
  have hM : |gtCtAb2M q x - gtCtAb2M q y| ≤
      gtCtAb2CM α * ySemi α ℓ g * |x-y| ^ (α-1/2) := by
    rcases lt_trichotomy x y with h | h | h
    · rw [abs_sub_comm, abs_sub_comm x y, abs_of_pos (sub_pos.mpr h)]
      exact gtCtAb2_M_holder hα hℓ hℓ1 hg hx.1 h hy.2
    · subst y
      simp only [sub_self, abs_zero, Real.zero_rpow hb.ne', mul_zero, le_refl]
    · rw [abs_of_pos (sub_pos.mpr h)]
      exact gtCtAb2_M_holder hα hℓ hℓ1 hg hy.1 h hx.2
  have hB := correction_holder hb.le hq
    (mul_nonneg (zero_le_one.trans one_le_yc2) ySemi_nonneg)
    (fun a ha b hb => gtCtY1_holder hα hg ha hb) hx hy
  rw [← M1_congr he hx, ← M1_congr he hy]
  rw [M1_eq_M_sub hα hℓ hℓ1 hg hx, M1_eq_M_sub hα hℓ hℓ1 hg hy]
  have htri : |(gtCtAb2M q x - (1/2) * correction q x) -
      (gtCtAb2M q y - (1/2) * correction q y)| ≤
      |gtCtAb2M q x-gtCtAb2M q y| + (1/2) * |correction q x-correction q y| := by
    have heq : (gtCtAb2M q x - (1/2) * correction q x) -
        (gtCtAb2M q y - (1/2) * correction q y) =
        (gtCtAb2M q x-gtCtAb2M q y) - (1/2) * (correction q x-correction q y) := by ring
    rw [heq]
    simpa only [sub_eq_add_neg, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1/2)] using
      abs_add_le (gtCtAb2M q x-gtCtAb2M q y) (-((1/2) * (correction q x-correction q y)))
  calc _ ≤ gtCtAb3CH α * ySemi α ℓ g * |x-y| ^ (α-1/2) := by
          dsimp [gtCtAb3CH]; nlinarith
    _ ≤ gtCtAb3CH α * S * |x-y| ^ (α-1/2) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hs (gtCtAb3CH_nonneg hα)) (Real.rpow_nonneg (abs_nonneg _) _)

/-- Graph node GT-CT-AB3 (L.454): converting the pointwise Hölder estimate
to boundedness and the genuine Hölder seminorm. -/
lemma holder_semi_le {γ ℓ C : ℝ} {q : ℝ → ℝ} (hC : 0 ≤ C)
    (hq : ∀ x ∈ Icc 0 ℓ, ∀ y ∈ Icc 0 ℓ, |q x-q y| ≤ C * |x-y| ^ γ) :
    BddAbove (holderSet γ ℓ q) ∧ holderSemi γ ℓ q ≤ C := by
  have key : ∀ r ∈ holderSet γ ℓ q, r ≤ C := by
    rintro r ⟨x, hx, y, hy, hxy, rfl⟩
    exact (div_le_iff₀ (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hxy)) _)).mpr
      (hq x hx y hy)
  exact ⟨⟨C, key⟩, Real.sSup_le key hC⟩

/-- Graph node GT-CT-AB3 (L.456): the Hölder estimate gives continuity,
including the vertex. -/
lemma continuousOn_of_holder {γ ℓ C : ℝ} {q : ℝ → ℝ} (hγ : 0 < γ)
    (hq : ∀ x ∈ Icc 0 ℓ, ∀ y ∈ Icc 0 ℓ, |q x-q y| ≤ C * |x-y| ^ γ) :
    ContinuousOn q (Icc 0 ℓ) := by
  intro x hx
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hc : Continuous (fun y : ℝ => C * |y-x| ^ γ) :=
    continuous_const.mul ((Real.continuous_rpow_const hγ.le).comp
      (continuous_id.sub continuous_const).abs)
  have hp : Tendsto (fun y : ℝ => C * |y-x| ^ γ) (𝓝[Icc 0 ℓ] x) (𝓝 0) := by
    simpa only [sub_self, abs_zero, Real.zero_rpow hγ.ne', mul_zero] using
      (hc.tendsto x).mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hp
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact hq y hy x hx


/-- Graph node GT-CT-AB3 (L.450–456): C¹ regularity and the exact
within-domain derivative formula on the full closed interval. -/
theorem gtCtAb3_C1 {α ℓ : ℝ} (hα : 1/2 < α ∧ α < 1)
    (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) {f : ℝ → ℝ} (hf : MemC1Holder α ℓ f) :
    ContDiffOn ℝ 1 (abelInverse ℓ f) (Icc 0 ℓ) ∧
      (∀ τ ∈ Icc 0 ℓ, HasDerivWithinAt (abelInverse ℓ f)
        (abelM1 (derivWithin f (Icc 0 ℓ)) τ) (Icc 0 ℓ) τ) ∧
      (∀ τ ∈ Icc 0 ℓ, derivWithin (abelInverse ℓ f) (Icc 0 ℓ) τ =
        abelM1 (derivWithin f (Icc 0 ℓ)) τ) := by
  let F := abelInverse ℓ f
  let q := derivWithin f (Icc 0 ℓ)
  have h0 : (0 : ℝ) ∈ Icc 0 ℓ := ⟨le_rfl, hℓ.le⟩
  have hb : 0 < α-1/2 := by linarith [hα.1]
  have hMc : ContinuousOn (abelM1 q) (Icc 0 ℓ) :=
    continuousOn_of_holder hb (fun x hx y hy => gtCtAb3_M1_holder hα hℓ hℓ1 hf hx hy)
  have hH : ∃ C, ∀ x ∈ Icc 0 ℓ, ∀ y ∈ Icc 0 ℓ, |q x-q y| ≤ C * |x-y| ^ α :=
    ⟨holderSemi α ℓ q, fun x hx y hy => holder_pointwise hf.2 hx hy⟩
  have hpos : ∀ τ ∈ Ioc 0 ℓ, HasDerivWithinAt F (abelM1 q τ) (Icc 0 ℓ) τ := by
    intro τ hτ
    have hnhds : Ioc 0 ℓ ∈ 𝓝[Icc 0 ℓ] τ :=
      mem_nhdsWithin.2 ⟨Ioi 0, isOpen_Ioi, hτ.1, fun y hy => ⟨hy.1, hy.2.2⟩⟩
    exact (gtCtAb3_formula hα.1 hH τ hτ).mono_of_mem_nhdsWithin hnhds
  have hFc : ContinuousOn F (Icc 0 ℓ) := continuousOn_abelInverse hℓ hf.1
  have hder : ∀ τ ∈ Icc 0 ℓ, HasDerivWithinAt F (abelM1 q τ) (Icc 0 ℓ) τ := by
    intro τ hτ
    rcases hτ.1.eq_or_lt with he | ht
    · subst τ
      have hIoo : ∀ y ∈ Ioo (0 : ℝ) ℓ, HasDerivAt F (abelM1 q y) y :=
        fun y hy => (hpos y ⟨hy.1, hy.2.le⟩).hasDerivAt (Icc_mem_nhds hy.1 hy.2)
      have hlim : Tendsto (abelM1 q) (𝓝[>] 0) (𝓝 (abelM1 q 0)) := by
        rw [← nhdsWithin_Ioo_eq_nhdsGT hℓ]
        exact (hMc 0 h0).mono Ioo_subset_Icc_self
      have hlim' : Tendsto (deriv F) (𝓝[>] 0) (𝓝 (abelM1 q 0)) := by
        refine hlim.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hℓ] with y hy
        exact (hIoo y hy).deriv.symm
      exact (hasDerivWithinAt_Ici_of_tendsto_deriv
        (fun y hy => (hIoo y hy).differentiableAt.differentiableWithinAt)
        ((hFc 0 h0).mono Ioo_subset_Icc_self) (Ioo_mem_nhdsGT hℓ) hlim').mono
        Icc_subset_Ici_self
    · exact hpos τ ⟨ht, hτ.2⟩
  have hde : ∀ τ ∈ Icc 0 ℓ, derivWithin F (Icc 0 ℓ) τ = abelM1 q τ :=
    fun τ hτ => (hder τ hτ).derivWithin ((uniqueDiffOn_Icc hℓ) τ hτ)
  refine ⟨?_, hder, hde⟩
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num,
    contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hℓ)]
  refine ⟨fun τ hτ => (hder τ hτ).differentiableWithinAt, by simp, ?_⟩
  rw [contDiffOn_zero]
  exact hMc.congr hde

/-- Graph node GT-CT-AB3 (L.454): both boundedness and the β-Hölder
seminorm estimate for F′ on the full closed interval. -/
theorem gtCtAb3_derivative_holder {α ℓ : ℝ} (hα : 1/2 < α ∧ α < 1)
    (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) {f : ℝ → ℝ} (hf : MemC1Holder α ℓ f) :
    BddAbove (holderSet (α-1/2) ℓ (derivWithin (abelInverse ℓ f) (Icc 0 ℓ))) ∧
      holderSemi (α-1/2) ℓ (derivWithin (abelInverse ℓ f) (Icc 0 ℓ)) ≤
        gtCtAb3CH α * holderSemi α ℓ (derivWithin f (Icc 0 ℓ)) := by
  have hde := (gtCtAb3_C1 hα hℓ hℓ1 hf).2.2
  apply holder_semi_le
  · exact mul_nonneg (gtCtAb3CH_nonneg hα)
      (Real.sSup_nonneg (by rintro r ⟨x, -, y, -, -, rfl⟩; positivity))
  · intro x hx y hy
    rw [hde x hx, hde y hy]
    exact gtCtAb3_M1_holder hα hℓ hℓ1 hf hx hy

/-- Graph node GT-CT-AB3 (L.454): the uniform C¹ bound for F, using the
vertex derivative 2f′(0) and the β-Hölder estimate. -/
theorem gtCtAb3_ckNorm {α ℓ : ℝ} (hα : 1/2 < α ∧ α < 1)
    (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) {f : ℝ → ℝ} (hf : MemC1Holder α ℓ f) :
    ckNorm 1 ℓ (abelInverse ℓ f) ≤ 3 * ckNorm 1 ℓ f +
      gtCtAb3CH α * holderSemi α ℓ (derivWithin f (Icc 0 ℓ)) := by
  let N := ckNorm 1 ℓ f
  let S := holderSemi α ℓ (derivWithin f (Icc 0 ℓ))
  have hN : 0 ≤ N := ckNorm_nonneg
  have hS : 0 ≤ S := Real.sSup_nonneg (by rintro r ⟨x, -, y, -, -, rfl⟩; positivity)
  have hH : 0 ≤ gtCtAb3CH α := gtCtAb3CH_nonneg hα
  have hβ : 0 < α-1/2 := by linarith [hα.1]
  have hf0 : ∀ x ∈ Icc 0 ℓ, |f x| ≤ N := fun x hx => by
    simpa only [iteratedDerivWithin_zero] using abs_le_ckNorm (j := 0) hf.1 (by norm_num) hx
  have hf1 : ∀ x ∈ Icc 0 ℓ, |derivWithin f (Icc 0 ℓ) x| ≤ N := fun x hx => by
    simpa only [iteratedDerivWithin_one] using abs_le_ckNorm (j := 1) hf.1 le_rfl hx
  have hF0 := gtCtAb2_supBound_C0 hℓ hℓ1 hf.1 hf0 hf1
  have hde := (gtCtAb3_C1 hα hℓ hℓ1 hf).2.2
  apply ckNorm_le (show 0 ≤ 3*N + gtCtAb3CH α*S by positivity)
  intro j hj x hx
  interval_cases j
  · rw [iteratedDerivWithin_zero]
    exact (hF0 x hx).trans (by linarith [mul_nonneg hH hS])
  · rw [iteratedDerivWithin_one, hde x hx]
    have hb := gtCtAb3_M1_holder hα hℓ hℓ1 hf hx ⟨le_rfl, hℓ.le⟩
    rw [gtCtAb3_M1_zero, sub_zero, abs_of_nonneg hx.1] at hb
    have hp : x ^ (α-1/2) ≤ 1 := Real.rpow_le_one hx.1 (hx.2.trans hℓ1) hβ.le
    have hq0 := hf1 0 ⟨le_rfl, hℓ.le⟩
    have ht := abs_sub_le (abelM1 (derivWithin f (Icc 0 ℓ)) x)
      (2 * derivWithin f (Icc 0 ℓ) 0) 0
    simp only [sub_zero, abs_mul, abs_two] at ht
    have hsp : gtCtAb3CH α * S * x ^ (α-1/2) ≤ gtCtAb3CH α * S :=
      mul_le_of_le_one_right (mul_nonneg hH hS) hp
    change |abelM1 (derivWithin f (Icc 0 ℓ)) x| ≤ 3*N + gtCtAb3CH α*S
    change |abelM1 (derivWithin f (Icc 0 ℓ)) x - 2 * derivWithin f (Icc 0 ℓ) 0| ≤
      gtCtAb3CH α * S * x ^ (α-1/2) at hb
    linarith


/-- Graph node GT-CT-AB3 (L.454): the function F itself has a bounded
β-Hölder seminorm on every short interval. -/
theorem gtCtAb3_function_holder {α ℓ : ℝ} (hα : 1/2 < α ∧ α < 1)
    (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) {f : ℝ → ℝ} (hf : MemC1Holder α ℓ f) :
    BddAbove (holderSet (α-1/2) ℓ (abelInverse ℓ f)) ∧
      holderSemi (α-1/2) ℓ (abelInverse ℓ f) ≤
        3 * ckNorm 1 ℓ f + gtCtAb3CH α * holderSemi α ℓ (derivWithin f (Icc 0 ℓ)) := by
  have hF := (gtCtAb3_C1 hα hℓ hℓ1 hf).1
  have hck := gtCtAb3_ckNorm hα hℓ hℓ1 hf
  have hN : 0 ≤ ckNorm 1 ℓ f := ckNorm_nonneg
  have hS : 0 ≤ holderSemi α ℓ (derivWithin f (Icc 0 ℓ)) :=
    Real.sSup_nonneg (by rintro r ⟨x, -, y, -, -, rfl⟩; positivity)
  have hH := gtCtAb3CH_nonneg hα
  apply holder_semi_le (by positivity)
  intro x hx y hy
  have hb : |abelInverse ℓ f x - abelInverse ℓ f y| ≤
      ckNorm 1 ℓ (abelInverse ℓ f) * |x-y| := by
    simpa only [iteratedDerivWithin_zero] using
      abs_sub_iter_le hF hℓ (j := 0) (by norm_num)
        (fun t ht => abs_le_ckNorm (j := 1) hF le_rfl ht) hx hy
  have hd1 : |x-y| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have hp : |x-y| ≤ |x-y| ^ (α-1/2) := by
    by_cases hd : x = y
    · subst y; simp only [sub_self, abs_zero]; positivity
    have hp := Real.rpow_le_rpow_of_exponent_ge
      (abs_pos.mpr (sub_ne_zero.mpr hd)) hd1 (show α-1/2 ≤ 1 by linarith [hα.2])
    simpa only [Real.rpow_one] using hp
  exact hb.trans ((mul_le_mul_of_nonneg_left hp ckNorm_nonneg).trans
    (mul_le_mul_of_nonneg_right hck (Real.rpow_nonneg (abs_nonneg _) _)))

/-- The uniform C(α) in, with the length cap
of. The formula involves α alone. -/
noncomputable def gtCtAb3C (α : ℝ) : ℝ := 3 + 2 * gtCtAb3CH α

/-- Graph node GT-CT-AB3 (L.454): the full C¹,β norm estimate. -/
theorem gtCtAb3_normBound {α ℓ : ℝ} (hα : 1/2 < α ∧ α < 1)
    (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) {f : ℝ → ℝ} (hf : MemC1Holder α ℓ f) :
    c1HolderNorm (α-1/2) ℓ (abelInverse ℓ f) ≤
      gtCtAb3C α * (ckNorm 1 ℓ f + holderSemi α ℓ (derivWithin f (Icc 0 ℓ))) := by
  have hck := gtCtAb3_ckNorm hα hℓ hℓ1 hf
  have hder := (gtCtAb3_derivative_holder hα hℓ hℓ1 hf).2
  have hN : 0 ≤ ckNorm 1 ℓ f := ckNorm_nonneg
  have hS : 0 ≤ holderSemi α ℓ (derivWithin f (Icc 0 ℓ)) :=
    Real.sSup_nonneg (by rintro r ⟨x, -, y, -, -, rfl⟩; positivity)
  have hH := gtCtAb3CH_nonneg hα
  dsimp only [c1HolderNorm, gtCtAb3C]
  nlinarith [mul_nonneg hH hN]

/-- Graph node GT-CT-AB3, full node as
amended by: for each α ∈ (1/2,1), a positive C(α) works uniformly
for every 0 < ℓ ≤ 1. C¹,α data give C¹,β Abel inverses, β = α-1/2,
with the exact M₁ derivative formula on [0,ℓ], F(0) = f(0), F′(0) = 2f′(0),
the derivative and function Hölder bounds, and the C¹,β norm bound.
No regularity or estimate is assumed beyond the amended node contract. -/
theorem gtCtAb3 (α : ℝ) (hα : 1/2 < α ∧ α < 1) :
    ∃ C > 0, ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ 1 → ∀ f : ℝ → ℝ, MemC1Holder α ℓ f →
      MemC1Holder (α-1/2) ℓ (abelInverse ℓ f) ∧
      (∀ τ ∈ Icc 0 ℓ, HasDerivWithinAt (abelInverse ℓ f)
        (abelM1 (derivWithin f (Icc 0 ℓ)) τ) (Icc 0 ℓ) τ) ∧
      (∀ τ ∈ Icc 0 ℓ, derivWithin (abelInverse ℓ f) (Icc 0 ℓ) τ =
        abelM1 (derivWithin f (Icc 0 ℓ)) τ) ∧
      abelInverse ℓ f 0 = f 0 ∧
      derivWithin (abelInverse ℓ f) (Icc 0 ℓ) 0 = 2 * derivWithin f (Icc 0 ℓ) 0 ∧
      holderSemi (α-1/2) ℓ (derivWithin (abelInverse ℓ f) (Icc 0 ℓ)) ≤
        gtCtAb3CH α * holderSemi α ℓ (derivWithin f (Icc 0 ℓ)) ∧
      (BddAbove (holderSet (α-1/2) ℓ (abelInverse ℓ f)) ∧
        holderSemi (α-1/2) ℓ (abelInverse ℓ f) ≤
          C * (ckNorm 1 ℓ f + holderSemi α ℓ (derivWithin f (Icc 0 ℓ)))) ∧
      c1HolderNorm (α-1/2) ℓ (abelInverse ℓ f) ≤
        C * (ckNorm 1 ℓ f + holderSemi α ℓ (derivWithin f (Icc 0 ℓ))) := by
  refine ⟨gtCtAb3C α, by dsimp [gtCtAb3C]; linarith [gtCtAb3CH_nonneg hα], ?_⟩
  intro ℓ hℓ hℓ1 f hf
  obtain ⟨hC1, hd, he⟩ := gtCtAb3_C1 hα hℓ hℓ1 hf
  obtain ⟨hdb, hds⟩ := gtCtAb3_derivative_holder hα hℓ hℓ1 hf
  obtain ⟨hfb, hfs⟩ := gtCtAb3_function_holder hα hℓ hℓ1 hf
  refine ⟨⟨hC1, hdb⟩, hd, he, gtCtAb3_value_zero ℓ f, ?_, hds, ⟨hfb, ?_⟩,
    gtCtAb3_normBound hα hℓ hℓ1 hf⟩
  · rw [he 0 ⟨le_rfl, hℓ.le⟩, gtCtAb3_M1_zero]
  · have hN : 0 ≤ ckNorm 1 ℓ f := ckNorm_nonneg
    have hS : 0 ≤ holderSemi α ℓ (derivWithin f (Icc 0 ℓ)) :=
      Real.sSup_nonneg (by rintro r ⟨x, -, y, -, -, rfl⟩; positivity)
    have hH := gtCtAb3CH_nonneg hα
    dsimp only [gtCtAb3C]
    nlinarith [mul_nonneg hH hN, mul_nonneg hH hS]

end CriticalCollapse.Ab3Full

module

public import CriticalCollapse.Proofs.Flat.AB2Main

/-!
# GT-CT-AB2, step 6: the Hölder bound `[F″]_β ≤ C_𝔐[f]_𝒴`

Source: L.419 (constant `C_𝔐`) and L.440–444 (step 6).
-/

@[expose] public section

namespace CriticalCollapse.Flat

open Real Set MeasureTheory intervalIntegral Filter Topology YClass CriticalCollapse.Abel
  CriticalCollapse.Abel2

/-- `C_𝔐 := 2^{1+β}C_a + 3c₂ + 1/β + 2`, `β = α − 1/2`. -/
noncomputable def gtCtAb2CM (α : ℝ) : ℝ :=
  (2 : ℝ) ^ (1 + (α - 1 / 2)) * gtCtAb2Ca α + 3 * yc2 α + 1 / (α - 1 / 2) + 2

/-- Integrability of the Marchaud-type integrand `x(q(τ) − q(τx))(1−x)^{−3/2}` on `[0,1]`
(from GT-CT-AB1 after the substitution `σ = τx`). -/
lemma gtCtAb2_K1_integrable {α ℓ : ℝ} (hα : 1 / 2 < α ∧ α < 1) (hℓ1 : ℓ ≤ 1) {f : ℝ → ℝ}
    (hf : MemY α ℓ f) {τ : ℝ} (hτ : τ ∈ Ioc 0 ℓ) :
    IntervalIntegrable (fun x => x * (iteratedDerivWithin 2 f (Icc 0 ℓ) τ -
      iteratedDerivWithin 2 f (Icc 0 ℓ) (τ * x)) * (1 - x) ^ (-(3 / 2 : ℝ))) volume 0 1 := by
  set q := iteratedDerivWithin 2 f (Icc 0 ℓ)
  have hτ0 : 0 < τ := hτ.1
  set h : ℝ → ℝ := fun σ => σ * q σ with hhdef
  have hH : ∃ C, ∀ x ∈ Icc 0 ℓ, ∀ y ∈ Icc 0 ℓ, |h x - h y| ≤ C * |x - y| ^ α := by
    obtain ⟨C, -, hC⟩ := gtCtAb2_scaledSecondHolder hα hℓ1 hf
    exact ⟨C, hC⟩
  obtain ⟨-, -, -, hIint⟩ := gtCtAb1_marchaud hα.1 hH
  set Φ : ℝ → ℝ := fun σ => (h τ - h σ) * (τ - σ) ^ (-(3 / 2 : ℝ)) with hΦ
  set Ψ : ℝ → ℝ := fun x => (q τ - x * q (τ * x)) * (1 - x) ^ (-(3 / 2 : ℝ)) with hΨ
  have hab : τ ^ (1 / 2 : ℝ) * τ ^ (-(1 / 2 : ℝ)) = 1 := rpow_half_mul_rpow_neg_half hτ0
  have hc : τ * τ ^ (-(3 / 2 : ℝ)) = τ ^ (-(1 / 2 : ℝ)) := by
    have := Real.rpow_add hτ0 1 (-(3 / 2 : ℝ))
    rw [Real.rpow_one] at this
    rw [← this]; norm_num
  have hΦΨ : ∀ x ∈ Icc (0 : ℝ) 1, Φ (τ * x) = τ ^ (-(1 / 2 : ℝ)) * Ψ x := by
    intro x hx
    simp only [hΦ, hΨ, hhdef]
    rw [show τ - τ * x = τ * (1 - x) by ring, Real.mul_rpow hτ0.le (by linarith [hx.2])]
    rw [← hc]; ring
  have hΨint : IntervalIntegrable Ψ volume 0 1 := by
    have hΦi := (hIint τ hτ).comp_mul_left (c := τ)
    simp only [zero_div, div_self hτ0.ne'] at hΦi
    have hΦi' : IntervalIntegrable (fun x => τ ^ (1 / 2 : ℝ) * Φ (τ * x)) volume 0 1 :=
      hΦi.const_mul _
    refine hΦi'.congr ?_
    intro x hx
    rw [uIoc_of_le zero_le_one] at hx
    show τ ^ (1 / 2 : ℝ) * Φ (τ * x) = Ψ x
    rw [hΦΨ x ⟨hx.1.le, hx.2⟩, ← mul_assoc, hab, one_mul]
  have hkint : IntervalIntegrable (fun x => q τ * (1 - x) ^ (-(1 / 2 : ℝ))) volume 0 1 :=
    intervalIntegrable_one_sub_rpow.const_mul (q τ)
  refine (hΨint.sub hkint).congr ?_
  intro x hx
  rw [uIoc_of_le zero_le_one] at hx
  show Ψ x - q τ * (1 - x) ^ (-(1 / 2 : ℝ)) =
    x * (q τ - q (τ * x)) * (1 - x) ^ (-(3 / 2 : ℝ))
  simp only [hΨ]
  rcases hx.2.lt_or_eq with hx1 | hx1
  · have hpos : 0 < 1 - x := by linarith
    have e : (1 - x) ^ (-(1 / 2 : ℝ)) = (1 - x) * (1 - x) ^ (-(3 / 2 : ℝ)) := by
      have := Real.rpow_add hpos 1 (-(3 / 2 : ℝ))
      rw [Real.rpow_one] at this
      rw [← this]; norm_num
    rw [e]; ring
  · subst hx1
    simp [Real.zero_rpow (show (-(3 / 2 : ℝ)) ≠ 0 by norm_num)]

/-- The weighted `𝒴`-bound at base `τ`: `|q(τ) − q(τx)| ≤ [f]_𝒴 τ^β (1−x)^α` for
`1/2 ≤ x < 1`. -/
lemma gtCtAb2_wq_bound {α ℓ : ℝ} (hα : 1 / 2 < α ∧ α < 1) {f : ℝ → ℝ} (hf : MemY α ℓ f)
    {τ x : ℝ} (hτ : τ ∈ Ioc 0 ℓ) (hx1 : 1 / 2 ≤ x) (hx2 : x < 1) :
    |iteratedDerivWithin 2 f (Icc 0 ℓ) τ - iteratedDerivWithin 2 f (Icc 0 ℓ) (τ * x)| ≤
      ySemi α ℓ f * τ ^ (α - 1 / 2) * (1 - x) ^ α := by
  set q := iteratedDerivWithin 2 f (Icc 0 ℓ)
  set S := ySemi α ℓ f
  have hτ0 : 0 < τ := hτ.1
  have hpos : 0 < 1 - x := by linarith
  have hd : |τ - τ * x| = τ * (1 - x) := by
    rw [show τ - τ * x = τ * (1 - x) by ring, abs_of_pos (mul_pos hτ0 hpos)]
  have hy0 : 0 ≤ τ * x := mul_nonneg hτ0.le (by linarith)
  have hyl : τ * x ≤ ℓ := by nlinarith [hτ.2]
  have hw := le_wSemi (m := 2) (α := α) (ℓ := ℓ) (f := f) (x := τ) (y := τ * x) hf.2 hτ0 hτ.2
    hy0 hyl
    (by rw [hd]; exact mul_pos hτ0 hpos) (by rw [hd]; nlinarith)
  rw [hd] at hw
  change τ ^ (1 / 2 : ℝ) * |q τ - q (τ * x)| ≤ S * (τ * (1 - x)) ^ α at hw
  have hτh : 0 < τ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hτ0 _
  rw [Real.mul_rpow hτ0.le hpos.le] at hw
  have e : τ ^ α = τ ^ (1 / 2 : ℝ) * τ ^ (α - 1 / 2) := by
    rw [← Real.rpow_add hτ0]; congr 1; ring
  rw [e] at hw
  have : τ ^ (1 / 2 : ℝ) * |q τ - q (τ * x)| ≤
      τ ^ (1 / 2 : ℝ) * (S * τ ^ (α - 1 / 2) * (1 - x) ^ α) := by linarith
  exact le_of_mul_le_mul_left this hτh

/-- `∫_{1−ε}^1 (1−x)^{β−1} dx = ε^β/β`. -/
lemma integral_one_sub_rpow_near {β ε : ℝ} (hβ : 0 < β) :
    ∫ x in (1 - ε)..1, (1 - x) ^ (β - 1) = ε ^ β / β := by
  have h := intervalIntegral.integral_comp_sub_left
    (fun u : ℝ => u ^ (β - 1)) (a := 1 - ε) (b := 1) 1
  rw [h, show (1 : ℝ) - 1 = 0 by ring, show (1 : ℝ) - (1 - ε) = ε by ring,
    integral_rpow (Or.inl (by linarith))]
  rw [show β - 1 + 1 = β by ring, Real.zero_rpow hβ.ne', sub_zero]

lemma intervalIntegrable_one_sub_rpow_near {β ε : ℝ} (hβ : 0 < β) :
    IntervalIntegrable (fun x : ℝ => (1 - x) ^ (β - 1)) volume (1 - ε) 1 := by
  have h : IntervalIntegrable (fun u : ℝ => u ^ (β - 1)) volume (1 - 1) (1 - (1 - ε)) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have := (h.comp_sub_left 1).symm
  simpa using this

/-- `∫_0^{1−ε} (1−x)^{−3/2} dx ≤ 2ε^{−1/2}` for `0 < ε ≤ 1`. -/
lemma integral_one_sub_rpow_far {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∫ x in (0 : ℝ)..(1 - ε), (1 - x) ^ (-(3 / 2 : ℝ)) ≤ 2 * ε ^ (-(1 / 2 : ℝ)) := by
  have h := intervalIntegral.integral_comp_sub_left
    (fun u : ℝ => u ^ (-(3 / 2 : ℝ))) (a := 0) (b := 1 - ε) 1
  rw [h, show (1 : ℝ) - (1 - ε) = ε by ring, show (1 : ℝ) - 0 = 1 by ring]
  rw [integral_rpow (Or.inr ⟨by norm_num, fun h0 => by
    rw [uIcc_of_le hε1] at h0; linarith [h0.1]⟩)]
  rw [show -(3 / 2 : ℝ) + 1 = -(1 / 2) by norm_num, Real.one_rpow]
  have : 0 < ε ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hε _
  linarith

/-- GT-CT-AB2 step 6, far case `τ₂ ≤ 2(τ₂−τ₁)`. -/
lemma gtCtAb2_holder_farCase {α ℓ : ℝ} (hα : 1 / 2 < α ∧ α < 1) (hℓ : 0 < ℓ) (_hℓ1 : ℓ ≤ 1)
    {f : ℝ → ℝ} (hf : MemY α ℓ f) {τ₁ τ₂ : ℝ} (h1 : 0 ≤ τ₁) (h12 : τ₁ < τ₂) (h2 : τ₂ ≤ ℓ)
    (hfar : τ₂ ≤ 2 * (τ₂ - τ₁)) :
    |gtCtAb2M (iteratedDerivWithin 2 f (Icc 0 ℓ)) τ₂ -
        gtCtAb2M (iteratedDerivWithin 2 f (Icc 0 ℓ)) τ₁| ≤
      gtCtAb2CM α * ySemi α ℓ f * (τ₂ - τ₁) ^ (α - 1 / 2) := by
  set q := iteratedDerivWithin 2 f (Icc 0 ℓ) with hqdef
  set S := ySemi α ℓ f
  set β := α - 1 / 2 with hβdef
  set Ca := gtCtAb2Ca α
  set c2 := yc2 α
  set d := τ₂ - τ₁ with hddef
  have hβ : 0 < β := by rw [hβdef]; linarith [hα.1]
  have hS : 0 ≤ S := ySemi_nonneg
  have hc1 : 0 ≤ yc1 α := yc1_nonneg hα.1
  have hc2 : 0 ≤ c2 := zero_le_one.trans one_le_yc2
  have hCa : 0 ≤ Ca := by show 0 ≤ gtCtAb2Ca α; unfold gtCtAb2Ca; positivity
  have hd0 : 0 < d := by rw [hddef]; linarith
  have hτ2 : 0 < τ₂ := by linarith
  have hdβ : 0 ≤ d ^ β := Real.rpow_nonneg hd0.le _
  have hI1 : τ₁ ∈ Icc 0 ℓ := ⟨h1, by linarith⟩
  have hI2 : τ₂ ∈ Icc 0 ℓ := ⟨hτ2.le, h2⟩
  have hCM : gtCtAb2CM α = (2 : ℝ) ^ (1 + β) * Ca + 3 * c2 + 1 / β + 2 := rfl
  have h2pow : 0 ≤ (2 : ℝ) ^ (1 + β) := Real.rpow_nonneg (by norm_num) _
  have v1 := gtCtAb2_vertexBound hα hℓ hf hI1
  have v2 := gtCtAb2_vertexBound hα hℓ hf hI2
  have hp1 : τ₁ ^ β ≤ τ₂ ^ β := Real.rpow_le_rpow h1 h12.le hβ.le
  have hp2 : τ₂ ^ β ≤ (2 * d) ^ β := Real.rpow_le_rpow hτ2.le hfar hβ.le
  have hp3 : (2 * d) ^ β = (2 : ℝ) ^ β * d ^ β := Real.mul_rpow (by norm_num) hd0.le
  have hp4 : (2 : ℝ) ^ (1 + β) = 2 * (2 : ℝ) ^ β := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one]
  have hCaS : 0 ≤ Ca * S := mul_nonneg hCa hS
  have key : |gtCtAb2M q τ₂ - gtCtAb2M q τ₁| ≤ (2 : ℝ) ^ (1 + β) * Ca * S * d ^ β := by
    have t := abs_sub_le (gtCtAb2M q τ₂) ((8 / 3) * q 0) (gtCtAb2M q τ₁)
    rw [abs_sub_comm ((8 / 3) * q 0)] at t
    have e1 : Ca * S * τ₁ ^ β ≤ Ca * S * τ₂ ^ β := mul_le_mul_of_nonneg_left hp1 hCaS
    have e2 : Ca * S * τ₂ ^ β ≤ Ca * S * ((2 : ℝ) ^ β * d ^ β) := by
      rw [← hp3]; exact mul_le_mul_of_nonneg_left hp2 hCaS
    rw [hp4]
    nlinarith
  rw [hCM]
  have hrest : 0 ≤ (3 * c2 + 1 / β + 2) * S * d ^ β := by positivity
  nlinarith

/-- GT-CT-AB2 step 6, term (B). -/
lemma gtCtAb2_holder_termB {α ℓ : ℝ} (hα : 1 / 2 < α ∧ α < 1) (hℓ : 0 < ℓ) (_hℓ1 : ℓ ≤ 1)
    {f : ℝ → ℝ} (hf : MemY α ℓ f) {τ₁ τ₂ : ℝ} (h1 : 0 ≤ τ₁) (h12 : τ₁ < τ₂) (h2 : τ₂ ≤ ℓ)
    (hnear : 2 * (τ₂ - τ₁) < τ₂) :
    |(∫ x in (0 : ℝ)..1, x * iteratedDerivWithin 2 f (Icc 0 ℓ) (τ₂ * x) *
          (1 - x) ^ (-(1 / 2 : ℝ))) -
        ∫ x in (0 : ℝ)..1, x * iteratedDerivWithin 2 f (Icc 0 ℓ) (τ₁ * x) *
          (1 - x) ^ (-(1 / 2 : ℝ))| ≤
      (4 / 3) * (yc2 α * ySemi α ℓ f * (τ₂ - τ₁) ^ (α - 1 / 2)) := by
  set q := iteratedDerivWithin 2 f (Icc 0 ℓ) with hqdef
  set S := ySemi α ℓ f
  set β := α - 1 / 2 with hβdef
  set Ca := gtCtAb2Ca α
  set c2 := yc2 α
  set d := τ₂ - τ₁ with hddef
  have hβ : 0 < β := by rw [hβdef]; linarith [hα.1]
  have hS : 0 ≤ S := ySemi_nonneg
  have hc1 : 0 ≤ yc1 α := yc1_nonneg hα.1
  have hc2 : 0 ≤ c2 := zero_le_one.trans one_le_yc2
  have hCa : 0 ≤ Ca := by show 0 ≤ gtCtAb2Ca α; unfold gtCtAb2Ca; positivity
  have hd0 : 0 < d := by rw [hddef]; linarith
  have hτ2 : 0 < τ₂ := by linarith
  have hdβ : 0 ≤ d ^ β := Real.rpow_nonneg hd0.le _
  have hI1 : τ₁ ∈ Icc 0 ℓ := ⟨h1, by linarith⟩
  have hI2 : τ₂ ∈ Icc 0 ℓ := ⟨hτ2.le, h2⟩
  have hCM : gtCtAb2CM α = (2 : ℝ) ^ (1 + β) * Ca + 3 * c2 + 1 / β + 2 := rfl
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
    have h2 := hf.1.continuousOn_iteratedDerivWithin (m := 2) le_rfl hU
    simpa [hqdef] using h2
  have hqτx : ∀ τ ∈ Icc 0 ℓ, ContinuousOn (fun x => q (τ * x)) (uIcc (0 : ℝ) 1) := by
    intro τ hτ
    refine hqc.comp (by fun_prop) (fun x hx => hmem τ hτ x ?_)
    rwa [uIcc_of_le zero_le_one] at hx
  have hY2 : ∀ x ∈ Icc 0 ℓ, ∀ y ∈ Icc 0 ℓ, |q x - q y| ≤ c2 * S * |x - y| ^ β :=
    fun x hx y hy => gtCtY1_holder hα hf hx hy
  -- term (B)
  have hk : IntervalIntegrable (fun x : ℝ => (1 - x) ^ (-(1 / 2 : ℝ))) volume 0 1 :=
    intervalIntegrable_one_sub_rpow
  have hxk : IntervalIntegrable (fun x : ℝ => x * (1 - x) ^ (-(1 / 2 : ℝ))) volume 0 1 :=
    hk.continuousOn_mul (by fun_prop)
  have hG2i : ∀ τ ∈ Icc 0 ℓ,
      IntervalIntegrable (fun x => x * q (τ * x) * (1 - x) ^ (-(1 / 2 : ℝ))) volume 0 1 :=
    fun τ hτ => hk.continuousOn_mul (f := fun x => (1 - x) ^ (-(1 / 2 : ℝ)))
      (g := fun x => x * q (τ * x)) (continuousOn_id.mul (hqτx τ hτ))
  set G2 : ℝ → ℝ := fun τ => ∫ x in (0 : ℝ)..1, x * q (τ * x) * (1 - x) ^ (-(1 / 2 : ℝ))
  have hB : |G2 τ₂ - G2 τ₁| ≤ (4 / 3) * (c2 * S * d ^ β) := by
    have e : G2 τ₂ - G2 τ₁ =
        ∫ x in (0 : ℝ)..1, x * (q (τ₂ * x) - q (τ₁ * x)) * (1 - x) ^ (-(1 / 2 : ℝ)) := by
      simp only [G2]
      rw [← intervalIntegral.integral_sub (hG2i τ₂ hI2) (hG2i τ₁ hI1)]
      refine intervalIntegral.integral_congr fun x _ => ?_
      ring
    rw [e]
    have hb := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) zero_le_one
      (f := fun x => x * (q (τ₂ * x) - q (τ₁ * x)) * (1 - x) ^ (-(1 / 2 : ℝ)))
      (g := fun x => (c2 * S * d ^ β) * (x * (1 - x) ^ (-(1 / 2 : ℝ))))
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
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hx.1.le, abs_of_nonneg hk0]
        calc x * |q (τ₂ * x) - q (τ₁ * x)| * (1 - x) ^ (-(1 / 2 : ℝ))
            ≤ x * (c2 * S * d ^ β) * (1 - x) ^ (-(1 / 2 : ℝ)) := by
              gcongr; exact hx.1.le
          _ = _ := by ring)
      (hxk.const_mul _)
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, integral_x_kernel] at hb
    linarith
  exact hB

/-- GT-CT-AB2 step 6, term (C) near `x = 1`. -/
lemma gtCtAb2_holder_nearPiece {α ℓ : ℝ} (hα : 1 / 2 < α ∧ α < 1) (hℓ : 0 < ℓ) (_hℓ1 : ℓ ≤ 1)
    {f : ℝ → ℝ} (hf : MemY α ℓ f) {τ₁ τ₂ : ℝ} (h1 : 0 ≤ τ₁) (h12 : τ₁ < τ₂) (h2 : τ₂ ≤ ℓ)
    (hnear : 2 * (τ₂ - τ₁) < τ₂) :
    |∫ x in (1 - (τ₂ - τ₁) / τ₂)..1, (x * (iteratedDerivWithin 2 f (Icc 0 ℓ) τ₂ - iteratedDerivWithin 2 f (Icc 0 ℓ) (τ₂ * x)) *
          (1 - x) ^ (-(3 / 2 : ℝ)) -
        x * (iteratedDerivWithin 2 f (Icc 0 ℓ) τ₁ - iteratedDerivWithin 2 f (Icc 0 ℓ) (τ₁ * x)) *
          (1 - x) ^ (-(3 / 2 : ℝ)))| ≤
      2 * ySemi α ℓ f * (τ₂ - τ₁) ^ (α - 1 / 2) / (α - 1 / 2) := by
  set q := iteratedDerivWithin 2 f (Icc 0 ℓ) with hqdef
  set S := ySemi α ℓ f
  set β := α - 1 / 2 with hβdef
  set Ca := gtCtAb2Ca α
  set c2 := yc2 α
  set d := τ₂ - τ₁ with hddef
  have hβ : 0 < β := by rw [hβdef]; linarith [hα.1]
  have hS : 0 ≤ S := ySemi_nonneg
  have hc1 : 0 ≤ yc1 α := yc1_nonneg hα.1
  have hc2 : 0 ≤ c2 := zero_le_one.trans one_le_yc2
  have hCa : 0 ≤ Ca := by show 0 ≤ gtCtAb2Ca α; unfold gtCtAb2Ca; positivity
  have hd0 : 0 < d := by rw [hddef]; linarith
  have hτ2 : 0 < τ₂ := by linarith
  have hdβ : 0 ≤ d ^ β := Real.rpow_nonneg hd0.le _
  have hI1 : τ₁ ∈ Icc 0 ℓ := ⟨h1, by linarith⟩
  have hI2 : τ₂ ∈ Icc 0 ℓ := ⟨hτ2.le, h2⟩
  have hCM : gtCtAb2CM α = (2 : ℝ) ^ (1 + β) * Ca + 3 * c2 + 1 / β + 2 := rfl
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
    have h2 := hf.1.continuousOn_iteratedDerivWithin (m := 2) le_rfl hU
    simpa [hqdef] using h2
  have hqτx : ∀ τ ∈ Icc 0 ℓ, ContinuousOn (fun x => q (τ * x)) (uIcc (0 : ℝ) 1) := by
    intro τ hτ
    refine hqc.comp (by fun_prop) (fun x hx => hmem τ hτ x ?_)
    rwa [uIcc_of_le zero_le_one] at hx
  have hY2 : ∀ x ∈ Icc 0 ℓ, ∀ y ∈ Icc 0 ℓ, |q x - q y| ≤ c2 * S * |x - y| ^ β :=
    fun x hx y hy => gtCtY1_holder hα hf hx hy
  set K1f : ℝ → ℝ → ℝ := fun τ x => x * (q τ - q (τ * x)) * (1 - x) ^ (-(3 / 2 : ℝ))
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
      have w2 := gtCtAb2_wq_bound hα hf ⟨hτ2, h2⟩ hxh hx1
      have w1 := gtCtAb2_wq_bound hα hf ⟨hτ1, by linarith⟩ hxh hx1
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
      have eD : D x = x * ((q τ₂ - q (τ₂ * x)) - (q τ₁ - q (τ₁ * x))) *
          (1 - x) ^ (-(3 / 2 : ℝ)) := by simp only [D, K1f]; ring
      rw [eD, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hx0, abs_of_nonneg hk0]
      calc x * |(q τ₂ - q (τ₂ * x)) - (q τ₁ - q (τ₁ * x))| * (1 - x) ^ (-(3 / 2 : ℝ))
          ≤ 1 * (2 * S * τ₂ ^ β * (1 - x) ^ α) * (1 - x) ^ (-(3 / 2 : ℝ)) := by
            gcongr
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

/-- GT-CT-AB2 step 6, term (C) away from `x = 1`. -/
lemma gtCtAb2_holder_farPiece {α ℓ : ℝ} (hα : 1 / 2 < α ∧ α < 1) (hℓ : 0 < ℓ) (_hℓ1 : ℓ ≤ 1)
    {f : ℝ → ℝ} (hf : MemY α ℓ f) {τ₁ τ₂ : ℝ} (h1 : 0 ≤ τ₁) (h12 : τ₁ < τ₂) (h2 : τ₂ ≤ ℓ)
    (hnear : 2 * (τ₂ - τ₁) < τ₂) :
    |∫ x in (0 : ℝ)..(1 - (τ₂ - τ₁) / τ₂), (x * (iteratedDerivWithin 2 f (Icc 0 ℓ) τ₂ - iteratedDerivWithin 2 f (Icc 0 ℓ) (τ₂ * x)) *
          (1 - x) ^ (-(3 / 2 : ℝ)) -
        x * (iteratedDerivWithin 2 f (Icc 0 ℓ) τ₁ - iteratedDerivWithin 2 f (Icc 0 ℓ) (τ₁ * x)) *
          (1 - x) ^ (-(3 / 2 : ℝ)))| ≤
      4 * ySemi α ℓ f * (τ₂ - τ₁) ^ (α - 1 / 2) := by
  set q := iteratedDerivWithin 2 f (Icc 0 ℓ) with hqdef
  set S := ySemi α ℓ f
  set β := α - 1 / 2 with hβdef
  set Ca := gtCtAb2Ca α
  set c2 := yc2 α
  set d := τ₂ - τ₁ with hddef
  have hβ : 0 < β := by rw [hβdef]; linarith [hα.1]
  have hS : 0 ≤ S := ySemi_nonneg
  have hc1 : 0 ≤ yc1 α := yc1_nonneg hα.1
  have hc2 : 0 ≤ c2 := zero_le_one.trans one_le_yc2
  have hCa : 0 ≤ Ca := by show 0 ≤ gtCtAb2Ca α; unfold gtCtAb2Ca; positivity
  have hd0 : 0 < d := by rw [hddef]; linarith
  have hτ2 : 0 < τ₂ := by linarith
  have hdβ : 0 ≤ d ^ β := Real.rpow_nonneg hd0.le _
  have hI1 : τ₁ ∈ Icc 0 ℓ := ⟨h1, by linarith⟩
  have hI2 : τ₂ ∈ Icc 0 ℓ := ⟨hτ2.le, h2⟩
  have hCM : gtCtAb2CM α = (2 : ℝ) ^ (1 + β) * Ca + 3 * c2 + 1 / β + 2 := rfl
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
    have h2 := hf.1.continuousOn_iteratedDerivWithin (m := 2) le_rfl hU
    simpa [hqdef] using h2
  have hqτx : ∀ τ ∈ Icc 0 ℓ, ContinuousOn (fun x => q (τ * x)) (uIcc (0 : ℝ) 1) := by
    intro τ hτ
    refine hqc.comp (by fun_prop) (fun x hx => hmem τ hτ x ?_)
    rwa [uIcc_of_le zero_le_one] at hx
  have hY2 : ∀ x ∈ Icc 0 ℓ, ∀ y ∈ Icc 0 ℓ, |q x - q y| ≤ c2 * S * |x - y| ^ β :=
    fun x hx y hy => gtCtY1_holder hα hf hx hy
  set K1f : ℝ → ℝ → ℝ := fun τ x => x * (q τ - q (τ * x)) * (1 - x) ^ (-(3 / 2 : ℝ))
  set D : ℝ → ℝ := fun x => K1f τ₂ x - K1f τ₁ x
  -- far piece
  have hτ2h : 0 < τ₂ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hτ2 _
  have hfirst : τ₂ ^ (1 / 2 : ℝ) * |q τ₂ - q τ₁| ≤ S * d ^ α := by
    have hdd : |τ₂ - τ₁| = d := abs_of_pos hd0
    have hw := le_wSemi (m := 2) (α := α) (ℓ := ℓ) (f := f) hf.2 hτ2 h2 h1 (by linarith)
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
      have hw := le_wSemi (m := 2) (α := α) (ℓ := ℓ) (f := f) hf.2 (mul_pos hτ2 hx0) hb2.2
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
    have eD : D x = x * ((q τ₂ - q (τ₂ * x)) - (q τ₁ - q (τ₁ * x))) *
        (1 - x) ^ (-(3 / 2 : ℝ)) := by simp only [D, K1f]; ring
    rw [eD, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hx0.le, abs_of_nonneg hk0]
    exact mul_le_mul_of_nonneg_right hsum' hk0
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

/-- Graph node GT-CT-AB2, step 6: for `0 ≤ τ₁ < τ₂ ≤ ℓ`,
`|𝔐[f″](τ₂) − 𝔐[f″](τ₁)| ≤ C_𝔐[f]_𝒴 (τ₂ − τ₁)^β`. -/
theorem gtCtAb2_M_holder {α ℓ : ℝ} (hα : 1 / 2 < α ∧ α < 1) (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1)
    {f : ℝ → ℝ} (hf : MemY α ℓ f) {τ₁ τ₂ : ℝ} (h1 : 0 ≤ τ₁) (h12 : τ₁ < τ₂) (h2 : τ₂ ≤ ℓ) :
    |gtCtAb2M (iteratedDerivWithin 2 f (Icc 0 ℓ)) τ₂ -
        gtCtAb2M (iteratedDerivWithin 2 f (Icc 0 ℓ)) τ₁| ≤
      gtCtAb2CM α * ySemi α ℓ f * (τ₂ - τ₁) ^ (α - 1 / 2) := by
  by_cases hfar0 : τ₂ ≤ 2 * (τ₂ - τ₁)
  · exact gtCtAb2_holder_farCase hα hℓ hℓ1 hf h1 h12 h2 hfar0
  have hnear0 : 2 * (τ₂ - τ₁) < τ₂ := lt_of_not_ge hfar0
  have hBl := gtCtAb2_holder_termB hα hℓ hℓ1 hf h1 h12 h2 hnear0
  have hNl := gtCtAb2_holder_nearPiece hα hℓ hℓ1 hf h1 h12 h2 hnear0
  have hFl := gtCtAb2_holder_farPiece hα hℓ hℓ1 hf h1 h12 h2 hnear0
  set q := iteratedDerivWithin 2 f (Icc 0 ℓ) with hqdef
  set S := ySemi α ℓ f
  set β := α - 1 / 2 with hβdef
  set Ca := gtCtAb2Ca α
  set c2 := yc2 α
  set d := τ₂ - τ₁ with hddef
  have hβ : 0 < β := by rw [hβdef]; linarith [hα.1]
  have hS : 0 ≤ S := ySemi_nonneg
  have hc1 : 0 ≤ yc1 α := yc1_nonneg hα.1
  have hc2 : 0 ≤ c2 := zero_le_one.trans one_le_yc2
  have hCa : 0 ≤ Ca := by show 0 ≤ gtCtAb2Ca α; unfold gtCtAb2Ca; positivity
  have hd0 : 0 < d := by rw [hddef]; linarith
  have hτ2 : 0 < τ₂ := by linarith
  have hdβ : 0 ≤ d ^ β := Real.rpow_nonneg hd0.le _
  have hI1 : τ₁ ∈ Icc 0 ℓ := ⟨h1, by linarith⟩
  have hI2 : τ₂ ∈ Icc 0 ℓ := ⟨hτ2.le, h2⟩
  have hCM : gtCtAb2CM α = (2 : ℝ) ^ (1 + β) * Ca + 3 * c2 + 1 / β + 2 := rfl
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
    have h2 := hf.1.continuousOn_iteratedDerivWithin (m := 2) le_rfl hU
    simpa [hqdef] using h2
  have hqτx : ∀ τ ∈ Icc 0 ℓ, ContinuousOn (fun x => q (τ * x)) (uIcc (0 : ℝ) 1) := by
    intro τ hτ
    refine hqc.comp (by fun_prop) (fun x hx => hmem τ hτ x ?_)
    rwa [uIcc_of_le zero_le_one] at hx
  have hY2 : ∀ x ∈ Icc 0 ℓ, ∀ y ∈ Icc 0 ℓ, |q x - q y| ≤ c2 * S * |x - y| ^ β :=
    fun x hx y hy => gtCtY1_holder hα hf hx hy
  -- term (A)
  have hA : |q τ₂ - q τ₁| ≤ c2 * S * d ^ β := by
    have := hY2 τ₂ hI2 τ₁ hI1
    rwa [abs_of_pos (by linarith : 0 < τ₂ - τ₁)] at this
  set G2 : ℝ → ℝ := fun τ => ∫ x in (0 : ℝ)..1, x * q (τ * x) * (1 - x) ^ (-(1 / 2 : ℝ))
  have hB : |G2 τ₂ - G2 τ₁| ≤ (4 / 3) * (c2 * S * d ^ β) := hBl
  -- term (C)
  set K1f : ℝ → ℝ → ℝ := fun τ x => x * (q τ - q (τ * x)) * (1 - x) ^ (-(3 / 2 : ℝ))
  have hK1i : ∀ τ ∈ Ioc 0 ℓ, IntervalIntegrable (K1f τ) volume 0 1 :=
    fun τ hτ => gtCtAb2_K1_integrable hα hℓ1 hf hτ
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
  have hMval : gtCtAb2M q τ₂ - gtCtAb2M q τ₁ =
      2 * (q τ₂ - q τ₁) + (1 / 2) * (G2 τ₂ - G2 τ₁) +
        (1 / 2) * ((∫ x in (0 : ℝ)..(1 - ε), D x) + ∫ x in (1 - ε)..1, D x) := by
    rw [← hKdiff]
    simp only [gtCtAb2M, hτ2.ne', hτ1.ne', ite_false, G2, K1f]
    ring
  rw [hMval]
  set Ia := ∫ x in (0 : ℝ)..(1 - ε), D x
  set Ib := ∫ x in (1 - ε)..1, D x
  have t1 := abs_add_le (2 * (q τ₂ - q τ₁) + (1 / 2) * (G2 τ₂ - G2 τ₁)) ((1 / 2) * (Ia + Ib))
  have t2 := abs_add_le (2 * (q τ₂ - q τ₁)) ((1 / 2) * (G2 τ₂ - G2 τ₁))
  have t3 := abs_add_le Ia Ib
  have e1 : |2 * (q τ₂ - q τ₁)| = 2 * |q τ₂ - q τ₁| := by rw [abs_mul, abs_two]
  have e2 : |(1 / 2 : ℝ) * (G2 τ₂ - G2 τ₁)| = (1 / 2) * |G2 τ₂ - G2 τ₁| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have e4 : |(1 / 2 : ℝ) * (Ia + Ib)| = (1 / 2) * |Ia + Ib| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hCaterm : 0 ≤ (2 : ℝ) ^ (1 + β) * Ca * S * d ^ β := by positivity
  rw [hCM]
  have hc2S : 0 ≤ c2 * S * d ^ β := by positivity
  calc |2 * (q τ₂ - q τ₁) + 1 / 2 * (G2 τ₂ - G2 τ₁) + 1 / 2 * (Ia + Ib)|
      ≤ 2 * |q τ₂ - q τ₁| + (1 / 2) * |G2 τ₂ - G2 τ₁| + (1 / 2) * (|Ia| + |Ib|) := by
        linarith
    _ ≤ 2 * (c2 * S * d ^ β) + (1 / 2) * ((4 / 3) * (c2 * S * d ^ β)) +
          (1 / 2) * (4 * S * d ^ β + 2 * S * d ^ β / β) := by linarith
    _ = ((2 : ℝ) ^ (1 + β) * Ca + 3 * c2 + 1 / β + 2) * S * d ^ β -
          ((2 : ℝ) ^ (1 + β) * Ca * S * d ^ β + (1 / 3) * (c2 * S * d ^ β)) := by ring
    _ ≤ ((2 : ℝ) ^ (1 + β) * Ca + 3 * c2 + 1 / β + 2) * S * d ^ β := by linarith

/-- Graph node GT-CT-AB2, Hölder clause: `[F″]_β ≤ C_𝔐[f]_𝒴`,

with `F″` the second within-domain derivative of `F = 𝔄⁻¹f` on `[0,ℓ]`. -/
theorem gtCtAb2_holderBound {α ℓ : ℝ} (hα : 1 / 2 < α ∧ α < 1) (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1)
    {f : ℝ → ℝ} (hf : MemY α ℓ f) :
    (∀ x ∈ Icc 0 ℓ, ∀ y ∈ Icc 0 ℓ,
      |iteratedDerivWithin 2 (abelInverse ℓ f) (Icc 0 ℓ) x -
          iteratedDerivWithin 2 (abelInverse ℓ f) (Icc 0 ℓ) y| ≤
        gtCtAb2CM α * ySemi α ℓ f * |x - y| ^ (α - 1 / 2)) ∧
      holderSemi (α - 1 / 2) ℓ (iteratedDerivWithin 2 (abelInverse ℓ f) (Icc 0 ℓ)) ≤
        gtCtAb2CM α * ySemi α ℓ f := by
  obtain ⟨-, hF2, -, -⟩ := gtCtAb2_C2 hα hℓ hℓ1 hf
  have hpt : ∀ x ∈ Icc 0 ℓ, ∀ y ∈ Icc 0 ℓ,
      |iteratedDerivWithin 2 (abelInverse ℓ f) (Icc 0 ℓ) x -
          iteratedDerivWithin 2 (abelInverse ℓ f) (Icc 0 ℓ) y| ≤
        gtCtAb2CM α * ySemi α ℓ f * |x - y| ^ (α - 1 / 2) := by
    intro x hx y hy
    rw [hF2 x hx, hF2 y hy]
    rcases lt_trichotomy x y with hxy | hxy | hxy
    · rw [abs_sub_comm, abs_sub_comm x y, abs_of_pos (by linarith : 0 < y - x)]
      exact gtCtAb2_M_holder hα hℓ hℓ1 hf hx.1 hxy hy.2
    · subst hxy
      have hβ : 0 < α - 1 / 2 := by linarith [hα.1]
      simp only [sub_self, abs_zero, Real.zero_rpow hβ.ne', mul_zero, le_refl]
    · rw [abs_of_pos (by linarith : 0 < x - y)]
      exact gtCtAb2_M_holder hα hℓ hℓ1 hf hy.1 hxy hx.2
  refine ⟨hpt, ?_⟩
  have hβ : 0 < α - 1 / 2 := by linarith [hα.1]
  have hCM0 : 0 ≤ gtCtAb2CM α * ySemi α ℓ f := by
    have hc2 : 0 ≤ yc2 α := zero_le_one.trans one_le_yc2
    have hCa : 0 ≤ gtCtAb2Ca α := by
      have hc1 : 0 ≤ yc1 α := yc1_nonneg hα.1
      unfold gtCtAb2Ca; positivity
    have : 0 ≤ gtCtAb2CM α := by unfold gtCtAb2CM; positivity
    exact mul_nonneg this ySemi_nonneg
  refine Real.sSup_le ?_ hCM0
  rintro r ⟨x, hx, y, hy, hne, rfl⟩
  have hpos : 0 < |x - y| ^ (α - 1 / 2) :=
    Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) _
  rw [div_le_iff₀ hpos]
  exact hpt x hx y hy

end CriticalCollapse.Flat

namespace CriticalCollapse.Flat

open Real Set YClass CriticalCollapse.Abel

/-- Graph node GT-CT-AB2: let `α ∈ (1/2,1)`, `β = α − 1/2`,
`f ∈ 𝒴_α([0,ℓ])` with `0 < ℓ ≤ 1`, and `F := 𝔄⁻¹f`. Then `F ∈ C²([0,ℓ])` and `F″ = 𝔐[f″]`
(with `𝔐[q](0) = (8/3)q(0)`); `|F″(τ) − (8/3)f″(0)| ≤ C_a[f]_𝒴 τ^β`; `[F″]_β ≤ C_𝔐[f]_𝒴`;
and `‖F‖_{C²} ≤ 4‖f‖_{C²} + C_a[f]_𝒴`, with `C_a = (8/3)c₁ + 2^{−1−β}/β + c₂/4` and
`C_𝔐 = 2^{1+β}C_a + 3c₂ + 1/β + 2`. -/
theorem gtCtAb2 {α ℓ : ℝ} (hα : 1 / 2 < α ∧ α < 1) (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1)
    {f : ℝ → ℝ} (hf : MemY α ℓ f) :
    ContDiffOn ℝ 2 (abelInverse ℓ f) (Icc 0 ℓ) ∧
      (∀ τ ∈ Icc 0 ℓ, iteratedDerivWithin 2 (abelInverse ℓ f) (Icc 0 ℓ) τ =
        gtCtAb2M (iteratedDerivWithin 2 f (Icc 0 ℓ)) τ) ∧
      (∀ τ ∈ Icc 0 ℓ, |iteratedDerivWithin 2 (abelInverse ℓ f) (Icc 0 ℓ) τ -
          (8 / 3) * iteratedDerivWithin 2 f (Icc 0 ℓ) 0| ≤
        gtCtAb2Ca α * ySemi α ℓ f * τ ^ (α - 1 / 2)) ∧
      holderSemi (α - 1 / 2) ℓ (iteratedDerivWithin 2 (abelInverse ℓ f) (Icc 0 ℓ)) ≤
        gtCtAb2CM α * ySemi α ℓ f ∧
      ckNorm 2 ℓ (abelInverse ℓ f) ≤ 4 * ckNorm 2 ℓ f + gtCtAb2Ca α * ySemi α ℓ f := by
  obtain ⟨h1, h2, h3, h4⟩ := gtCtAb2_C2 hα hℓ hℓ1 hf
  exact ⟨h1, h2, h3, (gtCtAb2_holderBound hα hℓ hℓ1 hf).2, h4⟩

end CriticalCollapse.Flat

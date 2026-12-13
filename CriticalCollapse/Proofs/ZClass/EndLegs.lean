module

public import CriticalCollapse.Proofs.ZClass.EndRegions

/-!
# The `t`-leg and the `ρ`-leg of C3X-END

For a globally `β`-Hölder continuous `G` (constant `g`), `β = α - 1/2`, `a ≤ 3`:
* `t`-leg: `|P(ρ,t+h) - P(ρ,t)| ≤ cT g ρ^{-1/2} |h|^α` for `|h| ≤ ρ`, `cT = 21/2 + 4/(1-α)`;
* `ρ`-leg: `|P(ρ',t) - P(ρ,t)| ≤ cR g ρ^{-1/2} (ρ'-ρ)^α` for `ρ ≤ ρ' ≤ 2ρ`, `cR = 9 + 5/(1-α)`;
where `P = halfAvg a G` is the one-sided average without the factor `1/π`.
(Source per-half constants with `1/π`: `3.31 + 1.28/(1-α)` and `2.85 + 1.6/(1-α)`.)
-/

@[expose] public section

namespace CriticalCollapse
namespace ZClass

open Set intervalIntegral MeasureTheory

/-- `t`-leg constant (one half, without `1/π`). -/
noncomputable def cT (α : ℝ) : ℝ := 21 / 2 + 4 / (1 - α)

/-- `ρ`-leg constant (one half, without `1/π`). -/
noncomputable def cR (α : ℝ) : ℝ := 9 + 5 / (1 - α)

section Legs

variable {a : ℕ} {G : ℝ → ℝ} {g α : ℝ}

/-! ### Crude bounds -/

lemma halfAvg_sub_eq_integral (hGc : Continuous G) (ρ t ρ' t' : ℝ) :
    halfAvg a G ρ' t' - halfAvg a G ρ t
      = ∫ s in (0 : ℝ)..1, ker a s * (G (t' + ρ' * s) - G (t + ρ * s)) := by
  unfold halfAvg
  rw [← intervalIntegral.integral_sub (intInt_ker_mul a (by fun_prop)) (intInt_ker_mul a (by fun_prop))]
  congr 1; ext s; ring

lemma abs_integral_ker_mul_le {φ : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ s ∈ Icc (0 : ℝ) 1, |φ s| ≤ C) :
    |∫ s in (0 : ℝ)..1, ker a s * φ s| ≤ Real.pi / 2 * C := by
  have hae : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Ioc (0 : ℝ) 1 → ‖ker a s * φ s‖ ≤ ker a s * C := by
    refine Filter.Eventually.of_forall fun s hs => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ker_nonneg a hs.1.le)]
    exact mul_le_mul_of_nonneg_left (hb s ⟨hs.1.le, hs.2⟩) (ker_nonneg a hs.1.le)
  have h := norm_integral_le_of_norm_le zero_le_one hae ((ker_intervalIntegrable a).mul_const C)
  rw [Real.norm_eq_abs, intervalIntegral.integral_mul_const] at h
  exact h.trans (mul_le_mul_of_nonneg_right (integral_ker_le a) hC)

/-- `|P(ρ',t') - P(ρ,t)| ≤ (π/2) C` if the integrands differ by at most `C`. -/
lemma halfAvg_sub_le (hGc : Continuous G) {ρ t ρ' t' C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ s ∈ Icc (0 : ℝ) 1, |G (t' + ρ' * s) - G (t + ρ * s)| ≤ C) :
    |halfAvg a G ρ' t' - halfAvg a G ρ t| ≤ Real.pi / 2 * C := by
  rw [halfAvg_sub_eq_integral hGc]; exact abs_integral_ker_mul_le hC hb

/-- `|P(ρ,t)| ≤ (π/2) S` if `|G| ≤ S` on the relevant points. -/
lemma halfAvg_abs_le {ρ t S : ℝ} (hS : 0 ≤ S)
    (hb : ∀ s ∈ Icc (0 : ℝ) 1, |G (t + ρ * s)| ≤ S) :
    |halfAvg a G ρ t| ≤ Real.pi / 2 * S :=
  abs_integral_ker_mul_le hS hb

/-- The trivial-case conversion: for `ρ/4 ≤ d`, `(π/2) g d^β ≤ 4 g ρ^{-1/2} d^{β+1/2}`. -/
lemma triv_conv {ρ d β : ℝ} (hρ : 0 < ρ) (hd : ρ / 4 ≤ d) (hg : 0 ≤ g) :
    Real.pi / 2 * (g * d ^ β) ≤ 4 * g * ρ ^ (-(1 / 2 : ℝ)) * d ^ (β + 1 / 2) := by
  have hd0 : 0 < d := by linarith
  rw [Real.rpow_add hd0, Real.rpow_neg hρ.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  have hsρ : 0 < Real.sqrt ρ := Real.sqrt_pos.2 hρ
  have hsd : Real.sqrt ρ ≤ 2 * Real.sqrt d := by
    have : Real.sqrt ρ ≤ Real.sqrt (4 * d) := Real.sqrt_le_sqrt (by linarith)
    rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at this
    exact this
  have hdb : 0 ≤ d ^ β := Real.rpow_nonneg hd0.le _
  have hpi : Real.pi / 2 ≤ 2 := by linarith [Real.pi_le_four]
  have key : 2 * (g * d ^ β) ≤ 4 * g * (Real.sqrt ρ)⁻¹ * (d ^ β * Real.sqrt d) := by
    rw [show 4 * g * (Real.sqrt ρ)⁻¹ * (d ^ β * Real.sqrt d)
      = 2 * (g * d ^ β) * ((2 * Real.sqrt d) / Real.sqrt ρ) by field_simp; ring]
    have : 1 ≤ (2 * Real.sqrt d) / Real.sqrt ρ := by rw [le_div_iff₀ hsρ]; linarith
    have h0 : 0 ≤ 2 * (g * d ^ β) := by positivity
    nlinarith
  have h0 : 0 ≤ g * d ^ β := by positivity
  nlinarith

lemma four_le_cT (hα1 : α < 1) : 4 ≤ cT α := by
  unfold cT; have : 0 < 4 / (1 - α) := div_pos (by norm_num) (by linarith); linarith

lemma four_le_cR (hα1 : α < 1) : 4 ≤ cR α := by
  unfold cR; have : 0 < 5 / (1 - α) := div_pos (by norm_num) (by linarith); linarith

/-! ### The `t`-leg, main case -/

lemma tleg_main (hGc : Continuous G) (hG : ∀ u v, |G u - G v| ≤ g * |u - v| ^ (α - 1 / 2))
    (hg : 0 ≤ g) (hα : 1 / 2 < α) (hα1 : α < 1) (ha : a ≤ 3) {ρ t η : ℝ} (hρ : 0 < ρ)
    (hη0 : 0 < η) (hη1 : η < 1 / 4) :
    |halfAvg a G ρ (t + ρ * η) - halfAvg a G ρ t| ≤ cT α * (g * ρ ^ (α - 1 / 2)) * η ^ α := by
  set β := α - 1 / 2 with hβ
  have hβ0 : 0 ≤ β := by linarith
  have hβ1 : β < 1 / 2 := by linarith
  set c := G (t + ρ) with hc
  set b := 1 - 2 * η with hb
  set φ : ℝ → ℝ := fun σ => G (t + ρ * σ) - c with hφ
  have hφc : Continuous φ := by simp only [hφ]; fun_prop
  set F₁ : ℝ → ℝ := fun σ => ker a (σ - η) * φ σ with hF₁
  set F₂ : ℝ → ℝ := fun σ => ker a σ * φ σ with hF₂
  have iF₁ : IntervalIntegrable F₁ volume η (1 + η) := intInt_kershift_mul a η hφc
  have iF₂ : IntervalIntegrable F₂ volume 0 1 := intInt_ker_mul a hφc
  -- the identity `P(ρ,t+h) - P(ρ,t) = ∫_η^{1+η} F₁ - ∫_0^1 F₂`
  have hP1 : halfAvg a G ρ (t + ρ * η) = ∫ σ in η..(1 + η), ker a (σ - η) * G (t + ρ * σ) := by
    unfold halfAvg
    have := intervalIntegral.integral_comp_sub_right
      (fun s => ker a s * G (t + ρ * η + ρ * s)) (a := η) (b := 1 + η) η
    simp only [sub_self, add_sub_cancel_right] at this
    rw [← this]; congr 1; ext σ; congr 2; ring
  have hm1 : ∫ σ in η..(1 + η), ker a (σ - η) = ∫ s in (0 : ℝ)..1, ker a s := by
    simp
  have hI1 : ∫ σ in η..(1 + η), F₁ σ
      = halfAvg a G ρ (t + ρ * η) - c * ∫ s in (0 : ℝ)..1, ker a s := by
    rw [hP1, ← hm1, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (intInt_kershift_mul a η (by fun_prop : Continuous fun σ => G (t + ρ * σ)))
        ((intInt_kershift a η).const_mul c)]
    congr 1; ext σ; simp only [hF₁, hφ]; ring
  have hI2 : ∫ σ in (0 : ℝ)..1, F₂ σ = halfAvg a G ρ t - c * ∫ s in (0 : ℝ)..1, ker a s := by
    unfold halfAvg
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (intInt_ker_mul a (by fun_prop : Continuous fun σ => G (t + ρ * σ)))
        ((ker_intervalIntegrable a).const_mul c)]
    congr 1; ext σ; simp only [hF₂, hφ]; ring
  have hdiff : halfAvg a G ρ (t + ρ * η) - halfAvg a G ρ t
      = (∫ σ in η..(1 + η), F₁ σ) - ∫ σ in (0 : ℝ)..1, F₂ σ := by rw [hI1, hI2]; ring
  -- splitting
  have hηb : η ≤ b := by rw [hb]; linarith
  have hb1 : b ≤ 1 := by rw [hb]; linarith
  have s1 : (∫ σ in η..b, F₁ σ) + (∫ σ in b..(1 + η), F₁ σ) = ∫ σ in η..(1 + η), F₁ σ :=
    integral_add_adjacent_intervals (iF₁.mono_set (uIcc_sub_uIcc le_rfl hηb (by linarith)))
      (iF₁.mono_set (uIcc_sub_uIcc hηb (by linarith) le_rfl))
  have s2 : (∫ σ in (0 : ℝ)..η, F₂ σ) + (∫ σ in η..b, F₂ σ) = ∫ σ in (0 : ℝ)..b, F₂ σ :=
    integral_add_adjacent_intervals (iF₂.mono_set (uIcc_sub_uIcc le_rfl hη0.le (by linarith)))
      (iF₂.mono_set (uIcc_sub_uIcc hη0.le hηb hb1))
  have s3 : (∫ σ in (0 : ℝ)..b, F₂ σ) + (∫ σ in b..1, F₂ σ) = ∫ σ in (0 : ℝ)..1, F₂ σ :=
    integral_add_adjacent_intervals (iF₂.mono_set (uIcc_sub_uIcc le_rfl (by linarith) hb1))
      (iF₂.mono_set (uIcc_sub_uIcc (by linarith) hb1 le_rfl))
  have s4 : ∫ σ in η..b, (F₁ σ - F₂ σ) = (∫ σ in η..b, F₁ σ) - ∫ σ in η..b, F₂ σ :=
    intervalIntegral.integral_sub (iF₁.mono_set (uIcc_sub_uIcc le_rfl hηb (by linarith)))
      (iF₂.mono_set (uIcc_sub_uIcc hη0.le hηb hb1))
  have hsplit : halfAvg a G ρ (t + ρ * η) - halfAvg a G ρ t
      = (∫ σ in η..b, (F₁ σ - F₂ σ)) + (∫ σ in b..(1 + η), F₁ σ) - (∫ σ in (0 : ℝ)..η, F₂ σ)
        - ∫ σ in b..1, F₂ σ := by
    rw [hdiff, s4, ← s1, ← s3, ← s2]; ring
  set K := g * ρ ^ β with hK
  have hK0 : 0 ≤ K := by positivity
  set E := η ^ α with hE
  have hE0 : 0 ≤ E := Real.rpow_nonneg hη0.le _
  have hαβ : α = β + 1 / 2 := by rw [hβ]; ring
  -- the Hölder weight at the endpoint
  have hw : ∀ σ, |φ σ| ≤ K * |σ - 1| ^ β := fun σ => by
    have := holder_at_endpoint hG hρ.le t σ
    simp only [hφ, hc]; linarith
  -- (B) middle region
  have hB : |∫ σ in η..b, (F₁ σ - F₂ σ)| ≤ K * E * (4 / (1 - α)) := by
    have hA0 : 0 ≤ ((a : ℝ) + 1) * η * K := by positivity
    have h := middle_bound (F := fun σ => F₁ σ - F₂ σ) (p := η) (A := ((a : ℝ) + 1) * η * K)
      hη0 hηb hA0 hβ1 (fun σ hσ => by
        have hσ1 : σ < 1 := by linarith [hσ.2]
        have hpos : 0 < 1 - σ := by linarith
        have hk := ker_sub_le a (s₁ := σ - η) (s₂ := σ) (by linarith [hσ.1]) (by linarith) hσ1
        have hφσ := hw σ
        rw [abs_sub_comm σ 1, abs_of_pos hpos] at hφσ
        simp only [hF₁, hF₂]
        rw [← sub_mul, abs_mul, abs_sub_comm]
        have e : (1 - σ) ^ (β - 3 / 2) = (1 - σ) ^ (-(3 / 2 : ℝ)) * (1 - σ) ^ β := by
          rw [← Real.rpow_add hpos]; ring_nf
        rw [e]
        calc |ker a σ - ker a (σ - η)| * |φ σ|
            ≤ (((a : ℝ) + 1) * (1 - σ) ^ (-(3 / 2 : ℝ)) * (σ - (σ - η))) * (K * (1 - σ) ^ β) :=
              mul_le_mul hk hφσ (abs_nonneg _) (mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hpos.le _)) (by linarith))
          _ = ((a : ℝ) + 1) * η * K * ((1 - σ) ^ (-(3 / 2 : ℝ)) * (1 - σ) ^ β) := by ring)
    refine h.trans ?_
    have ha3 : (a : ℝ) ≤ 3 := by exact_mod_cast ha
    have ha4 : (a : ℝ) + 1 ≤ 4 := by linarith
    have hme := eta_mul_le hη0 hβ1.le
    rw [← hαβ] at hme
    have hden : 1 / 2 - β = 1 - α := by rw [hβ]; ring
    rw [hden]
    have h1α : 0 < 1 - α := by linarith
    rw [div_le_iff₀ h1α]
    calc ((a : ℝ) + 1) * η * K * (2 * η) ^ (β - 1 / 2)
        = ((a : ℝ) + 1) * K * (η * (2 * η) ^ (β - 1 / 2)) := by ring
      _ ≤ 4 * K * E := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right ha4 hK0) hme
            (mul_nonneg hη0.le (Real.rpow_nonneg (by linarith) _)) (by positivity)
      _ = K * E * (4 / (1 - α)) * (1 - α) := by field_simp
  -- (C1) the shifted kernel near its endpoint `1 + η`
  have hC1 : |∫ σ in b..(1 + η), F₁ σ| ≤ K * E * (2 * (Real.sqrt 2 * Real.sqrt 3)) := by
    have h := endpoint_bound (K := fun σ => ker a (σ - η)) (φ := φ) (p := b) (q := 1 + η)
      (C := K * (2 * η) ^ β) (by linarith) (by positivity)
      (fun σ hσ => by
        have h0 : 0 ≤ σ - η := by rw [hb] at hσ; linarith [hσ.1]
        have h1 : σ - η ≤ 1 := by linarith [hσ.2]
        refine ⟨ker_nonneg a h0, ?_⟩
        have := ker_le a h0 h1
        rwa [show 1 - (σ - η) = 1 + η - σ by ring] at this)
      (fun σ hσ => by
        refine (hw σ).trans (mul_le_mul_of_nonneg_left ?_ hK0)
        apply Real.rpow_le_rpow (abs_nonneg _) _ hβ0
        rw [abs_le]; rw [hb] at hσ; constructor <;> linarith [hσ.1, hσ.2])
    refine h.trans ?_
    rw [show 1 + η - b = 3 * η by rw [hb]; ring, show 3 * η = 3 * η by rfl]
    have := endpoint_const (c := 3) hη0 hβ1.le (by norm_num)
    rw [← hαβ] at this
    calc 2 * (K * (2 * η) ^ β) * Real.sqrt (3 * η)
        = 2 * K * ((2 * η) ^ β * Real.sqrt (3 * η)) := by ring
      _ ≤ 2 * K * (Real.sqrt 2 * Real.sqrt 3 * E) := by gcongr
      _ = K * E * (2 * (Real.sqrt 2 * Real.sqrt 3)) := by ring
  -- (C2) the unshifted kernel near `1`
  have hC2 : |∫ σ in b..1, F₂ σ| ≤ K * E * (2 * (Real.sqrt 2 * Real.sqrt 2)) := by
    have h := endpoint_bound (K := fun σ => ker a σ) (φ := φ) (p := b) (q := 1)
      (C := K * (2 * η) ^ β) hb1 (by positivity)
      (fun σ hσ => by
        have h0 : 0 ≤ σ := by rw [hb] at hσ; linarith [hσ.1]
        exact ⟨ker_nonneg a h0, ker_le a h0 hσ.2.le⟩)
      (fun σ hσ => by
        refine (hw σ).trans (mul_le_mul_of_nonneg_left ?_ hK0)
        apply Real.rpow_le_rpow (abs_nonneg _) _ hβ0
        rw [abs_le]; rw [hb] at hσ; constructor <;> linarith [hσ.1, hσ.2])
    refine h.trans ?_
    rw [show 1 - b = 2 * η by rw [hb]; ring]
    have := endpoint_const (c := 2) hη0 hβ1.le (by norm_num)
    rw [← hαβ] at this
    calc 2 * (K * (2 * η) ^ β) * Real.sqrt (2 * η)
        = 2 * K * ((2 * η) ^ β * Real.sqrt (2 * η)) := by ring
      _ ≤ 2 * K * (Real.sqrt 2 * Real.sqrt 2 * E) := by gcongr
      _ = K * E * (2 * (Real.sqrt 2 * Real.sqrt 2)) := by ring
  -- (A) the region `[0,η)`
  have hA : |∫ σ in (0 : ℝ)..η, F₂ σ| ≤ K * E * (6 / 5) := by
    have h := norm_integral_le_of_norm_le_const (a := 0) (b := η) (C := 6 / 5 * K) (f := F₂)
      (fun σ hσ => by
        rw [uIoc_of_le hη0.le] at hσ
        have h0 : 0 ≤ σ := hσ.1.le
        have hσ4 : σ ≤ 1 / 4 := by linarith [hσ.2]
        have hk : ker a σ ≤ 6 / 5 := by
          refine (ker_le a h0 (by linarith)).trans ?_
          rw [Real.rpow_neg (by linarith), ← Real.sqrt_eq_rpow]
          have hs : 5 / 6 ≤ Real.sqrt (1 - σ) := Real.le_sqrt_of_sq_le (by nlinarith)
          calc (Real.sqrt (1 - σ))⁻¹ ≤ (5 / 6 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hs
            _ = 6 / 5 := by norm_num
        have hφσ : |φ σ| ≤ K := by
          refine (hw σ).trans ?_
          calc K * |σ - 1| ^ β ≤ K * 1 := by
                apply mul_le_mul_of_nonneg_left _ hK0
                apply Real.rpow_le_one (abs_nonneg _) _ hβ0
                rw [abs_le]; constructor <;> linarith
            _ = K := mul_one K
        simp only [hF₂]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ker_nonneg a h0)]
        exact mul_le_mul hk hφσ (abs_nonneg _) (by norm_num))
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hη0] at h
    refine h.trans ?_
    have hηE : η ≤ E := by
      have := Real.rpow_le_rpow_of_exponent_ge hη0 (by linarith : η ≤ 1) hα1.le
      rwa [Real.rpow_one] at this
    calc 6 / 5 * K * η ≤ 6 / 5 * K * E := by gcongr
      _ = K * E * (6 / 5) := by ring
  -- combine
  rw [hsplit]
  have hsc := sqrt_consts
  set X₁ := ∫ σ in η..b, (F₁ σ - F₂ σ)
  set X₂ := ∫ σ in b..(1 + η), F₁ σ
  set X₃ := ∫ σ in (0 : ℝ)..η, F₂ σ
  set X₄ := ∫ σ in b..1, F₂ σ
  calc |X₁ + X₂ - X₃ - X₄| ≤ |X₁| + |X₂| + |X₃| + |X₄| := by
        have h1 := abs_sub (X₁ + X₂ - X₃) X₄
        have h2 := abs_sub (X₁ + X₂) X₃
        have h3 := abs_add_le X₁ X₂
        linarith
    _ ≤ K * E * (4 / (1 - α)) + K * E * (2 * (Real.sqrt 2 * Real.sqrt 3))
        + K * E * (6 / 5) + K * E * (2 * (Real.sqrt 2 * Real.sqrt 2)) := by
        gcongr
    _ = K * E * (4 / (1 - α) + 2 * (Real.sqrt 2 * Real.sqrt 3 + Real.sqrt 2 * Real.sqrt 2)
        + 6 / 5) := by ring
    _ ≤ K * E * (4 / (1 - α) + 89 / 10 + 6 / 5) := by gcongr
    _ ≤ cT α * K * E := by
        unfold cT
        have : 4 / (1 - α) + 89 / 10 + 6 / 5 ≤ 21 / 2 + 4 / (1 - α) := by linarith
        calc K * E * (4 / (1 - α) + 89 / 10 + 6 / 5) ≤ K * E * (21 / 2 + 4 / (1 - α)) := by
              gcongr
          _ = (21 / 2 + 4 / (1 - α)) * K * E := by ring

end Legs

end ZClass
end CriticalCollapse

module

public import CriticalCollapse.Proofs.ZClass.EndLegs
public import CriticalCollapse.Proofs.ZClass.Basic

/-!
# The `ρ`-leg, general pairs, and the weighted bound for one half
-/

@[expose] public section

namespace CriticalCollapse
namespace ZClass

open Set intervalIntegral MeasureTheory

section Legs2

variable {a : ℕ} {G : ℝ → ℝ} {g α : ℝ}

/-- The dilated kernel near its endpoint: `λ⁻¹ ker(σ/λ) ≤ (λ - σ)^{-1/2}` for `0 ≤ σ < λ`,
`λ ≥ 1`. -/
lemma kerdil_le (a : ℕ) {σ l : ℝ} (h0 : 0 ≤ σ) (hσl : σ < l) (hl : 1 ≤ l) :
    l⁻¹ * ker a (σ / l) ≤ (l - σ) ^ (-(1 / 2 : ℝ)) := by
  have hl0 : 0 < l := by linarith
  have hu : 0 < l - σ := by linarith
  have hσl0 : 0 ≤ σ / l := div_nonneg h0 hl0.le
  have hσl1 : σ / l ≤ 1 := (div_le_one hl0).2 hσl.le
  have hk := ker_le a hσl0 hσl1
  have e : 1 - σ / l = (l - σ) / l := by field_simp
  rw [e, Real.rpow_neg (div_pos hu hl0).le, ← Real.sqrt_eq_rpow, Real.sqrt_div' _ hl0.le] at hk
  rw [Real.rpow_neg hu.le, ← Real.sqrt_eq_rpow]
  have hsu : 0 < Real.sqrt (l - σ) := Real.sqrt_pos.2 hu
  have hsl : 0 < Real.sqrt l := Real.sqrt_pos.2 hl0
  have hsl_le : Real.sqrt l ≤ l := by
    rw [Real.sqrt_le_left hl0.le]; nlinarith
  calc l⁻¹ * ker a (σ / l) ≤ l⁻¹ * (Real.sqrt (l - σ) / Real.sqrt l)⁻¹ :=
        mul_le_mul_of_nonneg_left hk (inv_nonneg.2 hl0.le)
    _ = (Real.sqrt l / l) * (Real.sqrt (l - σ))⁻¹ := by field_simp
    _ ≤ 1 * (Real.sqrt (l - σ))⁻¹ := by
        apply mul_le_mul_of_nonneg_right _ (inv_nonneg.2 hsu.le)
        rw [div_le_one hl0]; exact hsl_le
    _ = (Real.sqrt (l - σ))⁻¹ := one_mul _

lemma rleg_main (hGc : Continuous G) (hG : ∀ u v, |G u - G v| ≤ g * |u - v| ^ (α - 1 / 2))
    (hg : 0 ≤ g) (hα : 1 / 2 < α) (hα1 : α < 1) (ha : a ≤ 3) {ρ t η : ℝ} (hρ : 0 < ρ)
    (hη0 : 0 < η) (hη1 : η < 1 / 4) :
    |halfAvg a G ((1 + η) * ρ) t - halfAvg a G ρ t| ≤ cR α * (g * ρ ^ (α - 1 / 2)) * η ^ α := by
  set β := α - 1 / 2 with hβ
  have hβ0 : 0 ≤ β := by linarith
  have hβ1 : β < 1 / 2 := by linarith
  set l := 1 + η with hl
  have hl0 : 0 < l := by linarith
  have hl1 : 1 ≤ l := by linarith
  set c := G (t + ρ) with hc
  set b := 1 - 2 * η with hb
  set φ : ℝ → ℝ := fun σ => G (t + ρ * σ) - c with hφ
  have hφc : Continuous φ := by simp only [hφ]; fun_prop
  set F₁ : ℝ → ℝ := fun σ => l⁻¹ * ker a (σ / l) * φ σ with hF₁
  set F₂ : ℝ → ℝ := fun σ => ker a σ * φ σ with hF₂
  have iF₁ : IntervalIntegrable F₁ volume 0 l := intInt_kerdil_mul a hl0 hφc
  have iF₂ : IntervalIntegrable F₂ volume 0 1 := intInt_ker_mul a hφc
  -- the substitution `σ = l s`
  have hsub : ∀ f : ℝ → ℝ, ∫ s in (0 : ℝ)..1, f s = ∫ σ in (0 : ℝ)..l, l⁻¹ * f (σ / l) := by
    intro f
    have := intervalIntegral.integral_comp_div f (a := 0) (b := l) hl0.ne'
    simp only [zero_div, div_self hl0.ne', smul_eq_mul] at this
    rw [intervalIntegral.integral_const_mul, this]; field_simp
  have hP1 : halfAvg a G (l * ρ) t = ∫ σ in (0 : ℝ)..l, l⁻¹ * ker a (σ / l) * G (t + ρ * σ) := by
    unfold halfAvg
    rw [hsub]; congr 1; ext σ
    show l⁻¹ * (ker a (σ / l) * G (t + l * ρ * (σ / l))) = l⁻¹ * ker a (σ / l) * G (t + ρ * σ)
    rw [← mul_assoc, show t + l * ρ * (σ / l) = t + ρ * σ by field_simp]
  have hm1 : ∫ σ in (0 : ℝ)..l, l⁻¹ * ker a (σ / l) = ∫ s in (0 : ℝ)..1, ker a s :=
    (hsub (ker a)).symm
  have hI1 : ∫ σ in (0 : ℝ)..l, F₁ σ = halfAvg a G (l * ρ) t - c * ∫ s in (0 : ℝ)..1, ker a s := by
    rw [hP1, ← hm1, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub
        (intInt_kerdil_mul a hl0 (by fun_prop : Continuous fun σ => G (t + ρ * σ)))
        ((intInt_kerdil a hl0).const_mul c)]
    congr 1; ext σ; simp only [hF₁, hφ]; ring
  have hI2 : ∫ σ in (0 : ℝ)..1, F₂ σ = halfAvg a G ρ t - c * ∫ s in (0 : ℝ)..1, ker a s := by
    unfold halfAvg
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (intInt_ker_mul a (by fun_prop :
        Continuous fun σ => G (t + ρ * σ))) ((ker_intervalIntegrable a).const_mul c)]
    congr 1; ext σ; simp only [hF₂, hφ]; ring
  have hb0 : 0 ≤ b := by rw [hb]; linarith
  have hb1 : b ≤ 1 := by rw [hb]; linarith
  have hbl : b ≤ l := by linarith
  have s1 : (∫ σ in (0 : ℝ)..b, F₁ σ) + (∫ σ in b..l, F₁ σ) = ∫ σ in (0 : ℝ)..l, F₁ σ :=
    integral_add_adjacent_intervals (iF₁.mono_set (uIcc_sub_uIcc le_rfl hb0 hbl))
      (iF₁.mono_set (uIcc_sub_uIcc hb0 hbl le_rfl))
  have s3 : (∫ σ in (0 : ℝ)..b, F₂ σ) + (∫ σ in b..1, F₂ σ) = ∫ σ in (0 : ℝ)..1, F₂ σ :=
    integral_add_adjacent_intervals (iF₂.mono_set (uIcc_sub_uIcc le_rfl hb0 hb1))
      (iF₂.mono_set (uIcc_sub_uIcc hb0 hb1 le_rfl))
  have s4 : ∫ σ in (0 : ℝ)..b, (F₁ σ - F₂ σ)
      = (∫ σ in (0 : ℝ)..b, F₁ σ) - ∫ σ in (0 : ℝ)..b, F₂ σ :=
    intervalIntegral.integral_sub (iF₁.mono_set (uIcc_sub_uIcc le_rfl hb0 hbl))
      (iF₂.mono_set (uIcc_sub_uIcc le_rfl hb0 hb1))
  have hsplit : halfAvg a G (l * ρ) t - halfAvg a G ρ t
      = (∫ σ in (0 : ℝ)..b, (F₁ σ - F₂ σ)) + (∫ σ in b..l, F₁ σ) - ∫ σ in b..1, F₂ σ := by
    have : halfAvg a G (l * ρ) t - halfAvg a G ρ t
        = (∫ σ in (0 : ℝ)..l, F₁ σ) - ∫ σ in (0 : ℝ)..1, F₂ σ := by rw [hI1, hI2]; ring
    rw [this, s4, ← s1, ← s3]; ring
  set K := g * ρ ^ β with hK
  have hK0 : 0 ≤ K := by positivity
  set E := η ^ α with hE
  have hE0 : 0 ≤ E := Real.rpow_nonneg hη0.le _
  have hαβ : α = β + 1 / 2 := by rw [hβ]; ring
  have hw : ∀ σ, |φ σ| ≤ K * |σ - 1| ^ β := fun σ => by
    have := holder_at_endpoint hG hρ.le t σ
    simp only [hφ, hc]; linarith
  -- (B') middle region
  have hB : |∫ σ in (0 : ℝ)..b, (F₁ σ - F₂ σ)| ≤ K * E * (5 / (1 - α)) := by
    have hA0 : 0 ≤ ((a : ℝ) + 2) * η * K := by positivity
    have h := middle_bound (F := fun σ => F₁ σ - F₂ σ) (p := 0) (A := ((a : ℝ) + 2) * η * K)
      hη0 hb0 hA0 hβ1 (fun σ hσ => by
        have hσ1 : σ < 1 := by linarith [hσ.2]
        have hpos : 0 < 1 - σ := by linarith
        have hk := ker_dil_sub_le a hσ.1.le hσ1 hl1
        rw [show l - 1 = η by rw [hl]; ring] at hk
        have hφσ := hw σ
        rw [abs_sub_comm σ 1, abs_of_pos hpos] at hφσ
        simp only [hF₁, hF₂]
        rw [← sub_mul, abs_mul]
        have e : (1 - σ) ^ (β - 3 / 2) = (1 - σ) ^ (-(3 / 2 : ℝ)) * (1 - σ) ^ β := by
          rw [← Real.rpow_add hpos]; ring_nf
        rw [e]
        calc |l⁻¹ * ker a (σ / l) - ker a σ| * |φ σ|
            ≤ (((a : ℝ) + 2) * η * (1 - σ) ^ (-(3 / 2 : ℝ))) * (K * (1 - σ) ^ β) :=
              mul_le_mul hk hφσ (abs_nonneg _)
                (mul_nonneg (by positivity) (Real.rpow_nonneg hpos.le _))
          _ = ((a : ℝ) + 2) * η * K * ((1 - σ) ^ (-(3 / 2 : ℝ)) * (1 - σ) ^ β) := by ring)
    refine h.trans ?_
    have ha3 : (a : ℝ) ≤ 3 := by exact_mod_cast ha
    have ha5 : (a : ℝ) + 2 ≤ 5 := by linarith
    have hme := eta_mul_le hη0 hβ1.le
    rw [← hαβ] at hme
    have hden : 1 / 2 - β = 1 - α := by rw [hβ]; ring
    rw [hden]
    have h1α : 0 < 1 - α := by linarith
    rw [div_le_iff₀ h1α]
    calc ((a : ℝ) + 2) * η * K * (2 * η) ^ (β - 1 / 2)
        = ((a : ℝ) + 2) * K * (η * (2 * η) ^ (β - 1 / 2)) := by ring
      _ ≤ 5 * K * E := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right ha5 hK0) hme
            (mul_nonneg hη0.le (Real.rpow_nonneg (by linarith) _)) (by positivity)
      _ = K * E * (5 / (1 - α)) * (1 - α) := by field_simp
  -- (C1') the dilated kernel near its endpoint `l`
  have hC1 : |∫ σ in b..l, F₁ σ| ≤ K * E * (2 * (Real.sqrt 2 * Real.sqrt 3)) := by
    have h := endpoint_bound (K := fun σ => l⁻¹ * ker a (σ / l)) (φ := φ) (p := b) (q := l)
      (C := K * (2 * η) ^ β) hbl (by positivity)
      (fun σ hσ => by
        have h0 : 0 ≤ σ := by rw [hb] at hσ; linarith [hσ.1]
        exact ⟨mul_nonneg (inv_nonneg.2 hl0.le) (ker_nonneg a (div_nonneg h0 hl0.le)),
          kerdil_le a h0 hσ.2 hl1⟩)
      (fun σ hσ => by
        refine (hw σ).trans (mul_le_mul_of_nonneg_left ?_ hK0)
        apply Real.rpow_le_rpow (abs_nonneg _) _ hβ0
        rw [abs_le]; rw [hb] at hσ; rw [hl] at hσ; constructor <;> linarith [hσ.1, hσ.2])
    refine h.trans ?_
    rw [show l - b = 3 * η by rw [hl, hb]; ring]
    have := endpoint_const (c := 3) hη0 hβ1.le (by norm_num)
    rw [← hαβ] at this
    calc 2 * (K * (2 * η) ^ β) * Real.sqrt (3 * η)
        = 2 * K * ((2 * η) ^ β * Real.sqrt (3 * η)) := by ring
      _ ≤ 2 * K * (Real.sqrt 2 * Real.sqrt 3 * E) := by gcongr
      _ = K * E * (2 * (Real.sqrt 2 * Real.sqrt 3)) := by ring
  -- (C2') the undilated kernel near `1`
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
  rw [hsplit]
  have hsc := sqrt_consts
  set X₁ := ∫ σ in (0 : ℝ)..b, (F₁ σ - F₂ σ)
  set X₂ := ∫ σ in b..l, F₁ σ
  set X₄ := ∫ σ in b..1, F₂ σ
  calc |X₁ + X₂ - X₄| ≤ |X₁| + |X₂| + |X₄| := by
        have h1 := abs_sub (X₁ + X₂) X₄
        have h3 := abs_add_le X₁ X₂
        linarith
    _ ≤ K * E * (5 / (1 - α)) + K * E * (2 * (Real.sqrt 2 * Real.sqrt 3))
        + K * E * (2 * (Real.sqrt 2 * Real.sqrt 2)) := by gcongr
    _ = K * E * (5 / (1 - α) + 2 * (Real.sqrt 2 * Real.sqrt 3 + Real.sqrt 2 * Real.sqrt 2)) := by
        ring
    _ ≤ K * E * (5 / (1 - α) + 89 / 10) := by gcongr
    _ ≤ cR α * K * E := by
        unfold cR
        calc K * E * (5 / (1 - α) + 89 / 10) ≤ K * E * (9 + 5 / (1 - α)) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = (9 + 5 / (1 - α)) * K * E := by ring

/-! ### Unnormalised legs -/

lemma rpow_conv {ρ d α : ℝ} (hρ : 0 < ρ) (hd : 0 ≤ d) :
    ρ ^ (α - 1 / 2) * (d / ρ) ^ α = ρ ^ (-(1 / 2 : ℝ)) * d ^ α := by
  rw [Real.div_rpow hd hρ.le]
  calc ρ ^ (α - 1 / 2) * (d ^ α / ρ ^ α) = (ρ ^ (α - 1 / 2) / ρ ^ α) * d ^ α := by ring
    _ = ρ ^ (α - 1 / 2 - α) * d ^ α := by rw [Real.rpow_sub hρ (α - 1 / 2) α]
    _ = ρ ^ (-(1 / 2 : ℝ)) * d ^ α := by congr 2; ring

lemma tleg_pos (hGc : Continuous G) (hG : ∀ u v, |G u - G v| ≤ g * |u - v| ^ (α - 1 / 2))
    (hg : 0 ≤ g) (hα : 1 / 2 < α) (hα1 : α < 1) (ha : a ≤ 3) {ρ t h : ℝ} (hρ : 0 < ρ)
    (hh : 0 < h) :
    |halfAvg a G ρ (t + h) - halfAvg a G ρ t| ≤ cT α * g * ρ ^ (-(1 / 2 : ℝ)) * h ^ α := by
  set η := h / ρ with hη
  have hη0 : 0 < η := div_pos hh hρ
  by_cases hsmall : η < 1 / 4
  · have := tleg_main hGc hG hg hα hα1 ha (t := t) hρ hη0 hsmall
    rw [show ρ * η = h by rw [hη]; field_simp] at this
    refine this.trans (le_of_eq ?_)
    rw [mul_assoc (cT α), mul_assoc g, hη, rpow_conv hρ hh.le]; ring
  · push Not at hsmall
    have hρh : ρ / 4 ≤ h := by
      rw [hη, le_div_iff₀ hρ] at hsmall; linarith
    have h1 := halfAvg_sub_le (a := a) hGc (ρ := ρ) (t := t) (ρ' := ρ) (t' := t + h)
      (C := g * h ^ (α - 1 / 2)) (by positivity) (fun s _ => by
        have := hG (t + h + ρ * s) (t + ρ * s)
        rwa [show t + h + ρ * s - (t + ρ * s) = h by ring, abs_of_pos hh] at this)
    have h2 := triv_conv (β := α - 1 / 2) hρ hρh hg
    rw [show α - 1 / 2 + 1 / 2 = α by ring] at h2
    have h3 : 4 * g * ρ ^ (-(1 / 2 : ℝ)) * h ^ α ≤ cT α * g * ρ ^ (-(1 / 2 : ℝ)) * h ^ α := by
      have := four_le_cT hα1
      have : 0 ≤ g * ρ ^ (-(1 / 2 : ℝ)) * h ^ α := by positivity
      nlinarith
    linarith

/-- The `t |P(ρ,t+h) - P(ρ,t)| ≤ cT g ρ^{-1/2} |h|^α` for
`|h| ≤ ρ`. -/
lemma tleg (hGc : Continuous G) (hG : ∀ u v, |G u - G v| ≤ g * |u - v| ^ (α - 1 / 2))
    (hg : 0 ≤ g) (hα : 1 / 2 < α) (hα1 : α < 1) (ha : a ≤ 3) {ρ t h : ℝ} (hρ : 0 < ρ)
    (hhρ : |h| ≤ ρ) :
    |halfAvg a G ρ (t + h) - halfAvg a G ρ t| ≤ cT α * g * ρ ^ (-(1 / 2 : ℝ)) * |h| ^ α := by
  rcases lt_trichotomy h 0 with hneg | hzero | hpos
  · have := tleg_pos hGc hG hg hα hα1 ha (t := t + h) hρ (neg_pos.2 hneg)
    rw [show t + h + -h = t by ring, abs_sub_comm] at this
    rwa [abs_of_neg hneg]
  · subst hzero
    simp only [add_zero, sub_self, abs_zero]
    have := four_le_cT hα1
    have : 0 ≤ ρ ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hρ.le _
    have : 0 ≤ (0 : ℝ) ^ α := Real.rpow_nonneg le_rfl _
    positivity
  · rw [abs_of_pos hpos] at hhρ ⊢
    exact tleg_pos hGc hG hg hα hα1 ha hρ hpos

/-- The `ρ |P(ρ',t) - P(ρ,t)| ≤ cR g ρ^{-1/2} (ρ'-ρ)^α` for
`ρ ≤ ρ'` (the source uses `ρ' ≤ 2ρ`; it is not needed). -/
lemma rleg (hGc : Continuous G) (hG : ∀ u v, |G u - G v| ≤ g * |u - v| ^ (α - 1 / 2))
    (hg : 0 ≤ g) (hα : 1 / 2 < α) (hα1 : α < 1) (ha : a ≤ 3) {ρ ρ' t : ℝ} (hρ : 0 < ρ)
    (h1 : ρ ≤ ρ') :
    |halfAvg a G ρ' t - halfAvg a G ρ t| ≤ cR α * g * ρ ^ (-(1 / 2 : ℝ)) * (ρ' - ρ) ^ α := by
  have hcR := four_le_cR hα1
  have hρp : 0 ≤ ρ ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hρ.le _
  rcases h1.lt_or_eq with hlt | heq
  · set η := (ρ' - ρ) / ρ with hη
    have hη0 : 0 < η := div_pos (by linarith) hρ
    have hρ' : ρ' = (1 + η) * ρ := by rw [hη]; field_simp; ring
    by_cases hsmall : η < 1 / 4
    · have := rleg_main hGc hG hg hα hα1 ha (t := t) hρ hη0 hsmall
      rw [← hρ'] at this
      refine this.trans (le_of_eq ?_)
      rw [mul_assoc (cR α), mul_assoc g, hη, rpow_conv hρ (by linarith)]; ring
    · push Not at hsmall
      have hρh : ρ / 4 ≤ ρ' - ρ := by
        rw [hη, le_div_iff₀ hρ] at hsmall; linarith
      have hC0 : 0 ≤ g * (ρ' - ρ) ^ (α - 1 / 2) :=
        mul_nonneg hg (Real.rpow_nonneg (by linarith) _)
      have hA1 := halfAvg_sub_le (a := a) hGc (ρ := ρ) (t := t) (ρ' := ρ') (t' := t)
        (C := g * (ρ' - ρ) ^ (α - 1 / 2)) hC0 (fun s hs => by
          have := hG (t + ρ' * s) (t + ρ * s)
          rw [show t + ρ' * s - (t + ρ * s) = (ρ' - ρ) * s by ring,
            abs_of_nonneg (mul_nonneg (by linarith) hs.1)] at this
          refine this.trans (mul_le_mul_of_nonneg_left ?_ hg)
          apply Real.rpow_le_rpow (mul_nonneg (by linarith) hs.1) _ (by linarith)
          nlinarith [hs.2])
      have hA2 := triv_conv (β := α - 1 / 2) hρ hρh hg
      rw [show α - 1 / 2 + 1 / 2 = α by ring] at hA2
      have h3 : 4 * g * ρ ^ (-(1 / 2 : ℝ)) * (ρ' - ρ) ^ α
          ≤ cR α * g * ρ ^ (-(1 / 2 : ℝ)) * (ρ' - ρ) ^ α := by
        have : 0 ≤ g * ρ ^ (-(1 / 2 : ℝ)) * (ρ' - ρ) ^ α := by
          have : 0 ≤ (ρ' - ρ) ^ α := Real.rpow_nonneg (by linarith) _
          positivity
        nlinarith
      linarith
  · rw [← heq, sub_self, sub_self, abs_zero]
    have : 0 ≤ (0 : ℝ) ^ α := Real.rpow_nonneg le_rfl _
    positivity

/-- Two legs: from `(ρa,ta)` to `(ρb,tb)` with `ρa ≤ ρb` and `|tb - ta| ≤ ρa`. -/
lemma two_leg (hGc : Continuous G) (hG : ∀ u v, |G u - G v| ≤ g * |u - v| ^ (α - 1 / 2))
    (hg : 0 ≤ g) (hα : 1 / 2 < α) (hα1 : α < 1) (ha : a ≤ 3) {ρa ta ρb tb : ℝ} (hρa : 0 < ρa)
    (h1 : ρa ≤ ρb) (ht : |tb - ta| ≤ ρa) :
    |halfAvg a G ρb tb - halfAvg a G ρa ta|
      ≤ g * ρa ^ (-(1 / 2 : ℝ)) * (cR α * (ρb - ρa) ^ α + cT α * |tb - ta| ^ α) := by
  have hr := rleg (a := a) hGc hG hg hα hα1 ha (t := tb) hρa h1
  have htl := tleg (a := a) hGc hG hg hα hα1 ha (t := ta) (h := tb - ta) hρa ht
  rw [show ta + (tb - ta) = tb by ring] at htl
  calc |halfAvg a G ρb tb - halfAvg a G ρa ta|
      ≤ |halfAvg a G ρb tb - halfAvg a G ρa tb| + |halfAvg a G ρa tb - halfAvg a G ρa ta| :=
        abs_sub_le _ _ _
    _ ≤ cR α * g * ρa ^ (-(1 / 2 : ℝ)) * (ρb - ρa) ^ α
        + cT α * g * ρa ^ (-(1 / 2 : ℝ)) * |tb - ta| ^ α := add_le_add hr htl
    _ = g * ρa ^ (-(1 / 2 : ℝ)) * (cR α * (ρb - ρa) ^ α + cT α * |tb - ta| ^ α) := by ring

/-- The weighted bound for one half: for `0 < |x-y| ≤ ρ(x)/2`,
`ρ(x)^{1/2} |P(x) - P(y)| ≤ √2 (cT + cR) g |x-y|^α`. -/
lemma half_weighted (hGc : Continuous G) (hG : ∀ u v, |G u - G v| ≤ g * |u - v| ^ (α - 1 / 2))
    (hg : 0 ≤ g) (hα : 1 / 2 < α) (hα1 : α < 1) (ha : a ≤ 3) {x y : ℝ × ℝ}
    (hd : 0 < zDist x y) (hdle : zDist x y ≤ x.1 / 2) :
    x.1 ^ (1 / 2 : ℝ) * |halfAvg a G x.1 x.2 - halfAvg a G y.1 y.2|
      ≤ Real.sqrt 2 * (cT α + cR α) * g * zDist x y ^ α := by
  set d := zDist x y with hd_def
  have hx : 0 < x.1 := by linarith
  have hdρ := abs_fst_sub_le_zDist x y
  have hdt := abs_snd_sub_le_zDist x y
  have hcT := four_le_cT hα1
  have hcR := four_le_cR hα1
  have hdα : 0 ≤ d ^ α := Real.rpow_nonneg hd.le _
  have hmono : ∀ u : ℝ, 0 ≤ u → u ≤ d → u ^ α ≤ d ^ α :=
    fun u hu hud => Real.rpow_le_rpow hu hud (by linarith)
  -- `ρa^{1/2}`-normalisation: `x.1^{1/2} ρa^{-1/2} ≤ √2` when `x.1 ≤ 2 ρa`
  have hnorm : ∀ ρa : ℝ, 0 < ρa → x.1 ≤ 2 * ρa →
      x.1 ^ (1 / 2 : ℝ) * ρa ^ (-(1 / 2 : ℝ)) ≤ Real.sqrt 2 := by
    intro ρa hρa hle
    rw [Real.rpow_neg hρa.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv,
      div_le_iff₀ (Real.sqrt_pos.2 hρa), ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt hle
  have hsum : cR α * (|x.1 - y.1|) ^ α + cT α * |x.2 - y.2| ^ α ≤ (cT α + cR α) * d ^ α := by
    have h1 := hmono _ (abs_nonneg _) hdρ
    have h2 := hmono _ (abs_nonneg _) hdt
    nlinarith
  rcases le_or_gt x.1 y.1 with hxy | hxy
  · -- base `x`
    have hρy : y.1 ≤ 2 * x.1 := by
      have : y.1 - x.1 ≤ d := (le_abs_self _).trans (by rw [abs_sub_comm]; exact hdρ)
      linarith
    have hl := two_leg (a := a) hGc hG hg hα hα1 ha hx hxy
      (by rw [abs_sub_comm]; linarith : |y.2 - x.2| ≤ x.1)
    rw [abs_sub_comm] at hl
    have hy1 : y.1 - x.1 = |x.1 - y.1| := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    rw [hy1, abs_sub_comm y.2] at hl
    have hn := hnorm x.1 hx (by linarith)
    have hxp : 0 ≤ x.1 ^ (1 / 2 : ℝ) := Real.rpow_nonneg hx.le _
    have hinner : 0 ≤ cR α * |x.1 - y.1| ^ α + cT α * |x.2 - y.2| ^ α := by
      have : 0 ≤ |x.1 - y.1| ^ α := Real.rpow_nonneg (abs_nonneg _) _
      have : 0 ≤ |x.2 - y.2| ^ α := Real.rpow_nonneg (abs_nonneg _) _
      positivity
    calc x.1 ^ (1 / 2 : ℝ) * |halfAvg a G x.1 x.2 - halfAvg a G y.1 y.2|
        ≤ x.1 ^ (1 / 2 : ℝ) * (g * x.1 ^ (-(1 / 2 : ℝ))
          * (cR α * |x.1 - y.1| ^ α + cT α * |x.2 - y.2| ^ α)) :=
          mul_le_mul_of_nonneg_left hl hxp
      _ = g * (x.1 ^ (1 / 2 : ℝ) * x.1 ^ (-(1 / 2 : ℝ)))
          * (cR α * |x.1 - y.1| ^ α + cT α * |x.2 - y.2| ^ α) := by ring
      _ ≤ g * Real.sqrt 2 * ((cT α + cR α) * d ^ α) := by gcongr
      _ = Real.sqrt 2 * (cT α + cR α) * g * d ^ α := by ring
  · -- base `y`
    have hy : x.1 - d ≤ y.1 := by
      have : x.1 - y.1 ≤ d := (le_abs_self _).trans hdρ
      linarith
    have hy0 : 0 < y.1 := by linarith
    have hl := two_leg (a := a) hGc hG hg hα hα1 ha hy0 hxy.le
      (by linarith : |x.2 - y.2| ≤ y.1)
    have hx1 : x.1 - y.1 = |x.1 - y.1| := (abs_of_nonneg (by linarith)).symm
    rw [hx1] at hl
    have hn := hnorm y.1 hy0 (by linarith)
    have hxp : 0 ≤ x.1 ^ (1 / 2 : ℝ) := Real.rpow_nonneg hx.le _
    calc x.1 ^ (1 / 2 : ℝ) * |halfAvg a G x.1 x.2 - halfAvg a G y.1 y.2|
        ≤ x.1 ^ (1 / 2 : ℝ) * (g * y.1 ^ (-(1 / 2 : ℝ))
          * (cR α * |x.1 - y.1| ^ α + cT α * |x.2 - y.2| ^ α)) :=
          mul_le_mul_of_nonneg_left hl hxp
      _ = g * (x.1 ^ (1 / 2 : ℝ) * y.1 ^ (-(1 / 2 : ℝ)))
          * (cR α * |x.1 - y.1| ^ α + cT α * |x.2 - y.2| ^ α) := by ring
      _ ≤ g * Real.sqrt 2 * ((cT α + cR α) * d ^ α) := by
          have hinner : 0 ≤ cR α * |x.1 - y.1| ^ α + cT α * |x.2 - y.2| ^ α := by
            have : 0 ≤ |x.1 - y.1| ^ α := Real.rpow_nonneg (abs_nonneg _) _
            have : 0 ≤ |x.2 - y.2| ^ α := Real.rpow_nonneg (abs_nonneg _) _
            positivity
          gcongr
      _ = Real.sqrt 2 * (cT α + cR α) * g * d ^ α := by ring

end Legs2

end ZClass
end CriticalCollapse

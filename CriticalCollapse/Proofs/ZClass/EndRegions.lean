module

public import CriticalCollapse.Proofs.ZClass.EndKernel

/-!
# Region estimates for the arcsine averages (C3X-END)

The one-sided average `halfAvg a G ρ t = ∫₀¹ ker a s · G(t + ρ s) ds` (the `μ₊` half of the
source, without `1/π`), integrability facts, and the two kernel-region integrals of the proof:
the endpoint region (mass `≤ 2√c`, L.172) and the middle region (`∫ w^{β-3/2}`, L.177).
-/

@[expose] public section

namespace CriticalCollapse
namespace ZClass

open Set intervalIntegral MeasureTheory

/-- The one-sided arcsine average `P[G](ρ,t) := ∫₀¹ ker a s · G(t+ρs) ds`. -/
noncomputable def halfAvg (a : ℕ) (G : ℝ → ℝ) (ρ t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, ker a s * G (t + ρ * s)

lemma uIcc_sub_uIcc {a b c d : ℝ} (h1 : c ≤ a) (h2 : a ≤ b) (h3 : b ≤ d) :
    uIcc a b ⊆ uIcc c d := by
  rw [uIcc_of_le h2, uIcc_of_le (h1.trans (h2.trans h3))]; exact Icc_subset_Icc h1 h3

lemma ae_ne_real (q : ℝ) : ∀ᵐ σ ∂(volume : Measure ℝ), σ ≠ q := by
  rw [ae_iff]; simp

/-! ### Integrability -/

lemma intInt_ker_mul (a : ℕ) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    IntervalIntegrable (fun s => ker a s * φ s) volume 0 1 :=
  (ker_intervalIntegrable a).mul_continuousOn hφ.continuousOn

lemma intInt_kershift (a : ℕ) (η : ℝ) :
    IntervalIntegrable (fun σ => ker a (σ - η)) volume η (1 + η) := by
  have := (ker_intervalIntegrable a).comp_sub_right η
  simpa using this

lemma intInt_kershift_mul (a : ℕ) (η : ℝ) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    IntervalIntegrable (fun σ => ker a (σ - η) * φ σ) volume η (1 + η) :=
  (intInt_kershift a η).mul_continuousOn hφ.continuousOn

lemma intInt_kerdil (a : ℕ) {l : ℝ} (_hl : 0 < l) :
    IntervalIntegrable (fun σ => l⁻¹ * ker a (σ / l)) volume 0 l := by
  have := (ker_intervalIntegrable a).comp_mul_left (c := l⁻¹)
  have h2 : IntervalIntegrable (fun σ => ker a (σ / l)) volume 0 l := by
    simp only [zero_div, one_div, inv_inv] at this
    refine this.congr ?_
    intro σ _; simp only; rw [div_eq_inv_mul]
  exact h2.const_mul _

lemma intInt_kerdil_mul (a : ℕ) {l : ℝ} (hl : 0 < l) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    IntervalIntegrable (fun σ => l⁻¹ * ker a (σ / l) * φ σ) volume 0 l :=
  (intInt_kerdil a hl).mul_continuousOn hφ.continuousOn

/-! ### The two region integrals -/

/-- Endpoint region ( "moments"): if `0 ≤ K σ ≤ (q-σ)^{-1/2}` and `|φ σ| ≤ C` on
`(p,q)`, then `|∫_p^q K φ| ≤ 2 C √(q-p)`. -/
lemma endpoint_bound {K φ : ℝ → ℝ} {p q C : ℝ} (hpq : p ≤ q) (_hC : 0 ≤ C)
    (hK : ∀ σ ∈ Ioo p q, 0 ≤ K σ ∧ K σ ≤ (q - σ) ^ (-(1 / 2 : ℝ)))
    (hφ : ∀ σ ∈ Ioo p q, |φ σ| ≤ C) :
    |∫ σ in p..q, K σ * φ σ| ≤ 2 * C * Real.sqrt (q - p) := by
  have hae : ∀ᵐ σ ∂(volume : Measure ℝ), σ ∈ Ioc p q →
      ‖K σ * φ σ‖ ≤ C * (q - σ) ^ (-(1 / 2 : ℝ)) := by
    filter_upwards [ae_ne_real q] with σ hne hσ
    have hσ' : σ ∈ Ioo p q := ⟨hσ.1, lt_of_le_of_ne hσ.2 hne⟩
    obtain ⟨hK0, hK1⟩ := hK σ hσ'
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hK0, mul_comm C]
    exact mul_le_mul hK1 (hφ σ hσ') (abs_nonneg _) (Real.rpow_nonneg (by linarith [hσ'.2]) _)
  have h := norm_integral_le_of_norm_le hpq hae ((intervalIntegrable_sub_rpow q p).const_mul C)
  rw [Real.norm_eq_abs] at h
  refine h.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left
    (fun x => x ^ (-(1 / 2 : ℝ))) q, sub_self, integral_rpow (Or.inl (by norm_num))]
  rw [Real.zero_rpow (by norm_num), Real.sqrt_eq_rpow]
  norm_num; ring

/-- Middle region: if `|F σ| ≤ A (1-σ)^{β-3/2}` on `(p, 1-2η)`, then
`|∫_p^{1-2η} F| ≤ A (2η)^{β-1/2} / (1/2-β)`. -/
lemma middle_bound {F : ℝ → ℝ} {p η A β : ℝ} (hη : 0 < η) (hp : p ≤ 1 - 2 * η) (hA : 0 ≤ A)
    (hβ : β < 1 / 2) (hF : ∀ σ ∈ Ioo p (1 - 2 * η), |F σ| ≤ A * (1 - σ) ^ (β - 3 / 2)) :
    |∫ σ in p..(1 - 2 * η), F σ| ≤ A * (2 * η) ^ (β - 1 / 2) / (1 / 2 - β) := by
  set b := 1 - 2 * η with hb
  have hae : ∀ᵐ σ ∂(volume : Measure ℝ), σ ∈ Ioc p b → ‖F σ‖ ≤ A * (1 - σ) ^ (β - 3 / 2) := by
    filter_upwards [ae_ne_real b] with σ hne hσ
    rw [Real.norm_eq_abs]
    exact hF σ ⟨hσ.1, lt_of_le_of_ne hσ.2 hne⟩
  have hcont : ContinuousOn (fun σ : ℝ => A * (1 - σ) ^ (β - 3 / 2)) (uIcc p b) := by
    apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
    intro x hx
    rw [uIcc_of_le hp] at hx
    left; exact ne_of_gt (show (0 : ℝ) < 1 - x by linarith [hx.2])
  have h := norm_integral_le_of_norm_le hp hae hcont.intervalIntegrable
  rw [Real.norm_eq_abs] at h
  refine h.trans ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left
    (fun x => x ^ (β - 3 / 2)) 1]
  have h0 : (0 : ℝ) ∉ uIcc (1 - b) (1 - p) := by
    rw [uIcc_of_le (by linarith)]; intro h; linarith [h.1]
  rw [integral_rpow (Or.inr ⟨by linarith, h0⟩)]
  have e1 : β - 3 / 2 + 1 = β - 1 / 2 := by ring
  have e2 : 1 - b = 2 * η := by rw [hb]; ring
  rw [e1, e2]
  have hq : 0 ≤ (1 - p) ^ (β - 1 / 2) := Real.rpow_nonneg (by linarith) _
  set X := (1 - p) ^ (β - 1 / 2) with hX
  set Y := (2 * η) ^ (β - 1 / 2) with hY
  have : (X - Y) / (β - 1 / 2) ≤ Y / (1 / 2 - β) := by
    rw [← neg_sub Y X, ← neg_sub (1 / 2 : ℝ) β, neg_div_neg_eq]
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  calc A * ((X - Y) / (β - 1 / 2))
      ≤ A * (Y / (1 / 2 - β)) := mul_le_mul_of_nonneg_left this hA
    _ = A * Y / (1 / 2 - β) := by ring

/-! ### Hölder bound at the endpoint -/

lemma holder_at_endpoint {G : ℝ → ℝ} {g β : ℝ} (hG : ∀ u v, |G u - G v| ≤ g * |u - v| ^ β)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (t σ : ℝ) :
    |G (t + ρ * σ) - G (t + ρ)| ≤ g * ρ ^ β * |σ - 1| ^ β := by
  have := hG (t + ρ * σ) (t + ρ)
  have e : |t + ρ * σ - (t + ρ)| = ρ * |σ - 1| := by
    rw [show t + ρ * σ - (t + ρ) = ρ * (σ - 1) by ring, abs_mul, abs_of_nonneg hρ]
  rw [e, Real.mul_rpow hρ (abs_nonneg _)] at this
  linarith

/-! ### Numerical constants -/

lemma two_rpow_le_sqrt_two {β : ℝ} (hβ : β ≤ 1 / 2) : (2 : ℝ) ^ β ≤ Real.sqrt 2 := by
  rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hβ

/-- `η (2η)^{β-1/2} ≤ η^α` for `α = β + 1/2`, `β ≤ 1/2`. -/
lemma eta_mul_le {η β : ℝ} (hη : 0 < η) (hβ : β ≤ 1 / 2) :
    η * (2 * η) ^ (β - 1 / 2) ≤ η ^ (β + 1 / 2) := by
  rw [Real.mul_rpow (by norm_num) hη.le]
  have h2 : (2 : ℝ) ^ (β - 1 / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have hηp : 0 ≤ η ^ (β - 1 / 2) := Real.rpow_nonneg hη.le _
  have e : η ^ (β + 1 / 2) = η * η ^ (β - 1 / 2) := by
    rw [show β + 1 / 2 = 1 + (β - 1 / 2) by ring, Real.rpow_add hη, Real.rpow_one]
  rw [e]
  calc η * (2 ^ (β - 1 / 2) * η ^ (β - 1 / 2)) ≤ η * (1 * η ^ (β - 1 / 2)) := by gcongr
    _ = η * η ^ (β - 1 / 2) := by ring

/-- `(2η)^β √(cη) ≤ √2 √c η^{β+1/2}`. -/
lemma endpoint_const {η β c : ℝ} (hη : 0 < η) (hβ : β ≤ 1 / 2) (hc : 0 ≤ c) :
    (2 * η) ^ β * Real.sqrt (c * η) ≤ Real.sqrt 2 * Real.sqrt c * η ^ (β + 1 / 2) := by
  rw [Real.mul_rpow (by norm_num) hη.le, Real.sqrt_mul hc, Real.rpow_add hη,
    ← Real.sqrt_eq_rpow]
  have := two_rpow_le_sqrt_two hβ
  have h1 : 0 ≤ η ^ β := Real.rpow_nonneg hη.le _
  have h2 : 0 ≤ Real.sqrt c * Real.sqrt η := by positivity
  calc 2 ^ β * η ^ β * (Real.sqrt c * Real.sqrt η)
      ≤ Real.sqrt 2 * η ^ β * (Real.sqrt c * Real.sqrt η) := by gcongr
    _ = Real.sqrt 2 * Real.sqrt c * (η ^ β * Real.sqrt η) := by ring

lemma sqrt_consts : 2 * (Real.sqrt 2 * Real.sqrt 3 + Real.sqrt 2 * Real.sqrt 2) ≤ 89 / 10 := by
  have h22 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h6 : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  rw [h22, h6]
  have : Real.sqrt 6 ≤ 49 / 20 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  linarith

end ZClass
end CriticalCollapse

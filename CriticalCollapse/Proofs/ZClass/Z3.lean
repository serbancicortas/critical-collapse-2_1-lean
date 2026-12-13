module

public import CriticalCollapse.Proofs.ZClass.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# C3X-Z3: the `ρ`-averages `𝒜_k` are bounded in `𝒵`
-/

@[expose] public section

namespace CriticalCollapse
namespace ZClass

open scoped ENNReal
open Set intervalIntegral

/-- `Δ_J` is `ρ`-star-shaped. -/
lemma sidewaysTriangle_star {t₀ δ : ℝ} {p : ℝ × ℝ} (hp : p ∈ sidewaysTriangle t₀ δ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : (s * p.1, p.2) ∈ sidewaysTriangle t₀ δ := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  have hsp : s * p.1 ≤ p.1 := by nlinarith [hs.1, hs.2]
  have hsp0 : 0 ≤ s * p.1 := mul_nonneg hs.1 h1
  exact ⟨hsp0, by linarith, by simp only; linarith, by simp only; linarith⟩

lemma zDist_scale_le (x y : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    zDist (s * x.1, x.2) (s * y.1, y.2) ≤ zDist x y := by
  unfold zDist
  apply Real.sqrt_le_sqrt
  simp only
  have : (s * x.1 - s * y.1) ^ 2 = s ^ 2 * (x.1 - y.1) ^ 2 := by ring
  rw [this]
  have hs2 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
  nlinarith [sq_nonneg (x.1 - y.1)]

section General

variable {Ω : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {k : ℝ}

lemma integrand_continuousOn (hstar : ∀ p ∈ Ω, ∀ s ∈ Icc (0 : ℝ) 1, (s * p.1, p.2) ∈ Ω)
    (hk : 0 ≤ k) (hfc : ContinuousOn f Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    ContinuousOn (fun s : ℝ => s ^ k * f (s * p.1, p.2)) (Icc 0 1) := by
  apply ((Real.continuous_rpow_const hk).continuousOn).mul
  refine hfc.comp (by fun_prop) ?_
  intro s hs; exact hstar p hp s hs

lemma integrand_intervalIntegrable (hstar : ∀ p ∈ Ω, ∀ s ∈ Icc (0 : ℝ) 1, (s * p.1, p.2) ∈ Ω)
    (hk : 0 ≤ k) (hfc : ContinuousOn f Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun s : ℝ => s ^ k * f (s * p.1, p.2)) MeasureTheory.volume a b := by
  apply ContinuousOn.intervalIntegrable
  exact (integrand_continuousOn hstar hk hfc hp).mono (uIcc_subset_Icc ha hb)

lemma rpow_le_one_of_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hk : 0 ≤ k) : s ^ k ≤ 1 :=
  Real.rpow_le_one hs.1 hs.2 hk

lemma mem_Icc_of_uIoc {a b s : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ uIoc a b) : s ∈ Icc (0 : ℝ) 1 :=
  uIcc_subset_Icc ha hb (uIoc_subset_uIcc hs)

/-- The difference of two averages as one integral. -/
lemma rhoAvg_sub_eq (hstar : ∀ p ∈ Ω, ∀ s ∈ Icc (0 : ℝ) 1, (s * p.1, p.2) ∈ Ω)
    (hk : 0 ≤ k) (hfc : ContinuousOn f Ω) {x y : ℝ × ℝ} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    rhoAvg k f x - rhoAvg k f y
      = ∫ s in (0 : ℝ)..1, s ^ k * (f (s * x.1, x.2) - f (s * y.1, y.2)) := by
  unfold rhoAvg
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rw [← integral_sub (integrand_intervalIntegrable hstar hk hfc hx h0 h1)
    (integrand_intervalIntegrable hstar hk hfc hy h0 h1)]
  congr 1; ext s; ring

/-- `‖𝒜_k f‖₀ ≤ ‖f‖₀`, pointwise form. -/
lemma abs_rhoAvg_le (hstar : ∀ p ∈ Ω, ∀ s ∈ Icc (0 : ℝ) 1, (s * p.1, p.2) ∈ Ω)
    (hk : 0 ≤ k) {F : ℝ} (hF : ∀ p ∈ Ω, |f p| ≤ F) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    |rhoAvg k f p| ≤ F := by
  unfold rhoAvg
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have := norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := F)
    (f := fun s : ℝ => s ^ k * f (s * p.1, p.2)) (fun s hs => by
      have hs' := mem_Icc_of_uIoc h0 h1 hs
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hs'.1 k)]
      have hF0 : 0 ≤ F := le_trans (abs_nonneg _) (hF p hp)
      calc s ^ k * |f (s * p.1, p.2)| ≤ 1 * F :=
            mul_le_mul (rpow_le_one_of_mem hs' hk) (hF _ (hstar p hp s hs')) (abs_nonneg _)
              zero_le_one
        _ = F := one_mul F)
  simpa using this

/-- `[𝒜_k f]_β ≤ [f]_β`, pointwise form. -/
lemma abs_rhoAvg_sub_le_holder (hstar : ∀ p ∈ Ω, ∀ s ∈ Icc (0 : ℝ) 1, (s * p.1, p.2) ∈ Ω)
    (hk : 0 ≤ k) (hfc : ContinuousOn f Ω) {β H : ℝ} (hβ : 0 ≤ β) (hH0 : 0 ≤ H)
    (hH : ∀ x ∈ Ω, ∀ y ∈ Ω, |f x - f y| ≤ H * zDist x y ^ β) {x y : ℝ × ℝ}
    (hx : x ∈ Ω) (hy : y ∈ Ω) :
    |rhoAvg k f x - rhoAvg k f y| ≤ H * zDist x y ^ β := by
  rw [rhoAvg_sub_eq hstar hk hfc hx hy]
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have := norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := H * zDist x y ^ β)
    (f := fun s : ℝ => s ^ k * (f (s * x.1, x.2) - f (s * y.1, y.2))) (fun s hs => by
      have hs' := mem_Icc_of_uIoc h0 h1 hs
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hs'.1 k)]
      have hd : zDist (s * x.1, x.2) (s * y.1, y.2) ^ β ≤ zDist x y ^ β :=
        Real.rpow_le_rpow (zDist_nonneg _ _) (zDist_scale_le x y hs') hβ
      calc s ^ k * |f (s * x.1, x.2) - f (s * y.1, y.2)|
          ≤ 1 * (H * zDist x y ^ β) := by
            apply mul_le_mul (rpow_le_one_of_mem hs' hk) _ (abs_nonneg _) zero_le_one
            exact (hH _ (hstar x hx s hs') _ (hstar y hy s hs')).trans
              (mul_le_mul_of_nonneg_left hd hH0)
        _ = H * zDist x y ^ β := one_mul _)
  simpa using this

/-- `[𝒜_k f]_w ≤ 2[f]_w + √2 [f]_β`, pointwise form. -/
lemma weighted_rhoAvg_le
    (hstar : ∀ p ∈ Ω, ∀ s ∈ Icc (0 : ℝ) 1, (s * p.1, p.2) ∈ Ω)
    (hk : 0 ≤ k) (hfc : ContinuousOn f Ω) {α H W : ℝ} (hα : 1 / 2 < α)
    (hH : ∀ x ∈ Ω, ∀ y ∈ Ω, |f x - f y| ≤ H * zDist x y ^ (α - 1 / 2))
    (hW : ∀ x ∈ Ω, ∀ y ∈ Ω, 0 < zDist x y → zDist x y ≤ x.1 / 2 →
      x.1 ^ (1 / 2 : ℝ) * |f x - f y| ≤ W * zDist x y ^ α)
    (hH0 : 0 ≤ H) (hW0 : 0 ≤ W)
    {x y : ℝ × ℝ} (hx : x ∈ Ω) (hy : y ∈ Ω) (hd : 0 < zDist x y) (hdle : zDist x y ≤ x.1 / 2) :
    x.1 ^ (1 / 2 : ℝ) * |rhoAvg k f x - rhoAvg k f y|
      ≤ (2 * W + Real.sqrt 2 * H) * zDist x y ^ α := by
  set d := zDist x y with hd_def
  set ρ := x.1 with hρ_def
  set β := α - 1 / 2 with hβ_def
  have hρ : 0 < ρ := by linarith
  set c := 2 * d / ρ with hc_def
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 := by rw [hc_def, div_le_one hρ]; linarith
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hcI : c ∈ Icc (0 : ℝ) 1 := ⟨hc0.le, hc1⟩
  set g : ℝ → ℝ := fun s => s ^ k * (f (s * x.1, x.2) - f (s * y.1, y.2)) with hg
  have hgint : ∀ a b, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 →
      IntervalIntegrable g MeasureTheory.volume a b := by
    intro a b ha hb
    have := (integrand_intervalIntegrable hstar hk hfc hx ha hb).sub
      (integrand_intervalIntegrable hstar hk hfc hy ha hb)
    refine this.congr ?_
    intro s _
    simp only [hg]; ring
  rw [rhoAvg_sub_eq hstar hk hfc hx hy]
  rw [← integral_add_adjacent_intervals (hgint 0 c h0 hcI) (hgint c 1 hcI h1)]
  -- small `s`: the Hölder bound
  have hsmall : |∫ s in (0 : ℝ)..c, g s| ≤ H * d ^ β * c := by
    have := norm_integral_le_of_norm_le_const (a := 0) (b := c) (C := H * d ^ β) (f := g)
      (fun s hs => by
        have hs' := mem_Icc_of_uIoc h0 hcI hs
        simp only [hg]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hs'.1 k)]
        have hdd : zDist (s * x.1, x.2) (s * y.1, y.2) ^ β ≤ d ^ β :=
          Real.rpow_le_rpow (zDist_nonneg _ _) (zDist_scale_le x y hs') (by linarith)
        calc s ^ k * |f (s * x.1, x.2) - f (s * y.1, y.2)| ≤ 1 * (H * d ^ β) := by
              apply mul_le_mul (rpow_le_one_of_mem hs' hk) _ (abs_nonneg _) zero_le_one
              exact (hH _ (hstar x hx s hs') _ (hstar y hy s hs')).trans
                (mul_le_mul_of_nonneg_left hdd hH0)
          _ = H * d ^ β := one_mul _)
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hc0] at this
    exact this
  -- large `s`: the weighted bound at the base point `(sρ, t)`
  have hlarge : |∫ s in c..1, g s| ≤ 2 * W * d ^ α * ρ ^ (-(1 / 2 : ℝ)) := by
    have hbound : ∀ s ∈ Ioc c 1,
        ‖g s‖ ≤ W * d ^ α * ρ ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ)) := by
      intro s hs
      have hs0 : 0 < s := lt_trans hc0 hs.1
      have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs0.le, hs.2⟩
      simp only [hg]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hs'.1 k)]
      set P : ℝ × ℝ := (s * x.1, x.2)
      set Q : ℝ × ℝ := (s * y.1, y.2)
      have hPQ : zDist P Q ≤ d := zDist_scale_le x y hs'
      have hrhs0 : 0 ≤ W * d ^ α * ρ ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ)) := by positivity
      rcases (zDist_nonneg P Q).lt_or_eq with hpos | hzero
      · have hcond : zDist P Q ≤ P.1 / 2 := by
          have : c ≤ s := hs.1.le
          have : 2 * d ≤ s * ρ := by
            rw [hc_def, div_le_iff₀ hρ] at this; linarith
          simp only [P]; linarith
        have hw := hW P (hstar x hx s hs') Q (hstar y hy s hs') hpos hcond
        have hP1 : P.1 ^ (1 / 2 : ℝ) = s ^ (1 / 2 : ℝ) * ρ ^ (1 / 2 : ℝ) :=
          Real.mul_rpow hs0.le hρ.le
        have hP1pos : 0 < s ^ (1 / 2 : ℝ) * ρ ^ (1 / 2 : ℝ) := by positivity
        have hdα : zDist P Q ^ α ≤ d ^ α := Real.rpow_le_rpow (zDist_nonneg _ _) hPQ (by linarith)
        have hfPQ : |f P - f Q| ≤ W * d ^ α / (s ^ (1 / 2 : ℝ) * ρ ^ (1 / 2 : ℝ)) := by
          rw [le_div_iff₀ hP1pos, mul_comm, ← hP1]
          exact hw.trans (mul_le_mul_of_nonneg_left hdα hW0)
        have heq : W * d ^ α / (s ^ (1 / 2 : ℝ) * ρ ^ (1 / 2 : ℝ))
            = W * d ^ α * ρ ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ)) := by
          rw [Real.rpow_neg hρ.le, Real.rpow_neg hs0.le]; field_simp
        calc s ^ k * |f P - f Q| ≤ 1 * |f P - f Q| :=
              mul_le_mul_of_nonneg_right (rpow_le_one_of_mem hs' hk) (abs_nonneg _)
          _ ≤ W * d ^ α * ρ ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ)) := by
              rw [one_mul, ← heq]; exact hfPQ
      · have hPQeq : P = Q := by
          by_contra hne; exact (zDist_pos hne).ne' hzero.symm
        rw [hPQeq, sub_self, abs_zero, mul_zero]; exact hrhs0
    have hint : IntervalIntegrable (fun s : ℝ => W * d ^ α * ρ ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ)))
        MeasureTheory.volume c 1 :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _
    have := norm_integral_le_of_norm_le hc1 (Filter.Eventually.of_forall hbound) hint
    rw [Real.norm_eq_abs] at this
    refine this.trans ?_
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num))]
    have hcpow : 0 ≤ c ^ (-(1 / 2 : ℝ) + 1) := Real.rpow_nonneg hc0.le _
    have hK : 0 ≤ W * d ^ α * ρ ^ (-(1 / 2 : ℝ)) := by positivity
    rw [Real.one_rpow]
    have : (1 - c ^ (-(1 / 2 : ℝ) + 1)) / (-(1 / 2 : ℝ) + 1) ≤ 2 := by
      rw [div_le_iff₀ (by norm_num)]; linarith
    calc W * d ^ α * ρ ^ (-(1 / 2 : ℝ)) * ((1 - c ^ (-(1 / 2 : ℝ) + 1)) / (-(1 / 2 : ℝ) + 1))
        ≤ W * d ^ α * ρ ^ (-(1 / 2 : ℝ)) * 2 := mul_le_mul_of_nonneg_left this hK
      _ = 2 * W * d ^ α * ρ ^ (-(1 / 2 : ℝ)) := by ring
  -- combine
  have hρh : ρ ^ (1 / 2 : ℝ) * ρ ^ (-(1 / 2 : ℝ)) = 1 := by
    rw [← Real.rpow_add hρ]; simp
  have hρh0 : 0 < ρ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hρ _
  -- `ρ^{1/2} c d^β ≤ √2 d^α`
  have hkey : ρ ^ (1 / 2 : ℝ) * (d ^ β * c) ≤ Real.sqrt 2 * d ^ α := by
    have hdα : d ^ α = d ^ β * d ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hd]; congr 1; rw [hβ_def]; ring
    rw [hdα, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    have hsρ : 0 < Real.sqrt ρ := Real.sqrt_pos.2 hρ
    have hdβ : 0 ≤ d ^ β := Real.rpow_nonneg hd.le _
    have hsq : Real.sqrt ρ * c = 2 * Real.sqrt d * (Real.sqrt d / Real.sqrt ρ) := by
      rw [hc_def]
      have h1 : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt hd.le
      have h2 : Real.sqrt ρ * Real.sqrt ρ = ρ := Real.mul_self_sqrt hρ.le
      field_simp
      nlinarith [h1, h2]
    have hratio : Real.sqrt d / Real.sqrt ρ ≤ Real.sqrt 2 / 2 := by
      rw [div_le_div_iff₀ hsρ (by norm_num)]
      have : Real.sqrt d * 2 = Real.sqrt (4 * d) := by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]; ring
      rw [this, ← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by linarith)
    calc Real.sqrt ρ * (d ^ β * c) = d ^ β * (Real.sqrt ρ * c) := by ring
      _ = d ^ β * (2 * Real.sqrt d * (Real.sqrt d / Real.sqrt ρ)) := by rw [hsq]
      _ ≤ d ^ β * (2 * Real.sqrt d * (Real.sqrt 2 / 2)) := by
          apply mul_le_mul_of_nonneg_left _ hdβ
          exact mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = Real.sqrt 2 * (d ^ β * Real.sqrt d) := by ring
  calc ρ ^ (1 / 2 : ℝ) * |(∫ s in (0 : ℝ)..c, g s) + ∫ s in c..1, g s|
      ≤ ρ ^ (1 / 2 : ℝ) * (H * d ^ β * c + 2 * W * d ^ α * ρ ^ (-(1 / 2 : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ hρh0.le
        exact (abs_add_le _ _).trans (add_le_add hsmall hlarge)
      _ = H * (ρ ^ (1 / 2 : ℝ) * (d ^ β * c))
          + 2 * W * d ^ α * (ρ ^ (1 / 2 : ℝ) * ρ ^ (-(1 / 2 : ℝ))) := by ring
      _ ≤ H * (Real.sqrt 2 * d ^ α) + 2 * W * d ^ α * 1 := by
        rw [hρh]; gcongr
      _ = (2 * W + Real.sqrt 2 * H) * d ^ α := by ring

end General

/-! ### Subadditivity of the seminorms -/

lemma holderSemi_sub_le {β : ℝ} {Ω : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (hf : holderSemi β Ω f ≠ ⊤) (hg : holderSemi β Ω g ≠ ⊤) :
    holderSemi β Ω (fun p => f p - g p) ≤ holderSemi β Ω f + holderSemi β Ω g := by
  rw [← ofReal_toReal_add_le hf hg]
  apply holderSemi_le_ofReal
  intro x hx y hy _
  calc |f x - g x - (f y - g y)| ≤ |f x - f y| + |g x - g y| := by
        have : f x - g x - (f y - g y) = (f x - f y) - (g x - g y) := by ring
        rw [this]; exact abs_sub _ _
    _ ≤ _ := by
        rw [add_mul]
        exact add_le_add (abs_sub_le_holderSemi hf hx hy) (abs_sub_le_holderSemi hg hx hy)

lemma weightedSemi_sub_le {α : ℝ} {Ω : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (hf : weightedSemi α Ω f ≠ ⊤) (hg : weightedSemi α Ω g ≠ ⊤) :
    weightedSemi α Ω (fun p => f p - g p) ≤ weightedSemi α Ω f + weightedSemi α Ω g := by
  rw [← ofReal_toReal_add_le hf hg]
  apply weightedSemi_le_ofReal
  intro x hx y hy hd hdle
  have hx0 : 0 ≤ x.1 ^ (1 / 2 : ℝ) := by
    apply Real.rpow_nonneg; linarith
  calc x.1 ^ (1 / 2 : ℝ) * |f x - g x - (f y - g y)|
      ≤ x.1 ^ (1 / 2 : ℝ) * (|f x - f y| + |g x - g y|) := by
        apply mul_le_mul_of_nonneg_left _ hx0
        have : f x - g x - (f y - g y) = (f x - f y) - (g x - g y) := by ring
        rw [this]; exact abs_sub _ _
    _ = x.1 ^ (1 / 2 : ℝ) * |f x - f y| + x.1 ^ (1 / 2 : ℝ) * |g x - g y| := by ring
    _ ≤ _ := by
        rw [add_mul]
        exact add_le_add (weighted_le_weightedSemi hf hx hy hd hdle)
          (weighted_le_weightedSemi hg hx hy hd hdle)

/-! ### C3X-Z3 on a general `ρ`-star-shaped set and on `Δ_J` -/

/-- C3X-Z3 on any `ρ`-star-shaped set `Ω`. -/
theorem rhoAvg_bounds (α k : ℝ) (hα : 1 / 2 < α) (hk : 0 ≤ k) {Ω : Set (ℝ × ℝ)}
    (hstar : ∀ p ∈ Ω, ∀ s ∈ Icc (0 : ℝ) 1, (s * p.1, p.2) ∈ Ω)
    (f : ℝ × ℝ → ℝ) (hfc : ContinuousOn f Ω) (hfin : zSemi α Ω f < ⊤) :
    supNorm Ω (rhoAvg k f) ≤ supNorm Ω f ∧
      holderSemi (α - 1 / 2) Ω (rhoAvg k f) ≤ holderSemi (α - 1 / 2) Ω f ∧
      weightedSemi α Ω (rhoAvg k f)
        ≤ 2 * weightedSemi α Ω f + ENNReal.ofReal (Real.sqrt 2) * holderSemi (α - 1 / 2) Ω f ∧
      zSemi α Ω (rhoAvg k f) ≤ 3 * zSemi α Ω f ∧
      zSemi α Ω (fun p => f p - rhoAvg k f p) ≤ 4 * zSemi α Ω f := by
  set β := α - 1 / 2 with hβ
  have hHfin : holderSemi β Ω f ≠ ⊤ := ne_top_of_le_ne_top hfin.ne le_self_add
  have hWfin : weightedSemi α Ω f ≠ ⊤ := ne_top_of_le_ne_top hfin.ne le_add_self
  set H := (holderSemi β Ω f).toReal with hHdef
  set W := (weightedSemi α Ω f).toReal with hWdef
  have hH0 : 0 ≤ H := ENNReal.toReal_nonneg
  have hW0 : 0 ≤ W := ENNReal.toReal_nonneg
  have hHb : ∀ x ∈ Ω, ∀ y ∈ Ω, |f x - f y| ≤ H * zDist x y ^ β :=
    fun x hx y hy => abs_sub_le_holderSemi hHfin hx hy
  have hWb : ∀ x ∈ Ω, ∀ y ∈ Ω, 0 < zDist x y → zDist x y ≤ x.1 / 2 →
      x.1 ^ (1 / 2 : ℝ) * |f x - f y| ≤ W * zDist x y ^ α :=
    fun x hx y hy hd hdle => weighted_le_weightedSemi hWfin hx hy hd hdle
  -- sup norm
  have hsup : supNorm Ω (rhoAvg k f) ≤ supNorm Ω f := by
    by_cases hS : supNorm Ω f = ⊤
    · rw [hS]; exact le_top
    rw [← ENNReal.ofReal_toReal hS]
    apply supNorm_le_ofReal
    intro p hp
    exact abs_rhoAvg_le hstar hk (fun q hq => abs_le_supNorm hS hq) hp
  -- Hölder seminorm
  have hhol : holderSemi β Ω (rhoAvg k f) ≤ ENNReal.ofReal H := by
    apply holderSemi_le_ofReal
    intro x hx y hy _
    exact abs_rhoAvg_sub_le_holder hstar hk hfc (by linarith) hH0 hHb hx hy
  -- weighted seminorm
  have hwt : weightedSemi α Ω (rhoAvg k f) ≤ ENNReal.ofReal (2 * W + Real.sqrt 2 * H) := by
    apply weightedSemi_le_ofReal
    intro x hx y hy hd hdle
    exact weighted_rhoAvg_le hstar hk hfc hα hHb hWb hH0 hW0 hx hy hd hdle
  have eH : ENNReal.ofReal H = holderSemi β Ω f := ENNReal.ofReal_toReal hHfin
  have eW : ENNReal.ofReal W = weightedSemi α Ω f := ENNReal.ofReal_toReal hWfin
  have hwt' : weightedSemi α Ω (rhoAvg k f)
      ≤ 2 * weightedSemi α Ω f + ENNReal.ofReal (Real.sqrt 2) * holderSemi β Ω f := by
    refine hwt.trans (le_of_eq ?_)
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_mul (by positivity), eH, eW]
    simp
  have hthree : zSemi α Ω (rhoAvg k f) ≤ 3 * zSemi α Ω f := by
    calc zSemi α Ω (rhoAvg k f) = holderSemi β Ω (rhoAvg k f) + weightedSemi α Ω (rhoAvg k f) :=
          rfl
      _ ≤ ENNReal.ofReal H + ENNReal.ofReal (2 * W + Real.sqrt 2 * H) := add_le_add hhol hwt
      _ = ENNReal.ofReal (H + (2 * W + Real.sqrt 2 * H)) :=
          (ENNReal.ofReal_add hH0 (by positivity)).symm
      _ ≤ ENNReal.ofReal (3 * (H + W)) := by
          apply ENNReal.ofReal_le_ofReal
          have hs2 : Real.sqrt 2 ≤ 2 := by
            rw [Real.sqrt_le_left (by norm_num)]; norm_num
          nlinarith
      _ = 3 * zSemi α Ω f := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add hH0 hW0, eH, eW,
            ENNReal.ofReal_ofNat]
          rfl
  refine ⟨hsup, hhol.trans eH.le, hwt', hthree, ?_⟩
  -- `(1 - 𝒜_k)`
  have hAfin : zSemi α Ω (rhoAvg k f) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) hfin.ne) hthree
  have hAH : holderSemi β Ω (rhoAvg k f) ≠ ⊤ := ne_top_of_le_ne_top hAfin le_self_add
  have hAW : weightedSemi α Ω (rhoAvg k f) ≠ ⊤ := ne_top_of_le_ne_top hAfin le_add_self
  calc zSemi α Ω (fun p => f p - rhoAvg k f p)
      = holderSemi β Ω (fun p => f p - rhoAvg k f p)
        + weightedSemi α Ω (fun p => f p - rhoAvg k f p) := rfl
    _ ≤ (holderSemi β Ω f + holderSemi β Ω (rhoAvg k f))
        + (weightedSemi α Ω f + weightedSemi α Ω (rhoAvg k f)) :=
        add_le_add (holderSemi_sub_le hHfin hAH) (weightedSemi_sub_le hWfin hAW)
    _ = zSemi α Ω f + zSemi α Ω (rhoAvg k f) := by unfold zSemi; ring
    _ ≤ zSemi α Ω f + 3 * zSemi α Ω f := add_le_add le_rfl hthree
    _ = 4 * zSemi α Ω f := by ring

/-- Graph node C3X-Z3 (proof L.146–150): for `k ≥ 0` and `f ∈ C⁰(Δ_J)` with
`⟨f⟩` finite on the `ρ`-star-shaped `Δ_J`, the averages `𝒜_k f(ρ,t) = ∫₀¹ s^k f(sρ,t) ds` satisfy
`‖𝒜_k f‖₀ ≤ ‖f‖₀`, `[𝒜_k f]_β ≤ [f]_β`, `[𝒜_k f]_w ≤ 2[f]_w + √2 [f]_β`, `⟨𝒜_k f⟩ ≤ 3⟨f⟩` and
`⟨(1 - 𝒜_k) f⟩ ≤ 4⟨f⟩` (`β = α - 1/2`; only `α > 1/2` of the standing `α ∈ (1/2,1)` is used). -/
theorem c3xZ3_rhoAvg (t₀ δ α k : ℝ) (hα : 1 / 2 < α) (hk : 0 ≤ k)
    (f : ℝ × ℝ → ℝ) (hfc : ContinuousOn f (sidewaysTriangle t₀ δ))
    (hfin : zSemi α (sidewaysTriangle t₀ δ) f < ⊤) :
    supNorm (sidewaysTriangle t₀ δ) (rhoAvg k f) ≤ supNorm (sidewaysTriangle t₀ δ) f ∧
      holderSemi (α - 1 / 2) (sidewaysTriangle t₀ δ) (rhoAvg k f)
        ≤ holderSemi (α - 1 / 2) (sidewaysTriangle t₀ δ) f ∧
      weightedSemi α (sidewaysTriangle t₀ δ) (rhoAvg k f)
        ≤ 2 * weightedSemi α (sidewaysTriangle t₀ δ) f
          + ENNReal.ofReal (Real.sqrt 2) * holderSemi (α - 1 / 2) (sidewaysTriangle t₀ δ) f ∧
      zSemi α (sidewaysTriangle t₀ δ) (rhoAvg k f) ≤ 3 * zSemi α (sidewaysTriangle t₀ δ) f ∧
      zSemi α (sidewaysTriangle t₀ δ) (fun p => f p - rhoAvg k f p)
        ≤ 4 * zSemi α (sidewaysTriangle t₀ δ) f :=
  rhoAvg_bounds α k hα hk (fun _ hp _ hs => sidewaysTriangle_star hp hs)
    f hfc hfin

end ZClass
end CriticalCollapse

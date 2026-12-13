module

public import CriticalCollapse.Proofs.Abel.MarchaudSmooth
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Topology.UnitInterval

/-!
# GT-CT-AB1: the Marchaud derivative formula for Hölder functions

Source: §2.4, L.400–408. Following the source, `h` is
extended by constants and mollified (here: Steklov averages `n∫_x^{x+1/n} h`, i.e. mollification
with the box kernel), giving `C¹` functions `h_n → h` uniformly with `[h_n]_γ ≤ [h]_γ`; the
Marchaud right-hand sides converge locally uniformly on `(0,∞)` (an explicit majorant replaces
dominated convergence), and the theorem on uniform convergence of derivatives concludes.
-/

@[expose] public section

namespace CriticalCollapse.Abel

open Real Set MeasureTheory intervalIntegral Filter Topology

/-- Interpolation exponent `θ := (2γ − 1)/(4γ)` used for the majorant. -/
noncomputable def marchaudTheta (γ : ℝ) : ℝ := (2 * γ - 1) / (4 * γ)

/-- `β := (2γ − 1)/4 > 0`; the majorant of the Marchaud integrand is `(τ−σ)^{β−1}`. -/
noncomputable def marchaudBeta (γ : ℝ) : ℝ := (2 * γ - 1) / 4

lemma le_rpow_mul_rpow_of_le {A a b θ : ℝ} (hA : 0 ≤ A) (ha : A ≤ a) (hb : A ≤ b)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) : A ≤ a ^ θ * b ^ (1 - θ) := by
  rcases hA.lt_or_eq with hpos | hzero
  · calc A = A ^ θ * A ^ (1 - θ) := by rw [← Real.rpow_add hpos]; simp
      _ ≤ a ^ θ * b ^ (1 - θ) :=
        mul_le_mul (Real.rpow_le_rpow hA ha hθ0) (Real.rpow_le_rpow hA hb (by linarith))
          (Real.rpow_nonneg hA _) (Real.rpow_nonneg (hA.trans ha) _)
  · rw [← hzero]
    exact mul_nonneg (Real.rpow_nonneg (hA.trans ha) _) (Real.rpow_nonneg (hA.trans hb) _)

lemma intervalIntegrable_sub_rpow {τ e : ℝ} (he : -1 < e) :
    IntervalIntegrable (fun σ => (τ - σ) ^ e) volume 0 τ := by
  have h := (intervalIntegral.intervalIntegrable_rpow' he (a := 0) (b := τ)).comp_sub_left τ
  simpa using h.symm

lemma integral_sub_rpow {τ e : ℝ} (he : -1 < e) :
    ∫ σ in (0 : ℝ)..τ, (τ - σ) ^ e = τ ^ (e + 1) / (e + 1) := by
  have h := intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ e) (a := 0) (b := τ) τ
  simp only [sub_self, sub_zero] at h
  rw [h, integral_rpow (Or.inl he), Real.zero_rpow (by linarith)]
  ring

section Holder

variable {γ C : ℝ} {H : ℝ → ℝ}

lemma holder_const_nonneg (hH : ∀ x y, |H x - H y| ≤ C * |x - y| ^ γ) : 0 ≤ C := by
  have := hH 1 0
  simp only [sub_zero, abs_one, Real.one_rpow, mul_one] at this
  exact le_trans (abs_nonneg _) this

lemma holder_continuous (hγ : 0 < γ) (hH : ∀ x y, |H x - H y| ≤ C * |x - y| ^ γ) :
    Continuous H := by
  rw [continuous_iff_continuousAt]
  intro x
  have hb : Tendsto (fun y => C * |y - x| ^ γ) (𝓝 x) (𝓝 0) := by
    have : Continuous fun y => C * |y - x| ^ γ :=
      continuous_const.mul ((continuous_id.sub continuous_const).abs.rpow_const
        fun _ => Or.inr hγ.le)
    simpa [Real.zero_rpow hγ.ne'] using this.tendsto x
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun y => by rw [Real.norm_eq_abs]; exact hH y x) hb

/-- Integrability of the Marchaud integrand of a `γ`-Hölder function, `γ > 1/2`. -/
lemma marchaud_integrable (hγ : 1 / 2 < γ) (hH : ∀ x y, |H x - H y| ≤ C * |x - y| ^ γ)
    {τ : ℝ} (hτ : 0 < τ) :
    IntervalIntegrable (fun σ => (H τ - H σ) * (τ - σ) ^ (-(3 / 2 : ℝ))) volume 0 τ := by
  have hHc := holder_continuous (by linarith) hH
  refine ((intervalIntegrable_sub_rpow (τ := τ) (e := γ - 3 / 2) (by linarith)).const_mul C
    ).mono_fun' ?_ ?_
  · exact ((continuous_const.sub hHc).aestronglyMeasurable).mul
      ((measurable_const.sub measurable_id).pow_const _).aestronglyMeasurable
  · rw [uIoc_of_le hτ.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun σ hσ => ?_)
    have hpos : 0 < τ - σ := by linarith [hσ.2]
    show ‖(H τ - H σ) * (τ - σ) ^ (-(3 / 2 : ℝ))‖ ≤ C * (τ - σ) ^ (γ - 3 / 2)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hpos.le _)]
    calc |H τ - H σ| * (τ - σ) ^ (-(3 / 2 : ℝ)) ≤ C * |τ - σ| ^ γ * (τ - σ) ^ (-(3 / 2 : ℝ)) := by
          gcongr; exact hH τ σ
      _ = C * (τ - σ) ^ (γ - 3 / 2) := by
          rw [abs_of_pos hpos, mul_assoc, ← Real.rpow_add hpos]; ring_nf

/-- Explicit majorant for the difference of Marchaud right-hand sides. -/
lemma marchaud_diff_le (hγ : 1 / 2 < γ) {g₁ g₂ : ℝ → ℝ} {C₁ C₂ η : ℝ}
    (h₁ : ∀ x y, |g₁ x - g₁ y| ≤ C₁ * |x - y| ^ γ) (h₂ : ∀ x y, |g₂ x - g₂ y| ≤ C₂ * |x - y| ^ γ)
    (hη : ∀ x, |g₁ x - g₂ x| ≤ η) {τ : ℝ} (hτ : 0 < τ) :
    |marchaudRHS g₁ τ - marchaudRHS g₂ τ| ≤ η * τ ^ (-(1 / 2 : ℝ)) +
      (1 / 2) * ((2 * η) ^ marchaudTheta γ * (C₁ + C₂) ^ (1 - marchaudTheta γ) *
        (τ ^ marchaudBeta γ / marchaudBeta γ)) := by
  set θ := marchaudTheta γ with hθ
  set β := marchaudBeta γ with hβ
  have hγ0 : 0 < γ := by linarith
  have hθ0 : 0 ≤ θ := by rw [hθ, marchaudTheta]; apply div_nonneg <;> linarith
  have hθ1 : θ ≤ 1 := by rw [hθ, marchaudTheta, div_le_one (by linarith)]; linarith
  have hβ0 : 0 < β := by rw [hβ, marchaudBeta]; linarith
  have hexp : γ * (1 - θ) + -(3 / 2 : ℝ) = β - 1 := by
    rw [hθ, hβ, marchaudTheta, marchaudBeta]; field_simp; ring
  have hη0 : 0 ≤ η := le_trans (abs_nonneg _) (hη 0)
  have hC₁ := holder_const_nonneg h₁
  have hC₂ := holder_const_nonneg h₂
  set K := (2 * η) ^ θ * (C₁ + C₂) ^ (1 - θ) with hK
  have hK0 : 0 ≤ K := mul_nonneg (Real.rpow_nonneg (by linarith) _)
    (Real.rpow_nonneg (by linarith) _)
  have hi₁ := marchaud_integrable hγ h₁ hτ
  have hi₂ := marchaud_integrable hγ h₂ hτ
  have hsplit : marchaudRHS g₁ τ - marchaudRHS g₂ τ = (g₁ τ - g₂ τ) * τ ^ (-(1 / 2 : ℝ)) +
      (1 / 2) * ∫ σ in (0 : ℝ)..τ, ((g₁ τ - g₂ τ) - (g₁ σ - g₂ σ)) *
        (τ - σ) ^ (-(3 / 2 : ℝ)) := by
    simp only [marchaudRHS]
    have : (fun σ => ((g₁ τ - g₂ τ) - (g₁ σ - g₂ σ)) * (τ - σ) ^ (-(3 / 2 : ℝ))) =
        fun σ => (g₁ τ - g₁ σ) * (τ - σ) ^ (-(3 / 2 : ℝ)) -
          (g₂ τ - g₂ σ) * (τ - σ) ^ (-(3 / 2 : ℝ)) := by funext σ; ring
    rw [this, intervalIntegral.integral_sub hi₁ hi₂]
    ring
  have hint : ‖∫ σ in (0 : ℝ)..τ, ((g₁ τ - g₂ τ) - (g₁ σ - g₂ σ)) * (τ - σ) ^ (-(3 / 2 : ℝ))‖ ≤
      ∫ σ in (0 : ℝ)..τ, K * (τ - σ) ^ (β - 1) := by
    refine intervalIntegral.norm_integral_le_of_norm_le hτ.le
      (Eventually.of_forall fun σ hσ => ?_)
      ((intervalIntegrable_sub_rpow (by linarith)).const_mul K)
    rcases hσ.2.lt_or_eq with hlt | heq
    · have hpos : 0 < τ - σ := by linarith
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg hpos.le _)]
      have hA : |(g₁ τ - g₂ τ) - (g₁ σ - g₂ σ)| ≤ (2 * η) ^ θ * ((C₁ + C₂) * (τ - σ) ^ γ) ^ (1 - θ) := by
        refine le_rpow_mul_rpow_of_le (abs_nonneg _) ?_ ?_ hθ0 hθ1
        · calc |(g₁ τ - g₂ τ) - (g₁ σ - g₂ σ)| ≤ |g₁ τ - g₂ τ| + |g₁ σ - g₂ σ| := abs_sub _ _
            _ ≤ 2 * η := by linarith [hη τ, hη σ]
        · calc |(g₁ τ - g₂ τ) - (g₁ σ - g₂ σ)| = |(g₁ τ - g₁ σ) - (g₂ τ - g₂ σ)| := by ring_nf
            _ ≤ |g₁ τ - g₁ σ| + |g₂ τ - g₂ σ| := abs_sub _ _
            _ ≤ C₁ * |τ - σ| ^ γ + C₂ * |τ - σ| ^ γ := add_le_add (h₁ τ σ) (h₂ τ σ)
            _ = (C₁ + C₂) * (τ - σ) ^ γ := by rw [abs_of_pos hpos]; ring
      have hrw : ((C₁ + C₂) * (τ - σ) ^ γ) ^ (1 - θ) * (τ - σ) ^ (-(3 / 2 : ℝ)) =
          (C₁ + C₂) ^ (1 - θ) * (τ - σ) ^ (β - 1) := by
        rw [Real.mul_rpow (by linarith) (Real.rpow_nonneg hpos.le _), ← Real.rpow_mul hpos.le,
          mul_assoc, ← Real.rpow_add hpos, hexp]
      calc |(g₁ τ - g₂ τ) - (g₁ σ - g₂ σ)| * (τ - σ) ^ (-(3 / 2 : ℝ))
          ≤ (2 * η) ^ θ * ((C₁ + C₂) * (τ - σ) ^ γ) ^ (1 - θ) * (τ - σ) ^ (-(3 / 2 : ℝ)) := by
            gcongr
        _ = K * (τ - σ) ^ (β - 1) := by rw [mul_assoc, hrw, hK]; ring
    · subst heq
      simp only [sub_self, zero_mul, norm_zero]
      exact mul_nonneg hK0 (Real.rpow_nonneg le_rfl _)
  rw [intervalIntegral.integral_const_mul, integral_sub_rpow (by linarith),
    show β - 1 + 1 = β by ring] at hint
  rw [hsplit]
  calc |(g₁ τ - g₂ τ) * τ ^ (-(1 / 2 : ℝ)) + (1 / 2) * ∫ σ in (0 : ℝ)..τ,
        ((g₁ τ - g₂ τ) - (g₁ σ - g₂ σ)) * (τ - σ) ^ (-(3 / 2 : ℝ))|
      ≤ |(g₁ τ - g₂ τ) * τ ^ (-(1 / 2 : ℝ))| + |(1 / 2) * ∫ σ in (0 : ℝ)..τ,
        ((g₁ τ - g₂ τ) - (g₁ σ - g₂ σ)) * (τ - σ) ^ (-(3 / 2 : ℝ))| := abs_add_le _ _
    _ ≤ η * τ ^ (-(1 / 2 : ℝ)) + (1 / 2) * (K * (τ ^ β / β)) := by
        gcongr
        · rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hτ.le _)]
          exact mul_le_mul_of_nonneg_right (hη τ) (Real.rpow_nonneg hτ.le _)
        · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          gcongr
          rw [← Real.norm_eq_abs]; exact hint

/-- Steklov step `ε_n := 1/(n+1)`. -/
noncomputable def steklovEps (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

/-- Steklov average (box mollifier) `h_n(x) := (n+1)∫_x^{x+ε_n} h` (:
"extend h by constants and mollify"). -/
noncomputable def steklov (H : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ((n : ℝ) + 1) * ∫ t in x..x + steklovEps n, H t

lemma steklovEps_pos (n : ℕ) : 0 < steklovEps n := by
  unfold steklovEps; positivity

lemma steklovEps_mul (n : ℕ) : ((n : ℝ) + 1) * steklovEps n = 1 := by
  unfold steklovEps; field_simp

lemma hasDerivAt_steklov (hHc : Continuous H) (n : ℕ) (x : ℝ) :
    HasDerivAt (steklov H n) (((n : ℝ) + 1) * (H (x + steklovEps n) - H x)) x := by
  have hΦ : ∀ u, HasDerivAt (fun u => ∫ t in (0 : ℝ)..u, H t) (H u) u := fun u =>
    (hHc.integral_hasStrictDerivAt 0 u).hasDerivAt
  have e : steklov H n = fun x => ((n : ℝ) + 1) *
      ((∫ t in (0 : ℝ)..x + steklovEps n, H t) - ∫ t in (0 : ℝ)..x, H t) := by
    funext x
    simp only [steklov]
    rw [intervalIntegral.integral_interval_sub_left (hHc.intervalIntegrable _ _)
      (hHc.intervalIntegrable _ _)]
  rw [e]
  have := (((hΦ (x + steklovEps n)).comp x ((hasDerivAt_id x).add_const (steklovEps n))).sub
    (hΦ x)).const_mul ((n : ℝ) + 1)
  refine this.congr_deriv ?_
  simp

lemma continuous_steklov_deriv (hHc : Continuous H) (n : ℕ) :
    Continuous fun x => ((n : ℝ) + 1) * (H (x + steklovEps n) - H x) :=
  continuous_const.mul ((hHc.comp (continuous_id.add continuous_const)).sub hHc)

lemma steklov_sub_le (hγ : 0 < γ) (hH : ∀ x y, |H x - H y| ≤ C * |x - y| ^ γ) (n : ℕ) (x : ℝ) :
    |steklov H n x - H x| ≤ C * steklovEps n ^ γ := by
  have hHc := holder_continuous hγ hH
  have hC := holder_const_nonneg hH
  have hε := steklovEps_pos n
  have e1 : steklov H n x - H x = ((n : ℝ) + 1) * ∫ t in x..x + steklovEps n, (H t - H x) := by
    rw [intervalIntegral.integral_sub (hHc.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, steklov]
    have := steklovEps_mul n
    simp only [add_sub_cancel_left]
    linear_combination H x * this
  rw [e1, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := x + steklovEps n)
    (C := C * steklovEps n ^ γ) (f := fun t => H t - H x) (fun t ht => by
      rw [uIoc_of_le (by linarith)] at ht
      rw [Real.norm_eq_abs]
      calc |H t - H x| ≤ C * |t - x| ^ γ := hH t x
        _ ≤ C * steklovEps n ^ γ := by
          gcongr
          rw [abs_of_pos (by linarith [ht.1])]; linarith [ht.2])
  rw [Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hε] at hb
  calc ((n : ℝ) + 1) * |∫ t in x..x + steklovEps n, (H t - H x)|
      ≤ ((n : ℝ) + 1) * (C * steklovEps n ^ γ * steklovEps n) := by gcongr
    _ = C * steklovEps n ^ γ * (((n : ℝ) + 1) * steklovEps n) := by ring
    _ = C * steklovEps n ^ γ := by rw [steklovEps_mul, mul_one]

lemma steklov_holder (hγ : 0 < γ) (hH : ∀ x y, |H x - H y| ≤ C * |x - y| ^ γ) (n : ℕ) :
    ∀ x y, |steklov H n x - steklov H n y| ≤ C * |x - y| ^ γ := by
  have hHc := holder_continuous hγ hH
  have hε := steklovEps_pos n
  have e : ∀ x, steklov H n x = ((n : ℝ) + 1) * ∫ t in (0 : ℝ)..steklovEps n, H (x + t) := by
    intro x
    rw [intervalIntegral.integral_comp_add_left, add_zero, steklov]
  have hi : ∀ z, IntervalIntegrable (fun t => H (z + t)) volume 0 (steklovEps n) := fun z =>
    (hHc.comp (continuous_const.add continuous_id)).intervalIntegrable _ _
  intro x y
  rw [e, e, ← mul_sub, ← intervalIntegral.integral_sub (hi x) (hi y), abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := steklovEps n)
    (C := C * |x - y| ^ γ) (f := fun t => H (x + t) - H (y + t)) (fun t _ => by
      rw [Real.norm_eq_abs]
      calc |H (x + t) - H (y + t)| ≤ C * |(x + t) - (y + t)| ^ γ := hH _ _
        _ = C * |x - y| ^ γ := by ring_nf)
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos hε] at hb
  calc ((n : ℝ) + 1) * |∫ t in (0 : ℝ)..steklovEps n, (H (x + t) - H (y + t))|
      ≤ ((n : ℝ) + 1) * (C * |x - y| ^ γ * steklovEps n) := by gcongr
    _ = C * |x - y| ^ γ * (((n : ℝ) + 1) * steklovEps n) := by ring
    _ = C * |x - y| ^ γ := by rw [steklovEps_mul, mul_one]

lemma tendsto_steklovEta (hγ : 0 < γ) :
    Tendsto (fun n => C * steklovEps n ^ γ) atTop (𝓝 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).rpow_const (p := γ)
    (Or.inr hγ.le)
  rw [Real.zero_rpow hγ.ne'] at h
  simpa [steklovEps] using h.const_mul C

lemma tendstoLocallyUniformlyOn_marchaud (hγ : 1 / 2 < γ)
    (hH : ∀ x y, |H x - H y| ≤ C * |x - y| ^ γ) :
    TendstoLocallyUniformlyOn (fun n => marchaudRHS (steklov H n)) (marchaudRHS H) atTop
      (Ioi 0) := by
  have hγ0 : 0 < γ := by linarith
  have hθpos : 0 < marchaudTheta γ := by unfold marchaudTheta; apply div_pos <;> linarith
  have hβ0 : 0 < marchaudBeta γ := by unfold marchaudBeta; linarith
  have hC := holder_const_nonneg hH
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x hx
  have hx0 : 0 < x := hx
  refine ⟨Ioo (x / 2) (2 * x), mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by linarith)
    (by linarith)), ?_⟩
  set E : ℕ → ℝ := fun n => C * steklovEps n ^ γ * (x / 2) ^ (-(1 / 2 : ℝ)) +
    (1 / 2) * ((2 * (C * steklovEps n ^ γ)) ^ marchaudTheta γ * (C + C) ^ (1 - marchaudTheta γ) *
      ((2 * x) ^ marchaudBeta γ / marchaudBeta γ)) with hE
  have hEt : Tendsto E atTop (𝓝 0) := by
    have hη := tendsto_steklovEta (C := C) hγ0
    have h2 := ((hη.const_mul 2).rpow_const (p := marchaudTheta γ) (Or.inr hθpos.le))
    rw [mul_zero, Real.zero_rpow hθpos.ne'] at h2
    have := (hη.mul_const ((x / 2) ^ (-(1 / 2 : ℝ)))).add
      (((h2.mul_const ((C + C) ^ (1 - marchaudTheta γ))).mul_const
        ((2 * x) ^ marchaudBeta γ / marchaudBeta γ)).const_mul (1 / 2))
    simpa [hE] using this
  filter_upwards [(tendsto_order.1 hEt).2 ε hε] with n hn y hy
  have hy0 : 0 < y := by linarith [hy.1]
  rw [Real.dist_eq, abs_sub_comm]
  refine lt_of_le_of_lt ?_ hn
  have hd := marchaud_diff_le hγ (steklov_holder hγ0 hH n) hH (steklov_sub_le hγ0 hH n) hy0
  refine hd.trans ?_
  have hη0 : 0 ≤ C * steklovEps n ^ γ := mul_nonneg hC (Real.rpow_nonneg (steklovEps_pos n).le _)
  have h1 : y ^ (-(1 / 2 : ℝ)) ≤ (x / 2) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) hy.1.le (by norm_num)
  have h2 : y ^ marchaudBeta γ ≤ (2 * x) ^ marchaudBeta γ :=
    Real.rpow_le_rpow hy0.le hy.2.le hβ0.le
  have hK0 : 0 ≤ (2 * (C * steklovEps n ^ γ)) ^ marchaudTheta γ * (C + C) ^ (1 - marchaudTheta γ) :=
    mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)
  simp only [hE]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 hη0) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h2 hβ0.le) hK0) (by norm_num))

lemma tendsto_abelI_steklov (hγ : 0 < γ) (hH : ∀ x y, |H x - H y| ≤ C * |x - y| ^ γ)
    {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun n => abelI (steklov H n) τ) atTop (𝓝 (abelI H τ)) := by
  have hHc := holder_continuous hγ hH
  have hker : IntervalIntegrable (fun σ => (τ - σ) ^ (-(1 / 2 : ℝ))) volume 0 τ :=
    intervalIntegrable_sub_rpow (by norm_num)
  set Kτ := ∫ σ in (0 : ℝ)..τ, (τ - σ) ^ (-(1 / 2 : ℝ))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hb : Tendsto (fun n => C * steklovEps n ^ γ * Kτ) atTop (𝓝 0) := by
    simpa using (tendsto_steklovEta (C := C) hγ).mul_const Kτ
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hb
  have hsc : Continuous (steklov H n) := continuous_iff_continuousAt.2 fun x =>
    (hasDerivAt_steklov hHc n x).continuousAt
  rw [abelI, abelI, ← intervalIntegral.integral_sub (hker.continuousOn_mul hsc.continuousOn)
    (hker.continuousOn_mul hHc.continuousOn), ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.norm_integral_le_of_norm_le hτ.le
    (Eventually.of_forall fun σ _ => ?_) (hker.const_mul _)
  rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (rpow_neg_half_nonneg _)]
  exact mul_le_mul_of_nonneg_right (steklov_sub_le hγ hH n σ) (rpow_neg_half_nonneg _)

/-- The Marchaud formula for a globally `γ`-Hölder `H : ℝ → ℝ`, `γ > 1/2`, at every `τ > 0`. -/
theorem hasDerivAt_abelI_holder (hγ : 1 / 2 < γ) (hH : ∀ x y, |H x - H y| ≤ C * |x - y| ^ γ)
    {τ : ℝ} (hτ : 0 < τ) : HasDerivAt (abelI H) (marchaudRHS H τ) τ := by
  have hγ0 : 0 < γ := by linarith
  have hHc := holder_continuous hγ0 hH
  exact hasDerivAt_of_tendstoLocallyUniformlyOn isOpen_Ioi
    (tendstoLocallyUniformlyOn_marchaud hγ hH)
    (Eventually.of_forall fun n x hx =>
      hasDerivAt_abelI_smooth (hasDerivAt_steklov hHc n) (continuous_steklov_deriv hHc n) hx)
    (fun x hx => tendsto_abelI_steklov hγ0 hH hx) hτ

/-- The Marchaud right-hand side of a globally `γ`-Hölder `H`, `γ > 1/2`, is continuous on
`(0, ∞)` (locally uniform limit of the continuous right-hand sides of the Steklov averages). -/
theorem continuousOn_marchaudRHS_holder (hγ : 1 / 2 < γ)
    (hH : ∀ x y, |H x - H y| ≤ C * |x - y| ^ γ) : ContinuousOn (marchaudRHS H) (Ioi 0) := by
  have hHc := holder_continuous (by linarith) hH
  exact (tendstoLocallyUniformlyOn_marchaud hγ hH).continuousOn
    (Eventually.of_forall fun n =>
      continuousOn_marchaudRHS_smooth (hasDerivAt_steklov hHc n)
        (continuous_steklov_deriv hHc n)).frequently

end Holder

/-- Graph node GT-CT-AB1: if `h ∈ C^{0,γ}([0,ℓ])` with
`γ > 1/2`, then `I[h] ∈ C¹((0,ℓ])` and
`I[h]′(τ) = h(τ)τ^{−1/2} + ½∫₀^τ (h(τ) − h(σ))(τ−σ)^{−3/2} dσ` for `τ ∈ (0,ℓ]` (derivative
within `(0,ℓ]`, i.e. one-sided at `τ = ℓ`); the Marchaud integrand is integrable on `(0,τ)`, so the
integral in the formula is a genuine (Lebesgue) integral. -/
theorem gtCtAb1_marchaud {ℓ γ : ℝ} (hγ : 1 / 2 < γ) {h : ℝ → ℝ}
    (hh : ∃ C, ∀ x ∈ Icc 0 ℓ, ∀ y ∈ Icc 0 ℓ, |h x - h y| ≤ C * |x - y| ^ γ) :
    ContDiffOn ℝ 1 (abelI h) (Ioc 0 ℓ) ∧ ContinuousOn (marchaudRHS h) (Ioc 0 ℓ) ∧
    (∀ τ ∈ Ioc 0 ℓ, HasDerivWithinAt (abelI h) (marchaudRHS h τ) (Ioc 0 ℓ) τ) ∧
    ∀ τ ∈ Ioc 0 ℓ,
      IntervalIntegrable (fun σ => (h τ - h σ) * (τ - σ) ^ (-(3 / 2 : ℝ))) volume 0 τ := by
  rcases le_or_gt ℓ 0 with hℓ | hℓ
  · have he : Ioc 0 ℓ = ∅ := Ioc_eq_empty (by linarith)
    simp [he]
  obtain ⟨C, hC⟩ := hh
  have hγ0 : 0 < γ := by linarith
  set H : ℝ → ℝ := fun x => h (projIcc 0 ℓ hℓ.le x) with hHdef
  have hC0 : 0 ≤ C := by
    have := hC 0 ⟨le_rfl, hℓ.le⟩ ℓ ⟨hℓ.le, le_rfl⟩
    have hp : 0 < |0 - ℓ| ^ γ := Real.rpow_pos_of_pos (by simp [hℓ.ne']) _
    by_contra hneg
    push Not at hneg
    have : C * |0 - ℓ| ^ γ < 0 := mul_neg_of_neg_of_pos hneg hp
    linarith [abs_nonneg (h 0 - h ℓ)]
  have hH : ∀ x y, |H x - H y| ≤ C * |x - y| ^ γ := by
    intro x y
    calc |H x - H y| ≤ C * |(projIcc 0 ℓ hℓ.le x : ℝ) - projIcc 0 ℓ hℓ.le y| ^ γ :=
          hC _ (projIcc 0 ℓ hℓ.le x).2 _ (projIcc 0 ℓ hℓ.le y).2
      _ ≤ C * |x - y| ^ γ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (abs_nonneg _) (Set.abs_projIcc_sub_projIcc hℓ.le) hγ0.le) hC0
  have hHh : ∀ x ∈ Icc 0 ℓ, H x = h x := fun x hx => by
    simp only [hHdef, projIcc_of_mem hℓ.le hx]
  have hI : EqOn (abelI H) (abelI h) (Ioc 0 ℓ) := by
    intro τ hτ
    refine intervalIntegral.integral_congr (fun σ hσ => ?_)
    rw [uIcc_of_le hτ.1.le] at hσ
    rw [hHh σ ⟨hσ.1, hσ.2.trans hτ.2⟩]
  have hR : EqOn (marchaudRHS H) (marchaudRHS h) (Ioc 0 ℓ) := by
    intro τ hτ
    have hτm : τ ∈ Icc 0 ℓ := ⟨hτ.1.le, hτ.2⟩
    simp only [marchaudRHS]
    rw [hHh τ hτm]
    congr 2
    refine intervalIntegral.integral_congr (fun σ hσ => ?_)
    rw [uIcc_of_le hτ.1.le] at hσ
    rw [hHh σ ⟨hσ.1, hσ.2.trans hτ.2⟩]
  have hderiv : ∀ τ ∈ Ioc 0 ℓ, HasDerivWithinAt (abelI h) (marchaudRHS h τ) (Ioc 0 ℓ) τ := by
    intro τ hτ
    have := (hasDerivAt_abelI_holder hγ hH hτ.1).hasDerivWithinAt (s := Ioc 0 ℓ)
    rw [hR hτ] at this
    exact this.congr (fun x hx => (hI hx).symm) (hI hτ).symm
  have hcont : ContinuousOn (marchaudRHS h) (Ioc 0 ℓ) :=
    ((continuousOn_marchaudRHS_holder hγ hH).mono (fun x hx => hx.1)).congr
      (fun x hx => (hR hx).symm)
  have hint : ∀ τ ∈ Ioc 0 ℓ,
      IntervalIntegrable (fun σ => (h τ - h σ) * (τ - σ) ^ (-(3 / 2 : ℝ))) volume 0 τ := by
    intro τ hτ
    refine (marchaud_integrable hγ hH hτ.1).congr ?_
    rw [uIoc_of_le hτ.1.le]
    intro σ hσ
    simp only [hHh τ ⟨hτ.1.le, hτ.2⟩, hHh σ ⟨hσ.1.le, hσ.2.trans hτ.2⟩]
  refine ⟨?_, hcont, hderiv, hint⟩
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ioc 0 ℓ)]
  refine ⟨fun τ hτ => (hderiv τ hτ).differentiableWithinAt, by simp, ?_⟩
  rw [contDiffOn_zero]
  exact hcont.congr (fun τ hτ => (hderiv τ hτ).derivWithin (uniqueDiffOn_Ioc 0 ℓ τ hτ))

end CriticalCollapse.Abel

module

public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

namespace CriticalCollapse.Abel

open Real Set MeasureTheory intervalIntegral

/-- The Legendre function `P_{-1/2}` in Laplace form:
for `z ≥ 1`, with `q := √(z² − 1)` and `h(z,θ) := z + q cos θ`,
`P(z) := (1/π) ∫₀^π h(z,θ)^{-1/2} dθ`. (The formula is only meaningful for `z ≥ 1`; the source
defines `P` there only.) -/
noncomputable def legendreP (z : ℝ) : ℝ :=
  (1 / π) * ∫ θ in (0 : ℝ)..π, (z + √(z ^ 2 - 1) * cos θ) ^ (-(1 / 2 : ℝ))

/-- Binomial coefficient `binom(-1/2, n)`. -/
noncomputable def legendreBinom (n : ℕ) : ℝ := Ring.choose (-(1 / 2 : ℝ)) n

/-- `J n := ∫₀^π cos^n θ dθ`; for even `n = 2k` this is `2 W_k` with `W_k` of
 (the folded form of L.161 is not needed here). -/
noncomputable def cosPowIntegral (n : ℕ) : ℝ := ∫ θ in (0 : ℝ)..π, cos θ ^ n

/-- Coefficients of `Φ binom(-1/2,2k) W_k · (2/π)`, written as
`binom(-1/2,2k) J_{2k} / π`. -/
noncomputable def legendreCoeff (k : ℕ) : ℝ := legendreBinom (2 * k) * cosPowIntegral (2 * k) / π

/-- The power series `Φ(y) = Σ_k a_k y^k` of (normalised so that
`P(z) = z^{-1/2} Φ(1 − z^{-2})`, i.e. this `Φ` is `(2/π)` times the source's `Φ`). -/
noncomputable def legendrePhi : ℝ → ℝ := (FormalMultilinearSeries.ofScalars ℝ legendreCoeff).sum

/-- The real-analytic extension `z ↦ z^{-1/2} Φ(1 − z^{-2})` of `P` to `(2^{-1/2}, ∞)`
, with `z^{-1/2}` written as `exp(-(log z)/2)`. -/
noncomputable def legendrePExt (z : ℝ) : ℝ :=
  exp (log z * (-(1 / 2 : ℝ))) * legendrePhi (1 - (z ^ 2)⁻¹)

lemma cosPowIntegral_odd (k : ℕ) : cosPowIntegral (2 * k + 1) = 0 := by
  unfold cosPowIntegral
  have h := intervalIntegral.integral_comp_sub_left (fun θ => cos θ ^ (2 * k + 1))
    (a := 0) (b := π) π
  simp only [sub_self, sub_zero, Real.cos_pi_sub, Odd.neg_pow ⟨k, rfl⟩,
    intervalIntegral.integral_neg] at h
  linarith

lemma abs_cosPowIntegral_le (n : ℕ) : |cosPowIntegral n| ≤ π := by
  unfold cosPowIntegral
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := π) (C := 1)
    (f := fun θ => cos θ ^ n) (fun x _ => by
      simpa [abs_pow] using pow_le_one₀ (abs_nonneg _) (abs_cos_le_one x))
  simpa [abs_of_pos pi_pos] using this

lemma norm_binomialSeries (n : ℕ) :
    ‖binomialSeries ℝ (-(1 / 2 : ℝ)) n‖ = |legendreBinom n| := by
  simp [binomialSeries, legendreBinom]

lemma summable_binom {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) :
    Summable (fun n => |legendreBinom n| * r ^ n) := by
  set r' : NNReal := ⟨r, hr0⟩ with hr'
  have h1 : (r' : ENNReal) < (binomialSeries ℝ (-(1 / 2 : ℝ))).radius := by
    refine lt_of_lt_of_le ?_ binomialSeries_radius_ge_one
    have : r' < 1 := by rw [← NNReal.coe_lt_coe, NNReal.coe_one]; exact hr
    exact_mod_cast this
  have := (binomialSeries ℝ (-(1 / 2 : ℝ))).summable_norm_mul_pow h1
  simp only [norm_binomialSeries] at this
  exact this

lemma hasSum_binom {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n => legendreBinom n * x ^ n) ((1 + x) ^ (-(1 / 2 : ℝ))) := by
  have hmem : x ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero]
    simpa using (ENNReal.ofReal_lt_one).2 hx
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := -(1 / 2 : ℝ))).hasSum hmem
  simpa [-FormalMultilinearSeries.apply_eq_prod_smul_coeff, binomialSeries_apply, legendreBinom,
    List.prod_ofFn, zero_add] using h

lemma radius_legendreCoeff :
    1 ≤ (FormalMultilinearSeries.ofScalars ℝ legendreCoeff).radius := by
  refine ENNReal.le_of_forall_nnreal_lt fun r hr => ?_
  have hr1 : (r : ℝ) < 1 := by exact_mod_cast hr
  set s : ℝ := √(r : ℝ)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : s < 1 := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt r.2 hr1
  have hsum := summable_binom hs0 hs1
  refine FormalMultilinearSeries.le_radius_of_bound _ (∑' n, |legendreBinom n| * s ^ n) fun k => ?_
  rw [FormalMultilinearSeries.ofScalars_norm]
  have hss : s ^ 2 = (r : ℝ) := Real.sq_sqrt r.2
  have hrk : ((r : ℝ)) ^ k = s ^ (2 * k) := by
    rw [pow_mul, hss]
  rw [hrk]
  calc ‖legendreCoeff k‖ * s ^ (2 * k) ≤ |legendreBinom (2 * k)| * s ^ (2 * k) := by
        gcongr
        rw [Real.norm_eq_abs, legendreCoeff, abs_div, abs_mul, abs_of_pos pi_pos]
        rw [div_le_iff₀ pi_pos]
        exact mul_le_mul_of_nonneg_left (abs_cosPowIntegral_le _) (abs_nonneg _)
    _ ≤ ∑' n, |legendreBinom n| * s ^ n :=
        hsum.le_tsum (2 * k) (fun j _ => by positivity)

lemma analyticAt_legendrePhi {y : ℝ} (hy : |y| < 1) : AnalyticAt ℝ legendrePhi y := by
  have hpos : 0 < (FormalMultilinearSeries.ofScalars ℝ legendreCoeff).radius :=
    lt_of_lt_of_le one_pos radius_legendreCoeff
  refine ((FormalMultilinearSeries.ofScalars ℝ legendreCoeff).hasFPowerSeriesOnBall
    hpos).analyticAt_of_mem ?_
  refine lt_of_lt_of_le ?_ radius_legendreCoeff
  rw [edist_dist, Real.dist_eq, sub_zero]
  simpa using (ENNReal.ofReal_lt_one).2 hy

lemma legendrePhi_eq (y : ℝ) : legendrePhi y = ∑' k, legendreCoeff k * y ^ k := by
  simp only [legendrePhi, FormalMultilinearSeries.sum, FormalMultilinearSeries.ofScalars_apply_eq,
    smul_eq_mul]

/-- Termwise integration of the binomial series: for `0 ≤ s < 1`,
`∫₀^π (1 + s cos θ)^{-1/2} dθ = Σ_n binom(-1/2,n) s^n J_n`. -/
lemma hasSum_integral_binom {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    HasSum (fun n => legendreBinom n * s ^ n * cosPowIntegral n)
      (∫ θ in (0 : ℝ)..π, (1 + s * cos θ) ^ (-(1 / 2 : ℝ))) := by
  have key := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := 0) (b := π) (F := fun n θ => legendreBinom n * (s * cos θ) ^ n)
    (f := fun θ => (1 + s * cos θ) ^ (-(1 / 2 : ℝ)))
    (fun n _ => |legendreBinom n| * s ^ n)
    (fun n => (by fun_prop : Continuous fun θ => legendreBinom n * (s * cos θ) ^ n)
      |>.aestronglyMeasurable)
    (fun n => Filter.Eventually.of_forall fun θ _ => by
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_mul, abs_of_nonneg hs0, mul_pow]
      gcongr
      calc s ^ n * |cos θ| ^ n ≤ s ^ n * 1 := by
            gcongr
            exact pow_le_one₀ (abs_nonneg _) (abs_cos_le_one θ)
        _ = s ^ n := mul_one _)
    (Filter.Eventually.of_forall fun θ _ => summable_binom hs0 hs1)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun θ _ => hasSum_binom (by
      rw [abs_mul, abs_of_nonneg hs0]
      calc s * |cos θ| ≤ s * 1 := by gcongr; exact abs_cos_le_one θ
        _ < 1 := by linarith))
  convert key using 1
  funext n
  simp only [mul_pow]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, cosPowIntegral]
  ring

/-- Series representation of `P` on `[1, ∞)`. -/
theorem legendreP_eq_ext {z : ℝ} (hz : 1 ≤ z) : legendreP z = legendrePExt z := by
  have hz0 : 0 < z := by linarith
  set q := √(z ^ 2 - 1) with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq2 : q ^ 2 = z ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  set s := q / z with hsdef
  have hs0 : 0 ≤ s := div_nonneg hq0 hz0.le
  have hqz : q < z := by nlinarith
  have hs1 : s < 1 := (div_lt_one hz0).2 hqz
  have hs2 : s ^ 2 = 1 - (z ^ 2)⁻¹ := by
    rw [hsdef, div_pow, hq2]; field_simp
  -- integrand factorisation
  have hfac : ∀ θ, (z + q * cos θ) ^ (-(1 / 2 : ℝ)) =
      z ^ (-(1 / 2 : ℝ)) * (1 + s * cos θ) ^ (-(1 / 2 : ℝ)) := by
    intro θ
    have h1 : 0 ≤ 1 + s * cos θ := by
      have : -1 ≤ cos θ := neg_one_le_cos θ
      nlinarith
    rw [← Real.mul_rpow hz0.le h1]
    congr 1
    rw [hsdef]; field_simp
  have hint := hasSum_integral_binom hs0 hs1
  -- reindex to even terms
  have hodd : ∀ n, n ∉ Set.range (fun k : ℕ => 2 * k) →
      legendreBinom n * s ^ n * cosPowIntegral n = 0 := by
    intro n hn
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact absurd ⟨k, by simp only; omega⟩ hn
    · rw [hk, cosPowIntegral_odd, mul_zero]
  have hinj : Function.Injective (fun k : ℕ => 2 * k) := fun a b h => by simpa using h
  have heven := (hinj.hasSum_iff hodd).2 hint
  have heven' : HasSum (fun k => legendreCoeff k * (1 - (z ^ 2)⁻¹) ^ k)
      ((∫ θ in (0 : ℝ)..π, (1 + s * cos θ) ^ (-(1 / 2 : ℝ))) / π) := by
    have := heven.div_const π
    convert this using 1
    funext k
    simp only [Function.comp_apply, legendreCoeff, ← hs2, ← pow_mul]
    field_simp
  have hP : legendreP z = (1 / π) * ∫ θ in (0 : ℝ)..π, (z + q * cos θ) ^ (-(1 / 2 : ℝ)) := rfl
  rw [legendrePExt, legendrePhi_eq, heven'.tsum_eq, hP, ← Real.rpow_def_of_pos hz0]
  simp_rw [hfac]
  rw [intervalIntegral.integral_const_mul]
  field_simp

/-- `P` is positive on `[1, ∞)`. -/
lemma legendreP_pos {z : ℝ} (hz : 1 ≤ z) : 0 < legendreP z := by
  have hz0 : 0 < z := by linarith
  set q := √(z ^ 2 - 1)
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq2 : q ^ 2 = z ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hqz : q < z := by nlinarith
  have hbase : ∀ θ, 0 < z + q * cos θ := by
    intro θ
    have : -1 ≤ cos θ := neg_one_le_cos θ
    nlinarith
  have hcont : Continuous fun θ => (z + q * cos θ) ^ (-(1 / 2 : ℝ)) :=
    (by fun_prop : Continuous fun θ => z + q * cos θ).rpow_const fun θ => Or.inl (hbase θ).ne'
  unfold legendreP
  refine mul_pos (by positivity) ?_
  exact intervalIntegral.intervalIntegral_pos_of_pos_on (hcont.intervalIntegrable _ _)
    (fun θ _ => Real.rpow_pos_of_pos (hbase θ) _) pi_pos

/-- `P(1) = 1`. -/
lemma legendreP_one : legendreP 1 = 1 := by
  simp [legendreP, pi_ne_zero]

lemma analyticOnNhd_legendrePExt :
    AnalyticOnNhd ℝ legendrePExt (Set.Ioi ((2 : ℝ) ^ (-(1 / 2 : ℝ)))) := by
  intro z hz
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
  have hz0 : 0 < z := lt_trans h2 hz
  have hsq : ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = 1 / 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hz2 : 1 / 2 < z ^ 2 := by
    rw [← hsq]
    exact pow_lt_pow_left₀ hz h2.le two_ne_zero
  have hy : |1 - (z ^ 2)⁻¹| < 1 := by
    have hzpos : 0 < z ^ 2 := by positivity
    have hinv : (z ^ 2)⁻¹ < 2 := by
      rw [inv_lt_comm₀ hzpos two_pos]; linarith
    have hinv0 : 0 < (z ^ 2)⁻¹ := inv_pos.2 hzpos
    rw [abs_lt]; constructor <;> linarith
  have hinner : AnalyticAt ℝ (fun z : ℝ => 1 - (z ^ 2)⁻¹) z := by
    refine analyticAt_const.sub ?_
    exact (analyticAt_id.pow 2).inv (by positivity)
  have hexp : AnalyticAt ℝ (fun z : ℝ => exp (log z * (-(1 / 2 : ℝ)))) z :=
    analyticAt_rexp.comp ((analyticAt_log hz0).mul analyticAt_const)
  exact hexp.mul ((analyticAt_legendrePhi hy).comp (f := fun z : ℝ => 1 - (z ^ 2)⁻¹) hinner)

/-- Graph node GT-CT-P1: the Legendre function
`P_{-1/2}` in Laplace form is real-analytic on `(2^{-1/2}, ∞) ⊃ [1, ∞)` — i.e. it agrees on
`[1, ∞)` with a function analytic on `(2^{-1/2}, ∞)` (the Laplace integral itself is defined
only for `z ≥ 1`) — and `P(1) = 1`, `P > 0` on `[1, ∞)`. -/
theorem gtCtP1_legendre :
    Set.Ici (1 : ℝ) ⊆ Set.Ioi ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ∧
    (∃ P : ℝ → ℝ, AnalyticOnNhd ℝ P (Set.Ioi ((2 : ℝ) ^ (-(1 / 2 : ℝ)))) ∧
      Set.EqOn P legendreP (Set.Ici 1)) ∧
    legendreP 1 = 1 ∧ ∀ z : ℝ, 1 ≤ z → 0 < legendreP z := by
  refine ⟨?_, ⟨legendrePExt, analyticOnNhd_legendrePExt,
    fun z hz => (legendreP_eq_ext hz).symm⟩, legendreP_one, fun z hz => legendreP_pos hz⟩
  intro z hz
  have : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  exact lt_of_lt_of_le this hz

end CriticalCollapse.Abel

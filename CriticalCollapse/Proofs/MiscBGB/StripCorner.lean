module

public import CriticalCollapse.Proofs.MiscBGB.ParameterGeometry
public import CriticalCollapse.Section4.VCurve
public import CriticalCollapse.Section4.RegionII

@[expose] public section

namespace CriticalCollapse.MiscBGB

open Set NCData Elem

/-- Source L2385-L2390: the epsilon curve has its literal monomial form
for either sign of c whenever c_epsilon is nonzero. -/
theorem epsilon_curve_monomial {c Lambda eps : ℝ} (hc : cEps c eps ≠ 0) (u : ℝ) :
    vCurveEps c Lambda eps u =
      -(curveCoeffEps c Lambda eps * |u| ^ ((cEps c eps) ^ 2 + 2)) := by
  have hpow : alphaEps c eps / (cEps c eps) ^ 2 = (cEps c eps) ^ 2 + 1 := by
    unfold alphaEps
    exact mul_div_cancel_left₀ _ (pow_ne_zero _ hc)
  unfold vCurveEps curveCoeffEps
  rw [hpow, show 1 + ((cEps c eps) ^ 2 + 1) = (cEps c eps) ^ 2 + 2 by ring]
  ring

/-- Source L1301: the unperturbed matching curve has the same monomial
form, with its unperturbed coefficient and exponent. -/
theorem background_curve_monomial {c : ℝ} (hc : c ≠ 0) (Lambda u : ℝ) :
    vCurve c Lambda u =
      -((4 : ℝ) ^ zC c * |Lambda| ^ (1 / c ^ 2) * |u| ^ (c ^ 2 + 2)) := by
  unfold vCurve alphaC
  rw [mul_div_cancel_left₀ _ (pow_ne_zero _ hc)]
  congr 2
  ring

/-- The coefficient of the source epsilon curve approaches its background
value. A single positive threshold yields a strict half-coefficient lower
bound, independent of the cone and the point. -/
theorem epsilon_curve_coefficient_half {c Lambda : ℝ} (hc : c ≠ 0) (hLambda : Lambda < 0) :
    ∃ e0 > 0, e0 ≤ 1 / 16 ∧ ∀ eps : ℝ, 0 ≤ eps → eps ≤ e0 →
      ((4 : ℝ) ^ zC c * |Lambda| ^ (1 / c ^ 2)) / 2 < curveCoeffEps c Lambda eps := by
  let K := (4 : ℝ) ^ zC c * |Lambda| ^ (1 / c ^ 2)
  have hK : 0 < K := mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_pos_of_pos (abs_pos.mpr hLambda.ne) _)
  have hce : ContinuousAt (fun e : ℝ => cEps c e) 0 := by unfold cEps; fun_prop
  have hce0 : cEps c 0 ≠ 0 := by simpa [cEps] using hc
  have hinv : ContinuousAt (fun e : ℝ => 1 / (cEps c e) ^ 2) 0 :=
    continuousAt_const.div (hce.pow 2) (pow_ne_zero _ hce0)
  have hz : ContinuousAt (fun e : ℝ => zEps c e) 0 := by
    unfold zEps
    exact continuousAt_const.sub (continuousAt_const.div
      (continuousAt_const.mul (hce.pow 2)) (mul_ne_zero (by norm_num) (pow_ne_zero _ hce0)))
  have hcont : ContinuousAt (fun e : ℝ => curveCoeffEps c Lambda e) 0 := by
    unfold curveCoeffEps
    exact (continuousAt_const.rpow hz (Or.inl (by norm_num))).mul
      (continuousAt_const.rpow hinv (Or.inl (abs_pos.mpr hLambda.ne).ne'))
  have hzero : curveCoeffEps c Lambda 0 = K := by simp [curveCoeffEps, cEps, zEps, zC, K]
  obtain ⟨d, hd, hdelta⟩ := Metric.continuousAt_iff.mp hcont (K / 2) (half_pos hK)
  refine ⟨min (d / 2) (1 / 16), lt_min (half_pos hd) (by norm_num), min_le_right _ _, ?_⟩
  intro eps he0 he1
  have heD : dist eps 0 < d := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg he0]
    linarith [he1.trans (min_le_left _ _)]
  have hh := hdelta heD
  rw [hzero, Real.dist_eq] at hh
  have hlo := (abs_lt.mp hh).1
  linarith only [hlo]

/-- Paper L2304/L2389: the cutoff power changes by a finite factor rather
than tending to one when the epsilon exponent is replaced by c squared. -/
theorem cutoff_exponent_ratio {c eps : ℝ} (he : 0 < eps) :
    |uEps eps| ^ ((cEps c eps) ^ 2 - c ^ 2) =
      (2 : ℝ) ^ (c ^ 2 * (2 - eps)) := by
  rw [bn01_abs_rpow]
  congr 1
  unfold cEps
  field_simp [he.ne']
  <;> ring

/-- Source-domain check for S2-C0 and S2-K20. For every sufficiently small
positive epsilon the actual incoming corner of strip 2 lies strictly
below the background matching curve. Consequently strip 2 cannot be
placed entirely in background Region II. The two-background-case proof
is necessary even though the strip is Region II for the epsilon solution. -/
theorem s2_incoming_corner_below_background_curve {n : ℕ} (hn : 4 ≤ n)
    {c Lambda : ℝ} (hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ))) (hLambda : Lambda < 0) :
    ∃ e0 > 0, e0 ≤ 1 / 16 ∧ ∀ eps : ℝ, 0 < eps → eps ≤ e0 →
      vCurveEps c Lambda eps (uEps eps) < vCurve c Lambda (uEps eps) := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have h78 : (7 / 8 : ℝ) ≤ c ^ 2 := by
    rw [hc]
    have hh : 1 / (2 * (n : ℝ)) ≤ 1 / 8 := by
      rw [one_div_le_one_div (by positivity) (by norm_num)]
      linarith
    linarith
  have hc0 : c ≠ 0 := by intro h; rw [h] at h78; norm_num at h78
  obtain ⟨e0, he0, he16, hcoef⟩ := epsilon_curve_coefficient_half hc0 hLambda
  refine ⟨e0, he0, he16, ?_⟩
  intro eps he hecut
  have he16' : eps ≤ 1 / 16 := hecut.trans he16
  have hce0 : cEps c eps ≠ 0 := by
    unfold cEps
    exact mul_ne_zero (by linarith) hc0
  rw [epsilon_curve_monomial hce0, background_curve_monomial hc0]
  apply neg_lt_neg
  let K := (4 : ℝ) ^ zC c * |Lambda| ^ (1 / c ^ 2)
  have hK : 0 < K := mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_pos_of_pos (abs_pos.mpr hLambda.ne) _)
  have hT : 0 < |uEps eps| := abs_pos.mpr (uEps_neg he).ne
  have hexp : 1 < c ^ 2 * (2 - eps) := by nlinarith only [h78, he16']
  have hfactor : 2 < (2 : ℝ) ^ (c ^ 2 * (2 - eps)) := by
    simpa only [Real.rpow_one] using
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hexp
  have hpower : |uEps eps| ^ ((cEps c eps) ^ 2 + 2) =
      |uEps eps| ^ (c ^ 2 + 2) * (2 : ℝ) ^ (c ^ 2 * (2 - eps)) := by
    rw [← cutoff_exponent_ratio he, ← Real.rpow_add hT]
    congr 1
    ring
  rw [hpower]
  have hKhalf : K / 2 < curveCoeffEps c Lambda eps := hcoef eps he.le hecut
  have hcf0 : 0 ≤ curveCoeffEps c Lambda eps := (half_pos hK).le.trans hKhalf.le
  have hmul := mul_lt_mul hKhalf hfactor.le (by norm_num : (0 : ℝ) < 2) hcf0
  have hKr : K < curveCoeffEps c Lambda eps * (2 : ℝ) ^ (c ^ 2 * (2 - eps)) := by
    linarith only [hmul]
  have hfinal := mul_lt_mul_of_pos_right hKr (Real.rpow_pos_of_pos hT (c ^ 2 + 2))
  dsimp only [K] at hfinal
  nlinarith only [hfinal]

/-- S2-C0/S2-K20 source-domain consequence: the incoming corner cannot
satisfy the background Region II membership assumed by a Region-II-only
outgoing-data adapter. This holds for every initial cone uIn. -/
theorem s2_incoming_corner_not_regionII {n : ℕ} (hn : 4 ≤ n)
    {c Lambda : ℝ} (hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ))) (hLambda : Lambda < 0) :
    ∃ e0 > 0, e0 ≤ 1 / 16 ∧ ∀ eps : ℝ, 0 < eps → eps ≤ e0 → ∀ uIn : ℝ,
      (uEps eps, vCurveEps c Lambda eps (uEps eps)) ∉ regionII c Lambda uIn := by
  obtain ⟨e0, he0, he16, hcurve⟩ := s2_incoming_corner_below_background_curve hn hc hLambda
  refine ⟨e0, he0, he16, ?_⟩
  intro eps he hecut uIn hp
  exact (not_le_of_gt (hcurve eps he hecut)) hp.2.2.1

end CriticalCollapse.MiscBGB

module

public import CriticalCollapse.Proofs.Flat.FLACm
public import CriticalCollapse.Proofs.Loc4Thm171.MainConstants

@[expose] public section

namespace CriticalCollapse.Loc4Uc185

open Set Flat Loc4Thm171
open Filter Topology
open scoped ENNReal

/--: the strip datum `F(t)=-c log(-t)` on `[-5/4,-1/4]`. -/
noncomputable def loc4StripDatum (c t : ℝ) : ℝ := -c * Real.log (-t)

def stripInterval : Set ℝ := Icc (-(5 : ℝ) / 4) ((-(5 : ℝ) / 4) + 1)

private theorem stripInterval_eq : stripInterval = Icc (-(5 : ℝ) / 4) (-(1 : ℝ) / 4) := by
  ext t
  norm_num [stripInterval]

private theorem logNegDerivative (t : ℝ) (ht : t < 0) :
    deriv (fun x : ℝ => Real.log (-x)) t = t⁻¹ := by
  have h := (Real.hasDerivAt_log (neg_ne_zero.mpr ht.ne)).comp t (hasDerivAt_neg t)
  have h' : HasDerivAt (fun x : ℝ => Real.log (-x)) (t⁻¹) t := by
    convert h using 1 <;> simp [Function.comp_def] <;> field_simp
  exact h'.deriv

private theorem iteratedLogNeg (j : ℕ) (t : ℝ) (ht : t < 0) :
    iteratedDeriv (j + 1) (fun x : ℝ => Real.log (-x)) t =
      (-1 : ℝ) ^ j * (j.factorial : ℝ) * t ^ (-(j : ℤ) - 1) := by
  rw [iteratedDeriv_succ']
  have hEq : deriv (fun x : ℝ => Real.log (-x)) =ᶠ[𝓝 t] fun x => x⁻¹ := by
    filter_upwards [Iio_mem_nhds ht] with x hx
    exact logNegDerivative x hx
  calc
    iteratedDeriv j (deriv fun x : ℝ => Real.log (-x)) t =
        iteratedDeriv j (fun x : ℝ => x⁻¹) t := hEq.iteratedDeriv_eq j
    _ = deriv^[j] (fun x : ℝ => x⁻¹) t := by rw [iteratedDeriv_eq_iterate]
    _ = (-1 : ℝ) ^ j * (j.factorial : ℝ) * t ^ (-1 - (j : ℤ)) := by rw [iter_deriv_inv]
    _ = (-1 : ℝ) ^ j * (j.factorial : ℝ) * t ^ (-(j : ℤ) - 1) := by
      congr 2
      ring

private theorem stripDerivFormula (c : ℝ) (j : ℕ) (t : ℝ) (ht : t ∈ stripInterval) :
    iteratedDerivWithin j (loc4StripDatum c) stripInterval t =
      if j = 0 then loc4StripDatum c t else
        -c * ((-1 : ℝ) ^ (j - 1) * ((j - 1).factorial : ℝ) * t ^ (-(j : ℤ))) := by
  have htneg : t < 0 := by
    rw [stripInterval_eq] at ht
    rcases ht with ⟨_, h⟩
    linarith
  have hInt : UniqueDiffOn ℝ stripInterval := by
    rw [stripInterval_eq]
    exact uniqueDiffOn_Icc (by norm_num : (-(5 : ℝ) / 4 : ℝ) < -(1 : ℝ) / 4)
  have hlog : ContDiffAt ℝ (j : ℕ∞) (fun x : ℝ => Real.log (-x)) t := by
    have hne : -t ≠ 0 := by linarith
    fun_prop
  change iteratedDerivWithin j (fun x : ℝ => -c * Real.log (-x)) stripInterval t = _
  rw [iteratedDerivWithin_const_mul_field,
    iteratedDerivWithin_eq_iteratedDeriv hInt hlog ht]
  by_cases hj : j = 0
  · simp [hj, loc4StripDatum]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    simp only [Nat.succ_sub_one]
    rw [iteratedLogNeg m t htneg]
    congr 2
    · simp only [Int.natCast_succ]
      ring

private theorem stripDerivativeBound (c : ℝ) {j : ℕ} (hj : 1 ≤ j) {t : ℝ}
    (ht : t ∈ stripInterval) :
    |iteratedDerivWithin j (loc4StripDatum c) stripInterval t| ≤
      |c| * ((j - 1).factorial : ℝ) * 4 ^ j := by
  have hf := stripDerivFormula c j t ht
  have htneg : t < 0 := by rcases ht with ⟨_, h⟩; linarith
  have htabs : (1 : ℝ) / 4 ≤ |t| := by
    rw [abs_of_neg htneg]
    rcases ht with ⟨h, _⟩
    linarith
  have hinv : |t|⁻¹ ≤ 4 := by
    have hdiv : (1:ℝ) / |t| ≤ 4 := (div_le_iff₀ (abs_pos.mpr htneg.ne)).2 (by nlinarith [htabs])
    simpa only [one_div] using hdiv
  have hpow : |t ^ (-(j : ℤ))| ≤ (4 : ℝ) ^ j := by
    have hbase : (|t|⁻¹) ^ j ≤ (4:ℝ)^j := by gcongr
    simpa [abs_zpow, zpow_neg, zpow_natCast, inv_pow] using hbase
  have hsign : |(-1 : ℝ) ^ (j - 1)| = 1 := by simp
  have hfact : 0 ≤ (j - 1).factorial := by positivity
  have hfactR : 0 ≤ ((j - 1).factorial : ℝ) := by positivity
  rw [hf, if_neg (by omega : j ≠ 0), abs_mul, abs_neg, abs_mul, abs_mul,
    hsign, abs_of_nonneg hfactR]
  rw [one_mul]
  calc
    |c| * (((j - 1).factorial : ℝ) * |t ^ (-(j : ℤ))|) ≤
        |c| * (((j - 1).factorial : ℝ) * (4:ℝ)^j) := by gcongr
    _ = |c| * ((j - 1).factorial : ℝ) * (4:ℝ)^j := by ring
    _ = |c| * ((j - 1).factorial : ℝ) * 4^j := rfl

private theorem stripPointBound (c t : ℝ) (ht : t ∈ stripInterval) :
    |loc4StripDatum c t| ≤ |c| * Real.log 4 := by
  have ht' : t ∈ Icc (-(5 : ℝ) / 4) (-(1 : ℝ) / 4) := by
    rw [← stripInterval_eq]
    exact ht
  have hy : (1:ℝ)/4 ≤ -t ∧ -t ≤ 5/4 := by rcases ht' with ⟨h1,h2⟩; constructor <;> linarith
  have hypos : 0 < -t := by linarith [hy.1]
  have h4 : 0 < (4:ℝ) := by norm_num
  have habs : |Real.log (-t)| ≤ Real.log 4 := by
    by_cases hy1 : 1 ≤ -t
    · rw [abs_of_nonneg (Real.log_nonneg hy1)]
      exact Real.log_le_log hypos (by linarith [hy.2])
    · have hlogle : Real.log (-t) ≤ 0 := by
        calc Real.log (-t) ≤ Real.log 1 := Real.log_le_log hypos (le_of_not_ge hy1)
          _ = 0 := Real.log_one
      have hinv : (-t)⁻¹ ≤ 4 := by
        have hdiv : (1:ℝ) / (-t) ≤ 4 := (div_le_iff₀ hypos).2 (by nlinarith [hy.1])
        simpa only [one_div] using hdiv
      have hloginv : Real.log ((-t)⁻¹) ≤ Real.log 4 :=
        Real.log_le_log (inv_pos.mpr hypos) hinv
      rw [Real.log_inv] at hloginv
      rw [abs_of_nonpos hlogle]
      nlinarith
  rw [loc4StripDatum, abs_mul, abs_neg]
  exact mul_le_mul_of_nonneg_left habs (abs_nonneg c)

/-- Graph node LOC4-STRIPIN (specialized at L.565):
for `F(t)=-c log(-t)` on `[-5/4,-1/4]`, the source pointwise derivative bounds hold,
the flat `C⁴` norm is at most `1536|c|`, and `δ₄(1536)≤1`. -/
theorem loc4StripIn (c : ℝ) (_hc : c ^ 2 < 1) :
    (∀ t ∈ stripInterval, |loc4StripDatum c t| ≤ |c| * Real.log 4) ∧
    (∀ j : ℕ, 1 ≤ j → ∀ t ∈ stripInterval,
      |iteratedDerivWithin j (loc4StripDatum c) stripInterval t| ≤
        |c| * ((j - 1).factorial : ℝ) * 4 ^ j) ∧
    (flatIntervalCmNorm (-(5 : ℝ) / 4) 1 4 (loc4StripDatum c) : ℝ≥0∞).toReal ≤ 1536 * |c| ∧
    mainDelta4 1536 ≤ 1 := by
  refine ⟨fun t ht => stripPointBound c t ht, ?_, ?_,
    (loc4Main_constants_positive 1536).2.2⟩
  · intro j hj t ht
    exact stripDerivativeBound c hj ht
  · have hnorm : flatIntervalCmNorm (-(5 : ℝ) / 4) 1 4 (loc4StripDatum c) ≤
        ENNReal.ofReal (1536 * |c|) := by
      unfold flatIntervalCmNorm flatIntervalOrderSemi
      apply iSup_le
      intro j
      apply iSup_le
      intro t
      apply iSup_le
      intro ht
      have hj : j.1 ≤ 4 := by omega
      have hSet : Icc (-(5:ℝ)/4) ((-(5:ℝ)/4)+1) = stripInterval := rfl
      have htStrip : t ∈ stripInterval := by rw [← hSet]; exact ht
      have hbound : |iteratedDerivWithin j.1 (loc4StripDatum c) stripInterval t| ≤ 1536 * |c| := by
        by_cases hj0 : j.1 = 0
        · have hjEq : j = 0 := Fin.ext hj0
          subst j
          have h0 := stripPointBound c t htStrip
          have hlog : Real.log 4 ≤ 1536 := by
            have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
            linarith
          calc |loc4StripDatum c t| ≤ |c| * Real.log 4 := h0
            _ ≤ 1536 * |c| := by nlinarith [abs_nonneg c]
        · have hjpos : 1 ≤ j.1 := Nat.one_le_iff_ne_zero.mpr hj0
          have hb := stripDerivativeBound c hjpos htStrip
          have hfact : ((j.1 - 1).factorial : ℝ) ≤ 6 := by interval_cases j.1 <;> norm_num
          have hpow : (4:ℝ)^j.1 ≤ 256 := by interval_cases j.1 <;> norm_num
          calc
            _ ≤ |c| * ((j.1 - 1).factorial : ℝ) * 4 ^ j.1 := hb
            _ ≤ |c| * 6 * 256 := by gcongr
            _ = 1536 * |c| := by ring
      rw [hSet]
      exact ENNReal.ofReal_le_ofReal hbound
    have htoreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hnorm
    simpa using htoreal

end CriticalCollapse.Loc4Uc185

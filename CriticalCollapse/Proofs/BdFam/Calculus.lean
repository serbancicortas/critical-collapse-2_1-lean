module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Tactic

@[expose] public section

namespace CriticalCollapse.BdFam

open Set MeasureTheory intervalIntegral

/-- Graph node BD-DEC (P65-BONDI-DIFFS section 2.1): the exact algebraic
decomposition compares only matching endpoints, in independent charts. -/
theorem bdDec_identity (fe f : ℝ → ℝ) (ae a be b lambda : ℝ) :
    fe be - lambda * f b = (fe ae - lambda * f a) +
      (fe be - fe ae) - lambda * (f b - f a) := by ring

/-- Graph node BD-DEC (P65-BONDI-DIFFS section 2.1): FTC in one chart,
with one-sided derivatives on the closed interval. -/
theorem variation_le_integral {f df : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivWithinAt f (df x) (Ioi x) x)
    (hi : IntervalIntegrable df volume a b) :
    |f b - f a| ≤ ∫ x in a..b, |df x| := by
  rw [← integral_eq_sub_of_hasDeriv_right_of_le hab hcont hd hi]
  exact abs_integral_le_integral_abs hab

/-- Graph node BD-DEC (P65-BONDI-DIFFS L.97–102): independent-chart
integral bound. These slice regularity and integrability clauses are supplied
by closed-strip REG and the background extension, after Bondi conversion.
No value of one solution at an interior point of the other chart appears. -/
theorem bdDec_of_inputs {fe f de d : ℝ → ℝ} {ae a be b lambda : ℝ}
    (hae : ae ≤ be) (ha : a ≤ b) (hl : |lambda| ≤ 1)
    (hRR654REG : ContinuousOn fe (Icc ae be) ∧
      (∀ x ∈ Ioo ae be, HasDerivWithinAt fe (de x) (Ioi x) x) ∧
      IntervalIntegrable de volume ae be)
    (hBackgroundExtension : ContinuousOn f (Icc a b) ∧
      (∀ x ∈ Ioo a b, HasDerivWithinAt f (d x) (Ioi x) x) ∧
      IntervalIntegrable d volume a b) :
    |fe be - lambda * f b| ≤ |fe ae - lambda * f a| +
      (∫ x in ae..be, |de x|) + ∫ x in a..b, |d x| := by
  have he := variation_le_integral hae hRR654REG.1 hRR654REG.2.1 hRR654REG.2.2
  have hb := variation_le_integral ha hBackgroundExtension.1
    hBackgroundExtension.2.1 hBackgroundExtension.2.2
  calc
    _ = |(fe ae - lambda * f a) + (fe be - fe ae) - lambda * (f b - f a)| :=
      congrArg abs (bdDec_identity fe f ae a be b lambda)
    _ ≤ |fe ae - lambda * f a| + |fe be - fe ae| + |lambda * (f b - f a)| :=
      (abs_sub _ _).trans (by gcongr; exact abs_add_le _ _)
    _ ≤ |fe ae - lambda * f a| + |fe be - fe ae| + |f b - f a| := by
      rw [abs_mul]
      gcongr
      exact mul_le_of_le_one_left (abs_nonneg _) hl
    _ ≤ _ := by gcongr

/-- Graph node BD-DEC, slope-integral application (P65-BONDI-DIFFS L.137–139):
a constant slope majorant integrates to the chart length times the bound. -/
theorem integral_abs_le_length {d : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hi : IntervalIntegrable d volume a b)
    (hbound : ∀ x ∈ Icc a b, |d x| ≤ M) :
    (∫ x in a..b, |d x|) ≤ (b - a) * M := by
  calc
    _ ≤ ∫ _x in a..b, M := integral_mono_on hab hi.norm intervalIntegrable_const
      (by simpa only [Real.norm_eq_abs] using hbound)
    _ = _ := by simp

/-- Graph node BD-K, slope-integral estimate (P65-BONDI-DIFFS L.137–139).
This upper bound also holds for the totalized Bochner integral, so its use
with a separately proved BD-DEC needs no additional integrability premise. -/
theorem integral_abs_le_length_of_bound {d : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hbound : ∀ x ∈ Icc a b, |d x| ≤ M) :
    (∫ x in a..b, |d x|) ≤ (b - a) * M := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun x => |d x|) (C := M) (a := a) (b := b)
    (fun x hx => by
      rw [uIoc_of_le hab] at hx
      simpa only [Real.norm_eq_abs, abs_abs] using hbound x ⟨hx.1.le, hx.2⟩)
  simp only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at h
  exact (le_abs_self _).trans (h.trans_eq (by ring))

/-- Graph node BD-DEC, REG calculus (P65-BONDI-DIFFS L.97–102):
closed-interval classical C1 supplies continuity, one-sided derivative
identities and derivative integrability, including degenerate intervals. -/
theorem slice_REG {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ContDiffOn ℝ 1 f (Icc a b)) :
    ContinuousOn f (Icc a b) ∧
      (∀ x ∈ Ioo a b, HasDerivWithinAt f (derivWithin f (Icc a b) x) (Ioi x) x) ∧
      IntervalIntegrable (derivWithin f (Icc a b)) volume a b := by
  by_cases hablt : a < b
  · refine ⟨h.continuousOn, ?_, ?_⟩
    · intro x hx
      have hd := (h.differentiableOn one_ne_zero x ⟨hx.1.le, hx.2.le⟩).hasDerivWithinAt
      exact (hd.hasDerivAt (Icc_mem_nhds hx.1 hx.2)).hasDerivWithinAt
    · exact (h.continuousOn_derivWithin (uniqueDiffOn_Icc hablt) (by norm_num)).intervalIntegrable_of_Icc hab
  · have he : a = b := le_antisymm hab (not_lt.mp hablt)
    subst b
    exact ⟨h.continuousOn, by simp, by simp⟩

/-- Graph node BD-DEC (P65-BONDI-DIFFS L.97–102), classical C1 form:
both derivative integrals follow from the stated closed-domain REG
convention; integrability is proved rather than imposed. -/
theorem bdDec_contDiffOn {fe f : ℝ → ℝ} {ae a be b lambda : ℝ}
    (hae : ae ≤ be) (ha : a ≤ b) (hl : |lambda| ≤ 1)
    (hRR654REG : ContDiffOn ℝ 1 fe (Icc ae be))
    (hBackgroundExtension : ContDiffOn ℝ 1 f (Icc a b)) :
    |fe be - lambda * f b| ≤ |fe ae - lambda * f a| +
      (∫ x in ae..be, |derivWithin fe (Icc ae be) x|) +
      ∫ x in a..b, |derivWithin f (Icc a b) x| :=
  bdDec_of_inputs hae ha hl (slice_REG hae hRR654REG) (slice_REG ha hBackgroundExtension)

end CriticalCollapse.BdFam

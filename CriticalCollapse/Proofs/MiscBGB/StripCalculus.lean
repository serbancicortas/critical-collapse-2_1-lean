module

public import CriticalCollapse.Proofs.BdBondi.Identities
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic

@[expose] public section

namespace CriticalCollapse.MiscBGB

open Set Gt36 BdBondi MeasureTheory intervalIntegral

/-- Graph node BD-DEC (P65-BONDI-DIFFS section 2.1): FTC in one chart,
with one-sided derivatives on the closed interval. -/
theorem variation_le_integral {f df : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivWithinAt f (df x) (Ioi x) x)
    (hi : IntervalIntegrable df volume a b) :
    |f b - f a| ≤ ∫ x in a..b, |df x| := by
  rw [← integral_eq_sub_of_hasDeriv_right_of_le hab hcont hd hi]
  exact abs_integral_le_integral_abs hab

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

/-- Graph node BD-DEC, slice calculus (P65-BONDI-DIFFS L.99–102):
C1 within a closed chart supplies the correct frozen partialV as the
slice derivative, and supplies integrability. No derivative identification
or integrability is assumed. -/
theorem chart_slice_REG {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {u a b : ℝ}
    (hab : a ≤ b) (hD : UniqueDiffOn ℝ D)
    (hDomain : ∀ x ∈ Icc a b, (u, x) ∈ D)
    (hf : ContDiffOn ℝ 1 f D) :
    ContinuousOn (fun x => f (u, x)) (Icc a b) ∧
      (∀ x ∈ Ioo a b, HasDerivWithinAt (fun y => f (u, y))
        (partialV D f (u, x)) (Ioi x) x) ∧
      IntervalIntegrable (fun x => partialV D f (u, x)) volume a b := by
  have hc : ContinuousOn (fun x => (u, x)) (Icc a b) :=
    (continuous_const.prodMk continuous_id).continuousOn
  refine ⟨hf.continuousOn.comp hc hDomain, ?_, ?_⟩
  · intro x hx
    have hd := (hf.differentiableOn one_ne_zero (u, x)
      (hDomain x ⟨hx.1.le, hx.2.le⟩)).hasFDerivWithinAt.comp_hasDerivWithinAt x
      ((hasDerivWithinAt_const x (Icc a b) u).prodMk (hasDerivWithinAt_id x (Icc a b)))
      hDomain
    have hd' : HasDerivWithinAt (fun y => f (u, y)) (partialV D f (u, x)) (Icc a b) x := hd
    exact (hd'.hasDerivAt (Icc_mem_nhds hx.1 hx.2)).hasDerivWithinAt
  · have hd : ContDiffOn ℝ 0 (partialV D f) D := Calc.contDiffOn_partialV hD hf
    exact (hd.continuousOn.comp hc hDomain).intervalIntegrable_of_Icc hab

/-- Graph node BD-R, calculus for BDFAM-CLOSE section 2.1(ii):
closed-chart C1 regularity supplies the frozen partialU on a horizontal slice. -/
theorem chart_slice_U_REG {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {v a b : ℝ}
    (hab : a ≤ b) (hD : UniqueDiffOn ℝ D)
    (hDomain : ∀ x ∈ Icc a b, (x, v) ∈ D)
    (hf : ContDiffOn ℝ 1 f D) :
    ContinuousOn (fun x => f (x, v)) (Icc a b) ∧
      (∀ x ∈ Ioo a b, HasDerivWithinAt (fun y => f (y, v))
        (partialU D f (x, v)) (Ioi x) x) ∧
      IntervalIntegrable (fun x => partialU D f (x, v)) volume a b := by
  have hc : ContinuousOn (fun x => (x, v)) (Icc a b) :=
    (continuous_id.prodMk continuous_const).continuousOn
  refine ⟨hf.continuousOn.comp hc hDomain, ?_, ?_⟩
  · intro x hx
    have hd := (hf.differentiableOn one_ne_zero (x, v)
      (hDomain x ⟨hx.1.le, hx.2.le⟩)).hasFDerivWithinAt.comp_hasDerivWithinAt x
      ((hasDerivWithinAt_id x (Icc a b)).prodMk (hasDerivWithinAt_const x (Icc a b) v))
      hDomain
    have hd' : HasDerivWithinAt (fun y => f (y, v)) (partialU D f (x, v)) (Icc a b) x := hd
    exact (hd'.hasDerivAt (Icc_mem_nhds hx.1 hx.2)).hasDerivWithinAt
  · have hd : ContDiffOn ℝ 0 (partialU D f) D := Calc.contDiffOn_partialU hD hf
    exact (hd.continuousOn.comp hc hDomain).intervalIntegrable_of_Icc hab

/-- Graph node BD-R, calculus for BDFAM-CLOSE section 2.1(i):
a vertical slice varies by at most its length times a frozen derivative bound. -/
theorem chart_variation_V {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {u a b M : ℝ}
    (hab : a ≤ b) (hD : UniqueDiffOn ℝ D)
    (hDomain : ∀ x ∈ Icc a b, (u, x) ∈ D)
    (hf : ContDiffOn ℝ 1 f D)
    (hbound : ∀ x ∈ Icc a b, |partialV D f (u, x)| ≤ M) :
    |f (u, b) - f (u, a)| ≤ (b - a) * M := by
  have h := chart_slice_REG hab hD hDomain hf
  exact (variation_le_integral hab h.1 h.2.1 h.2.2).trans
    (integral_abs_le_length hab h.2.2 hbound)

/-- Graph node BD-R, calculus for BDFAM-CLOSE section 2.1(ii):
a horizontal slice varies by at most its length times a frozen derivative bound. -/
theorem chart_variation_U {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {v a b M : ℝ}
    (hab : a ≤ b) (hD : UniqueDiffOn ℝ D)
    (hDomain : ∀ x ∈ Icc a b, (x, v) ∈ D)
    (hf : ContDiffOn ℝ 1 f D)
    (hbound : ∀ x ∈ Icc a b, |partialU D f (x, v)| ≤ M) :
    |f (b, v) - f (a, v)| ≤ (b - a) * M := by
  have h := chart_slice_U_REG hab hD hDomain hf
  exact (variation_le_integral hab h.1 h.2.1 h.2.2).trans
    (integral_abs_le_length hab h.2.2 hbound)

end CriticalCollapse.MiscBGB

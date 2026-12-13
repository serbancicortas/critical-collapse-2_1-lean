module

public import CriticalCollapse.Proofs.Upg277.FourthSobolev

@[expose] public section
namespace CriticalCollapse.Upg277
open Set MeasureTheory intervalIntegral
open scoped ENNReal

/-- Graph node H4-GLUE#ac-pasting:
the matched third jet has weak derivative equal to its pointwise fourth
jet. The displayed integration-by-parts identity contains no point mass
at zero; all test-function derivatives are within the source interval. -/
theorem h4Glue_weak_derivative_of_integrable {a b : ℝ} {g g' : ℝ → ℝ}
    (ha : a < 0) (hb : 0 < b) (hg : ContinuousOn g (Icc a b))
    (hd : ∀ x ∈ Ioo a b, x ≠ 0 → HasDerivAt g (g' x) x)
    (hi : IntegrableOn g' (Icc a b)) :
    AbsolutelyContinuousOnInterval g a b ∧
    ∀ ψ : ℝ → ℝ, ContDiffOn ℝ 1 ψ (Icc a b) → ψ a=0 → ψ b=0 →
      (∫ x in a..b, g x*derivWithin ψ (Icc a b) x) = -(∫ x in a..b, g' x*ψ x) := by
  have hac := h4Glue_absolutelyContinuous_of_integrable ha hb hg hd hi
  refine ⟨hac,?_⟩
  intro ψ hψ hψa hψb
  have hab : a ≤ b := (ha.trans hb).le
  have hψac : AbsolutelyContinuousOnInterval ψ a b :=
    (show ContDiffOn ℝ 1 ψ (uIcc a b) by rwa [uIcc_of_le hab]).absolutelyContinuousOnInterval
  have hparts := hac.integral_mul_deriv_eq_deriv_mul hψac
  have hleft : (∫ x in a..b, g x*derivWithin ψ (Icc a b) x) = ∫ x in a..b, g x*deriv ψ x := by
    apply integral_congr_uIoo
    intro x hx
    rw [uIoo_of_le hab] at hx
    change g x*derivWithin ψ (Icc a b) x=g x*deriv ψ x
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
  have hright : (∫ x in a..b, deriv g x*ψ x) = ∫ x in a..b, g' x*ψ x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [volume.ae_ne (0:ℝ),volume.ae_ne b] with x hx0 hxb hx
    rw [uIoc_of_le hab] at hx
    rw [(hd x ⟨hx.1,lt_of_le_of_ne hx.2 hxb⟩ hx0).deriv]
  rw [hleft,← hright]
  simpa only [hψa,hψb,mul_zero,sub_zero,zero_sub] using hparts

/-- Graph node H4-GLUE#ac-pasting, n=4:
the source singular bound yields AC, the weak-derivative identity and
the full range 0<p<23/9, so in particular L2, on the closed interval.
No measurability or pre-existing AC premise is added. -/
theorem h4Glue_acPasting_n4 {a b C : ℝ} {g g' : ℝ → ℝ}
    (ha : a < 0) (hb : 0 < b) (hC : 0 ≤ C) (hg : ContinuousOn g (Icc a b))
    (hd : ∀ x ∈ Ioo a b, x ≠ 0 → HasDerivAt g (g' x) x)
    (hbound : ∀ x ∈ Icc a b, x ≠ 0 → |g' x| ≤ C*(1+|x|^(-(9/23:ℝ)))) :
    AbsolutelyContinuousOnInterval g a b ∧
    (∀ ψ : ℝ → ℝ, ContDiffOn ℝ 1 ψ (Icc a b) → ψ a=0 → ψ b=0 →
      (∫ x in a..b, g x*derivWithin ψ (Icc a b) x) = -(∫ x in a..b, g' x*ψ x)) ∧
    ∀ p : ℝ, 0 < p → p < 23/9 → MemLp g' (ENNReal.ofReal p) (volume.restrict (Icc a b)) := by
  have hm := h4Glue_fourth_aestronglyMeasurable hd
  have hLp (p : ℝ) (hp : 0 < p) (hpmax : p < 23/9) :
      MemLp g' (ENNReal.ofReal p) (volume.restrict (Icc a b)) :=
    h4Glue_fourth_memLp_of_bound ha hb hp hpmax hC hm hbound
  have hL1 := hLp 1 (by norm_num) (by norm_num)
  rw [ENNReal.ofReal_one,memLp_one_iff_integrable] at hL1
  obtain ⟨hac,hweak⟩ := h4Glue_weak_derivative_of_integrable ha hb hg hd hL1
  exact ⟨hac,hweak,hLp⟩

/-- Graph node H4-GLUE#ac-pasting, n>=5:
a bounded fourth jet gives AC, its weak-derivative identity and L-infinity
on the whole interval. Its value at zero is irrelevant to these classes. -/
theorem h4Glue_acPasting_bounded {a b C : ℝ} {g g' : ℝ → ℝ}
    (ha : a < 0) (hb : 0 < b) (hC : 0 ≤ C) (hg : ContinuousOn g (Icc a b))
    (hd : ∀ x ∈ Ioo a b, x ≠ 0 → HasDerivAt g (g' x) x)
    (hbound : ∀ x ∈ Icc a b, x ≠ 0 → |g' x| ≤ C) :
    AbsolutelyContinuousOnInterval g a b ∧
    (∀ ψ : ℝ → ℝ, ContDiffOn ℝ 1 ψ (Icc a b) → ψ a=0 → ψ b=0 →
      (∫ x in a..b, g x*derivWithin ψ (Icc a b) x) = -(∫ x in a..b, g' x*ψ x)) ∧
    MemLp g' ⊤ (volume.restrict (Icc a b)) := by
  have hm := h4Glue_fourth_aestronglyMeasurable hd
  have hLp (p : ℝ≥0∞) : MemLp g' p (volume.restrict (Icc a b)) := by
    apply (memLp_const C).of_le hm
    filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae (volume.ae_ne (0:ℝ))] with x hx hx0
    simpa only [Real.norm_eq_abs,abs_of_nonneg hC] using hbound x hx hx0
  obtain ⟨hac,hweak⟩ := h4Glue_weak_derivative_of_integrable ha hb hg hd (memLp_one_iff_integrable.mp (hLp 1))
  exact ⟨hac,hweak,hLp ⊤⟩

end CriticalCollapse.Upg277

module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set MeasureTheory

/-- Graph node STRIP2-B (STRIP2-CLOSE §§2.6–2.7): Cauchy–Schwarz
on a closed bootstrap rectangle. All measurability and convergence
follow from continuity, including when a side of the rectangle collapses. -/
theorem strip2B_rectangleCauchySchwarz {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) {f g : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b ×ˢ Icc c d))
    (hg : ContinuousOn g (Icc a b ×ˢ Icc c d)) :
    (∫ s in a..b, ∫ t in c..d, |f (s,t)| *|g (s,t)|) ≤
      Real.sqrt (∫ s in a..b, ∫ t in c..d, f (s,t)^2) *
      Real.sqrt (∫ s in a..b, ∫ t in c..d, g (s,t)^2) := by
  let μ : Measure (ℝ × ℝ) := volume.restrict (Ioc a b ×ˢ Ioc c d)
  have hsub : Ioc a b ×ˢ Ioc c d ⊆ Icc a b ×ˢ Icc c d :=
    Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have hfi : Integrable (fun q => f q^2) μ :=
    ((hf.pow 2).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hsub
  have hgi : Integrable (fun q => g q^2) μ :=
    ((hg.pow 2).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hsub
  have hfg : Integrable (fun q => |f q| *|g q|) μ :=
    ((hf.abs.mul hg.abs).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set hsub
  have hfm : AEStronglyMeasurable f μ :=
    (hf.mono hsub).aestronglyMeasurable (measurableSet_Ioc.prod measurableSet_Ioc)
  have hgm : AEStronglyMeasurable g μ :=
    (hg.mono hsub).aestronglyMeasurable (measurableSet_Ioc.prod measurableSet_Ioc)
  have hfl : MemLp f 2 μ := (memLp_two_iff_integrable_sq hfm).mpr hfi
  have hgl : MemLp g 2 μ := (memLp_two_iff_integrable_sq hgm).mpr hgi
  have hCS := integral_mul_norm_le_Lp_mul_Lq
    (μ := μ) (p := (2 : ℝ)) (q := (2 : ℝ))
    (by norm_num [Real.holderConjugate_iff])
    (by simpa using hfl) (by simpa using hgl)
  simp only [Real.norm_eq_abs, Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow] at hCS
  have hconvert (F : ℝ × ℝ → ℝ) (hF : Integrable F μ) :
      (∫ q, F q ∂μ) = ∫ s in a..b, ∫ t in c..d, F (s,t) := by
    have hprod : μ = (volume.restrict (Ioc a b)).prod
        (volume.restrict (Ioc c d)) := by
      dsimp [μ]
      rw [Measure.volume_eq_prod, Measure.prod_restrict]
    rw [hprod] at hF ⊢
    rw [integral_prod F hF]
    simp only [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hcd]
  rw [hconvert _ hfg,hconvert _ hfi,hconvert _ hgi] at hCS
  exact hCS

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.7(e3)): the weighted
mixed scalar product uses incoming exponent 1-a on the dissipative
energy. The two weighted squares and their convergence are derived
from the actual continuous fields on the negative rectangle. -/
theorem strip2B_weightedMixedIntegral {u uEnd VEnd V a : ℝ}
    (hu : u ≤ uEnd) (huEnd : uEnd < 0) (hV : VEnd ≤ V)
    {f g : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Icc u uEnd ×ˢ Icc VEnd V))
    (hg : ContinuousOn g (Icc u uEnd ×ˢ Icc VEnd V)) :
    (∫ s in u..uEnd, ∫ t in VEnd..V, |f (s,t)| *|g (s,t)|) ≤
      Real.sqrt (∫ s in u..uEnd, ∫ t in VEnd..V, |s|^a*f (s,t)^2) *
      Real.sqrt (∫ s in u..uEnd, ∫ t in VEnd..V, |s|^(-a)*g (s,t)^2) := by
  let R := Icc u uEnd ×ˢ Icc VEnd V
  have hpos : ∀ q ∈ R, 0 < |q.1| :=
    fun q hq => abs_pos.mpr (hq.1.2.trans_lt huEnd).ne
  have hc (z : ℝ) : ContinuousOn (fun q : ℝ × ℝ => |q.1|^z) R :=
    continuous_fst.abs.continuousOn.rpow_const (fun q hq => Or.inl (hpos q hq).ne')
  have hh := strip2B_rectangleCauchySchwarz hu hV
    ((hc (a/2)).mul hf) ((hc (-a/2)).mul hg)
  simp only [Pi.mul_apply] at hh
  have hmul : ∀ q ∈ R,
      |(|q.1|^(a/2)*f q)| *|(|q.1|^(-a/2)*g q)| = |f q| *|g q| := by
    intro q hq
    rw [abs_mul,abs_mul,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg q.1) _),
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg q.1) _)]
    calc
      _ = (|q.1|^(a/2)*|q.1|^(-a/2))*(|f q| *|g q|) := by ring
      _ = _ := by
        rw [← Real.rpow_add (hpos q hq), show a/2+-a/2 = 0 by ring,
          Real.rpow_zero,one_mul]
  have hsquare (z : ℝ) (F : ℝ × ℝ → ℝ) : ∀ q ∈ R,
      (|q.1|^(z/2)*F q)^2 = |q.1|^z*F q^2 := by
    intro q hq
    rw [mul_pow,← Real.rpow_mul_natCast (abs_nonneg q.1)]
    congr 2
    ring
  have hcongr {F G : ℝ × ℝ → ℝ} (h : ∀ q ∈ R, F q = G q) :
      (∫ s in u..uEnd, ∫ t in VEnd..V, F (s,t)) =
        ∫ s in u..uEnd, ∫ t in VEnd..V, G (s,t) := by
    apply intervalIntegral.integral_congr
    intro s hs
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hu] at hs
    rw [uIcc_of_le hV] at ht
    exact h (s,t) ⟨hs,ht⟩
  rw [hcongr hmul,hcongr (hsquare a f)] at hh
  rw [hcongr (hsquare (-a) g)] at hh
  exact hh

end CriticalCollapse.RrChainC

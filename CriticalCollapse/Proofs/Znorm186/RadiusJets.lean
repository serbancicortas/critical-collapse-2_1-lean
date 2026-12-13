module

public import CriticalCollapse.Proofs.Znorm186.Algebra

@[expose] public section
namespace CriticalCollapse.Znorm186
open Set ZClass ReadyD179 CtxSmall3 CtxSmall CtxSmall2 SmallSet2 Loc4 Loc4b CentreExt DoubleNull

/-- Graph nodes C3X-H2, CTX-MT2:
the radius source's first derivative for arbitrary C² ball functions, within the domain. -/
theorem radiusSource_partial {D : Set (ℝ × ℝ)} {X : (ℝ × ℝ → ℝ) ×
    (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)} (Λ : ℝ)
    (hD : UniqueDiffOn ℝ D) (hr : DifferentiableOn ℝ X.1 D)
    (hw : DifferentiableOn ℝ X.2.1 D) (j : Bool) :
    EqOn (pd D j (radiusSource Λ X))
      (fun p => 2*|Λ| * Real.exp (X.2.1 p) *
        (pd D j X.1 p + X.1 p * pd D j X.2.1 p)) D := by
  intro p hp
  have h := ((hw p hp).hasFDerivWithinAt.exp.const_mul (2*|Λ|)).mul
    (hr p hp).hasFDerivWithinAt
  have hEq : fderivWithin ℝ (radiusSource Λ X) D p = _ := h.fderivWithin (hD p hp)
  rw [GC3.pd_apply, hEq]
  simp only [add_apply, smul_apply, smul_eq_mul,
    GC3.pd_apply]
  ring


/-- Graph nodes C3X-H2, CTX-MT2:
the radius source's second partial is the five-unit source product formula.
All differentiability and all derivatives are within D. -/
theorem radiusSource_second {D : Set (ℝ × ℝ)} {X : (ℝ × ℝ → ℝ) ×
    (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)} (Λ : ℝ)
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 2 X.1 D)
    (hw : ContDiffOn ℝ 2 X.2.1 D) (i j : Bool) :
    EqOn (pd D i (pd D j (radiusSource Λ X)))
      (fun p => 2*|Λ| * Real.exp (X.2.1 p) *
        (pd D i (pd D j X.1) p +
          pd D i X.1 p * pd D j X.2.1 p +
          pd D j X.1 p * pd D i X.2.1 p +
          X.1 p * pd D i X.2.1 p * pd D j X.2.1 p +
          X.1 p * pd D i (pd D j X.2.1) p)) D := by
  have hdr := hr.differentiableOn (by norm_num)
  have hdw := hw.differentiableOn (by norm_num)
  have hrt := (GC3.pd_contDiffOn hD hr j).differentiableOn one_ne_zero
  have hwt := (GC3.pd_contDiffOn hD hw j).differentiableOn one_ne_zero
  have hfirst := radiusSource_partial Λ hD hdr hdw j
  intro p hp
  rw [GC3.pd_congr hfirst i hp]
  have hE := (hdw p hp).hasFDerivWithinAt.exp
  have hInner := (hrt p hp).hasFDerivWithinAt.add
    ((hdr p hp).hasFDerivWithinAt.mul (hwt p hp).hasFDerivWithinAt)
  have hProd := (hE.const_mul (2*|Λ|)).mul hInner
  have hEq : fderivWithin ℝ (fun p => 2*|Λ| * Real.exp (X.2.1 p) *
      (pd D j X.1 p + X.1 p * pd D j X.2.1 p)) D p = _ :=
    hProd.fderivWithin (hD p hp)
  rw [GC3.pd_apply, hEq]
  simp only [add_apply, smul_apply, smul_eq_mul,
    Pi.add_apply, Pi.mul_apply, GC3.pd_apply]
  ring


end CriticalCollapse.Znorm186

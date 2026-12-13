module

public import CriticalCollapse.Proofs.Znorm186.Algebra

@[expose] public section
namespace CriticalCollapse.Znorm186
open Set ZClass ReadyD179 CtxSmall3 CtxSmall CtxSmall2 SmallSet2 Loc4 Loc4b CentreExt DoubleNull

/-- Graph nodes C3X-H2, CTX-MT2:
the scalar source derivative `N_j = Q_j W + Q W_j`, entirely within D. -/
theorem scalarSource_partial {t₀ δ : ℝ}
    {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D)
    (hR : ContDiffOn ℝ 2 (loc4R t₀ δ X.1) D)
    (hφ : ContDiffOn ℝ 2 X.2.2 D)
    (hRp : ∀ p ∈ D, loc4R t₀ δ X.1 p ≠ 0)
    (hDom : D = deltaJ t₀ δ) (j : Bool) :
    EqOn (pd D j (scalarSource t₀ δ X))
      (fun p => pd D j (fun p => (loc4R t₀ δ X.1 p)⁻¹) p *
        (-pd D true (loc4R t₀ δ X.1) p * pd D true X.2.2 p +
          pd D false (loc4R t₀ δ X.1) p * pd D false X.2.2 p) +
        (loc4R t₀ δ X.1 p)⁻¹ *
          (-pd D j (pd D true (loc4R t₀ δ X.1)) p * pd D true X.2.2 p -
            pd D true (loc4R t₀ δ X.1) p * pd D j (pd D true X.2.2) p +
            pd D j (pd D false (loc4R t₀ δ X.1)) p * pd D false X.2.2 p +
            pd D false (loc4R t₀ δ X.1) p * pd D j (pd D false X.2.2) p)) D := by
  subst D
  let D := deltaJ t₀ δ
  have hQ : DifferentiableOn ℝ (fun p => (loc4R t₀ δ X.1 p)⁻¹) D :=
    (hR.inv hRp).differentiableOn (by norm_num)
  have hRρ := (GC3.pd_contDiffOn hD hR true).differentiableOn one_ne_zero
  have hRt := (GC3.pd_contDiffOn hD hR false).differentiableOn one_ne_zero
  have hφρ := (GC3.pd_contDiffOn hD hφ true).differentiableOn one_ne_zero
  have hφt := (GC3.pd_contDiffOn hD hφ false).differentiableOn one_ne_zero
  intro p hp
  have hU := (hRρ p hp).hasFDerivWithinAt.neg.mul (hφρ p hp).hasFDerivWithinAt
  have hV := (hRt p hp).hasFDerivWithinAt.mul (hφt p hp).hasFDerivWithinAt
  have hprod := (hQ p hp).hasFDerivWithinAt.mul (hU.add hV)
  have heq : fderivWithin ℝ (scalarSource t₀ δ X) D p = _ := hprod.fderivWithin (hD p hp)
  rw [GC3.pd_apply,heq]
  dsimp only [D]
  simp only [add_apply,smul_apply,smul_eq_mul,neg_apply,Pi.neg_apply,Pi.mul_apply,Pi.add_apply,GC3.pd_apply]
  ring

/-- Graph node C3X-H2: reciprocal second partials
are `2Q³R_iR_j-Q²R_ij`; all derivatives are within the source domain. -/
theorem reciprocal_second {D : Set (ℝ × ℝ)} {R : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hR : ContDiffOn ℝ 2 R D)
    (hRp : ∀ p ∈ D, R p ≠ 0) (i j : Bool) :
    EqOn (pd D i (pd D j (fun p => (R p)⁻¹)))
      (fun p => 2*(R p)⁻¹^3*pd D i R p*pd D j R p -
        (R p)⁻¹^2*pd D i (pd D j R) p) D := by
  have hQ := hR.inv hRp
  have hQd := hQ.differentiableOn (by norm_num)
  have hRjd := (GC3.pd_contDiffOn hD hR j).differentiableOn one_ne_zero
  have hfirst := GC3.pd_inv hD (hR.differentiableOn (by norm_num)) hRp j
  intro p hp
  rw [GC3.pd_congr hfirst i hp]
  have hder := (((hRjd p hp).hasFDerivWithinAt.mul
    ((hQd p hp).hasFDerivWithinAt.mul (hQd p hp).hasFDerivWithinAt)).const_mul (-1))
  have heq : fderivWithin ℝ (fun x => (-1:ℝ)*(pd D j R x*((R x)⁻¹*(R x)⁻¹))) D p = _ :=
    hder.fderivWithin (hD p hp)
  rw [GC3.pd_apply,heq]
  simp only [add_apply,smul_apply,smul_eq_mul,Pi.mul_apply]
  have hi := GC3.pd_inv hD (hR.differentiableOn (by norm_num)) hRp i hp
  rw [GC3.pd_apply] at hi
  change (fderivWithin ℝ R⁻¹ D p) (if i then (1,0) else (0,1)) = _ at hi
  rw [hi]
  simp only [GC3.pd_apply,Pi.inv_apply]
  ring

end CriticalCollapse.Znorm186

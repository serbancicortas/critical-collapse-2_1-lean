module

public import CriticalCollapse.Proofs.Znorm186.All
public import CriticalCollapse.Proofs.Znorm195.AssemblyMT2
public import CriticalCollapse.Proofs.C3xH2_198.Root

@[expose] public section
namespace CriticalCollapse.C3xH3_200
open Set ZClass ReadyD179 Znorm186 Loc4 Loc4b Flat Abel GtCt14 Loc4Tame157
open scoped ENNReal

/-- Graph node C3X-H3: real Z bounds add. -/
theorem norm_add {D : Set (ℝ × ℝ)} {α a b : ℝ} {f g : ℝ × ℝ → ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : zNorm α D f ≤ ENNReal.ofReal a) (hg : zNorm α D g ≤ ENNReal.ofReal b) :
    zNorm α D (fun p => f p+g p) ≤ ENNReal.ofReal (a+b) := by
  exact (zNorm_add α D f g).trans ((add_le_add hf hg).trans_eq (ENNReal.ofReal_add ha hb).symm)

/-- Graph node C3X-H3: real Z bounds subtract. -/
theorem norm_sub {D : Set (ℝ × ℝ)} {α a b : ℝ} {f g : ℝ × ℝ → ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : zNorm α D f ≤ ENNReal.ofReal a) (hg : zNorm α D g ≤ ENNReal.ofReal b) :
    zNorm α D (fun p => f p-g p) ≤ ENNReal.ofReal (a+b) := by
  exact (zNorm_sub α D f g).trans ((add_le_add hf hg).trans_eq (ENNReal.ofReal_add ha hb).symm)

/-- Graph node C3X-H3: twice differentiating a product within D. -/
theorem pd_mul_two {D : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D)
    {f g : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f D) (hg : ContDiffOn ℝ 2 g D)
    (i j : Bool) :
    EqOn (pd D i (pd D j (fun p => f p*g p)))
      (fun p => pd D i (pd D j f) p*g p + pd D j f p*pd D i g p +
        pd D i f p*pd D j g p + f p*pd D i (pd D j g) p) D := by
  have df := hf.differentiableOn (by norm_num)
  have dg := hg.differentiableOn (by norm_num)
  have dfj := (GC3.pd_contDiffOn hu hf j).differentiableOn one_ne_zero
  have dgj := (GC3.pd_contDiffOn hu hg j).differentiableOn one_ne_zero
  have hfirst : EqOn (pd D j (fun p => f p*g p))
      (fun p => pd D j f p*g p+f p*pd D j g p) D := by
    intro p hp
    have he := GC3.pd_mul hu df dg j hp
    change pd D j (fun p => f p*g p) p = _ at he
    rw [he]
    simp only [Pi.add_apply,Pi.mul_apply]
    ring
  intro p hp
  rw [GC3.pd_congr hfirst i hp]
  have hd := (((dfj p hp).hasFDerivWithinAt.mul (dg p hp).hasFDerivWithinAt).add
    ((df p hp).hasFDerivWithinAt.mul (dgj p hp).hasFDerivWithinAt))
  have heq : fderivWithin ℝ (fun p => pd D j f p*g p+f p*pd D j g p) D p = _ :=
    hd.fderivWithin (hu p hp)
  rw [GC3.pd_apply, heq]
  simp only [add_apply,smul_apply,smul_eq_mul,GC3.pd_apply]
  ring

/-- Graph node C3X-H3: three time derivatives of a product within D. -/
theorem pd_mul_three {D : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D)
    {f g : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 3 f D) (hg : ContDiffOn ℝ 3 g D) :
    EqOn (pd D false (pd D false (pd D false (fun p => f p*g p))))
      (fun p => pd D false (pd D false (pd D false f)) p*g p +
        3*(pd D false (pd D false f) p*pd D false g p) +
        3*(pd D false f p*pd D false (pd D false g) p) +
        f p*pd D false (pd D false (pd D false g)) p) D := by
  have df := hf.differentiableOn (by norm_num)
  have dg := hg.differentiableOn (by norm_num)
  have hf1 := GC3.pd_contDiffOn hu hf false
  have hg1 := GC3.pd_contDiffOn hu hg false
  have df1 := hf1.differentiableOn (by norm_num)
  have dg1 := hg1.differentiableOn (by norm_num)
  have df2 := (GC3.pd_contDiffOn hu hf1 false).differentiableOn one_ne_zero
  have dg2 := (GC3.pd_contDiffOn hu hg1 false).differentiableOn one_ne_zero
  intro p hp
  rw [GC3.pd_congr (pd_mul_two hu (hf.of_le (by norm_num)) (hg.of_le (by norm_num)) false false) false hp]
  have hd := ((((df2 p hp).hasFDerivWithinAt.mul (dg p hp).hasFDerivWithinAt).add
    ((df1 p hp).hasFDerivWithinAt.mul (dg1 p hp).hasFDerivWithinAt)).add
    ((df1 p hp).hasFDerivWithinAt.mul (dg1 p hp).hasFDerivWithinAt)).add
    ((df p hp).hasFDerivWithinAt.mul (dg2 p hp).hasFDerivWithinAt)
  have heq : fderivWithin ℝ (fun p =>
      pd D false (pd D false f) p*g p + pd D false f p*pd D false g p +
      pd D false f p*pd D false g p + f p*pd D false (pd D false g) p) D p = _ :=
    hd.fderivWithin (hu p hp)
  rw [GC3.pd_apply, heq]
  simp only [add_apply,smul_apply,smul_eq_mul,GC3.pd_apply]
  ring

/-- Graph node C3X-H3: the exponential chain rule within D. -/
theorem pd_exp {D : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D)
    {f : ℝ × ℝ → ℝ} (hf : DifferentiableOn ℝ f D) (j : Bool) :
    EqOn (pd D j (fun p => Real.exp (f p)))
      (fun p => Real.exp (f p)*pd D j f p) D := by
  intro p hp
  rw [GC3.pd_apply, ((hf p hp).hasFDerivWithinAt.exp).fderivWithin (hu p hp)]
  simp only [smul_apply,smul_eq_mul,GC3.pd_apply]

end CriticalCollapse.C3xH3_200

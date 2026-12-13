module

public import CriticalCollapse.Proofs.Znorm186.RadiusJets

@[expose] public section
namespace CriticalCollapse.Znorm186
open Set ZClass ReadyD179 CtxSmall3 CtxSmall CtxSmall2 SmallSet2 Loc4 Loc4b CentreExt DoubleNull

/-- Graph nodes C3X-H2, CTX-MT2:
the five radius monomial units give the source Z bound, with only one top factor. -/
theorem radiusSource_second_zNorm_of_factors {D : Set (ℝ × ℝ)} {α Λ l Z : ℝ}
    {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 2 X.1 D) (hw : ContDiffOn ℝ 2 X.2.1 D)
    (hl : 1 ≤ l) (hZ : 0 ≤ Z) (hΛ : |Λ| ≤ l)
    (nE : zNorm α D (fun p => Real.exp (X.2.1 p)) ≤ ENNReal.ofReal l)
    (nr : zNorm α D X.1 ≤ ENNReal.ofReal l)
    (nrt : zNorm α D (pd D false X.1) ≤ ENNReal.ofReal l)
    (nrtt : zNorm α D (pd D false (pd D false X.1)) ≤ ENNReal.ofReal l)
    (nwt : zNorm α D (pd D false X.2.1) ≤ ENNReal.ofReal l)
    (nwtt : zNorm α D (pd D false (pd D false X.2.1)) ≤ ENNReal.ofReal (l+Z)) :
    zNorm α D (pd D false (pd D false (radiusSource Λ X))) ≤
      ENNReal.ofReal (10*l^4*(l+3*Z)) := by
  have hl0 : 0 ≤ l := by linarith
  have h1 := zNorm_mul_bound hl0 nrt nwt
  have h2 := zNorm_mul_bound hl0 nr nwt
  have h3 := zNorm_mul_bound (by positivity : 0 ≤ l*l) h2 nwt
  have h4 := zNorm_mul_bound hl0 nr nwtt
  have h12 := (zNorm_add α D _ _).trans (add_le_add nrtt h1)
  have h123 := (zNorm_add α D _ _).trans (add_le_add h12 h1)
  have h1234 := (zNorm_add α D _ _).trans (add_le_add h123 h3)
  have h12345 := (zNorm_add α D _ _).trans (add_le_add h1234 h4)
  have hsum : zNorm α D (fun p => pd D false (pd D false X.1) p +
      pd D false X.1 p*pd D false X.2.1 p +
      pd D false X.1 p*pd D false X.2.1 p +
      X.1 p*pd D false X.2.1 p*pd D false X.2.1 p +
      X.1 p*pd D false (pd D false X.2.1) p) ≤
      ENNReal.ofReal (l+l*l+l*l+(l*l)*l+l*(l+Z)) := by
    refine h12345.trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hfull := zNorm_mul3_le_real (α := α) (Ω := D) (2*|Λ|) l
    (l+l*l+l*l+(l*l)*l+l*(l+Z)) _ _ hl0 nE hsum
  rw [zNorm_congr (radiusSource_second Λ hD hr hw false false)]
  refine hfull.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [abs_of_nonneg (by positivity : 0 ≤ 2*|Λ|)]
  have hsq : l ≤ l^2 := by nlinarith [sq_nonneg (l-1)]
  have hcube : l^2 ≤ l^3 := by nlinarith [mul_nonneg (show 0 ≤ l-1 by linarith) (sq_nonneg l)]
  have hinner : l+l*l+l*l+(l*l)*l+l*(l+Z) ≤ 5*l^2*(l+3*Z) := by
    nlinarith [mul_nonneg hZ (show 0 ≤ 15*l^2-l by linarith)]
  calc _ ≤ 2*l*(l*(l+l*l+l*l+(l*l)*l+l*(l+Z))) := by gcongr
    _ ≤ 2*l*(l*(5*l^2*(l+3*Z))) := by gcongr
    _ = _ := by ring

/-- Graph nodes C3X-H2, CTX-MT2: pointwise
second radius-source bounds on the ball. The exponential and radius
value bounds keep the estimate cubic in the lower-order size. -/
theorem radiusSource_second_abs {D : Set (ℝ × ℝ)} {Λ L : ℝ}
    {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 2 X.1 D) (hw : ContDiffOn ℝ 2 X.2.1 D)
    (hL : 1 ≤ L) (hΛ : |Λ| ≤ L/4)
    (hE : ∀ p ∈ D, Real.exp (X.2.1 p) ≤ 2)
    (hr0 : ∀ p ∈ D, |X.1 p| ≤ 1)
    (hr1 : ∀ j : Bool, ∀ p ∈ D, |pd D j X.1 p| ≤ L)
    (hr2 : ∀ i j : Bool, ∀ p ∈ D, |pd D i (pd D j X.1) p| ≤ L)
    (hw1 : ∀ j : Bool, ∀ p ∈ D, |pd D j X.2.1 p| ≤ L)
    (hw2 : ∀ i j : Bool, ∀ p ∈ D, |pd D i (pd D j X.2.1) p| ≤ L) :
    ∀ i j : Bool, ∀ p ∈ D, |pd D i (pd D j (radiusSource Λ X)) p| ≤ 24*L^3 := by
  intro i j p hp
  rw [radiusSource_second Λ hD hr hw i j hp]
  have hL0 : 0 ≤ L := by linarith
  have hprod (a b : ℝ) (ha : |a| ≤ L) (hb : |b| ≤ L) : |a*b| ≤ L^2 := by
    rw [abs_mul]
    nlinarith [mul_le_mul ha hb (abs_nonneg b) hL0]
  have hrrww : |X.1 p*pd D i X.2.1 p*pd D j X.2.1 p| ≤ L^2 := by
    rw [abs_mul,abs_mul]
    have h := mul_le_mul_of_nonneg_left
      (mul_le_mul (hw1 i p hp) (hw1 j p hp) (abs_nonneg _) hL0) (abs_nonneg (X.1 p))
    have h' := mul_le_mul_of_nonneg_right (hr0 p hp) (sq_nonneg L)
    nlinarith
  have hrw : |X.1 p*pd D i (pd D j X.2.1) p| ≤ L := by
    rw [abs_mul]
    have := mul_le_mul (hr0 p hp) (hw2 i j p hp) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
    nlinarith
  have hA := hprod _ _ (hr1 i p hp) (hw1 j p hp)
  have hB := hprod _ _ (hr1 j p hp) (hw1 i p hp)
  have hinner : |pd D i (pd D j X.1) p + pd D i X.1 p*pd D j X.2.1 p +
      pd D j X.1 p*pd D i X.2.1 p + X.1 p*pd D i X.2.1 p*pd D j X.2.1 p +
      X.1 p*pd D i (pd D j X.2.1) p| ≤ 2*L+3*L^2 := by
    calc _ ≤ |pd D i (pd D j X.1) p| + |pd D i X.1 p*pd D j X.2.1 p| +
        |pd D j X.1 p*pd D i X.2.1 p| + |X.1 p*pd D i X.2.1 p*pd D j X.2.1 p| +
        |X.1 p*pd D i (pd D j X.2.1) p| := by
          exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
            (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)) le_rfl)
      _ ≤ _ := by linarith [hr2 i j p hp]
  have hpref : 2*|Λ| * Real.exp (X.2.1 p) ≤ L := by
    have := mul_le_mul hΛ (hE p hp) (Real.exp_nonneg _) (by linarith : 0 ≤ L/4)
    nlinarith
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*|Λ| * Real.exp (X.2.1 p))]
  have hmul := mul_le_mul hpref hinner (abs_nonneg _) hL0
  have hsq : L ≤ L^2 := by nlinarith [sq_nonneg (L-1)]
  nlinarith [mul_nonneg (show 0 ≤ L-1 by linarith) (sq_nonneg L)]

end CriticalCollapse.Znorm186

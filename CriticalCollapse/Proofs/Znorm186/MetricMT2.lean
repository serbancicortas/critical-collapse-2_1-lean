module

public import CriticalCollapse.Proofs.Znorm186.RadiusProducts
public import CriticalCollapse.Proofs.Znorm186.JetBounds

@[expose] public section
namespace CriticalCollapse.Znorm186
open Set ZClass ReadyD179 CtxSmall3 CtxSmall CtxSmall2 SmallSet2 Loc4 Loc4b CentreExt DoubleNull
open Loc4Tame157

/-- Graph node CTX-MT2: the actual lapse
source derivative obeys `4ℓ(T+3Z₂)+2kℓ²`, with every top factor
controlled by the source T and Z₂ and no new size assumption. -/
theorem ctxMt2_lapseSource_first_zNorm {Λ t₀ δ α k z₁ Z : ℝ} {F : ℝ → ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hα : 1/2 < α) (hα1 : α < 1)
    (hz₁ : 0 ≤ z₁) (hZ : 0 ≤ Z)
    {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hX : X ∈ classUJ Λ F t₀ δ)
    (hκ : LowerOrderSizeBound Λ k (deltaJ t₀ δ)
      (fun p => Real.exp (X.2.1 p)) X.1 X.2.2 (loc4R t₀ δ X.1))
    (hz : levelOneSize α (deltaJ t₀ δ) X ≤ ENNReal.ofReal z₁)
    (hz2 : levelTwoSize α (deltaJ t₀ δ) X ≤ ENNReal.ofReal Z) :
    ∀ j : Bool, zNorm α (deltaJ t₀ δ) (pd (deltaJ t₀ δ) j (lapseSource Λ t₀ δ X)) ≤
      ENNReal.ofReal (4*mt2Ell k z₁*(topTripleNorm 2 (deltaJ t₀ δ) X+3*Z)+2*k*(mt2Ell k z₁)^2) := by
  let D := deltaJ t₀ δ
  let l := mt2Ell k z₁
  let B := topTripleNorm 2 D X+3*Z
  have hk := hκ.1
  have hk0 : 0 ≤ k := by linarith
  have hl : 0 ≤ l := by dsimp [l,mt2Ell]; positivity
  have hB : 0 ≤ B := add_nonneg (topTripleNorm_nonneg _ _ _) (by positivity)
  have nφ := (ctxMt2_scalarLapse_lowerFactors hz₁ hκ hz).1
  have nω := (ctxMt2_scalarLapse_lowerFactors hz₁ hκ hz).2
  have nE := (ctxMt2_qExp_lowerFactors hδ hδ1 hα hα1 hz₁ hX hκ).2
  have nφ2 := (ctxMt2_topScalarLapse hδ hZ hX hz2).2
  have hform := lapse_partials (Λ := Λ) hδ hX.2.1 hX.2.2.1
  intro j
  have h1 := zNorm_mul3_le_real (α := α) (Ω := D) 2 l B _ _ hl (nφ false) (nφ2 j false)
  have h2 := zNorm_mul3_le_real (α := α) (Ω := D) (-2) l B _ _ hl (nφ true) (nφ2 j true)
  have h3 := zNorm_mul3_le_real (α := α) (Ω := D) (2*|Λ|) l l _ _ hl nE (nω j)
  have hEq : EqOn (pd D j (lapseSource Λ t₀ δ X))
      (fun p => 2*pd D false X.2.2 p*pd D j (pd D false X.2.2) p +
        (-2)*pd D true X.2.2 p*pd D j (pd D true X.2.2) p +
        (2*|Λ|)*Real.exp (X.2.1 p)*pd D j X.2.1 p) D := by
    intro p hp
    have hh : pd D j (lapseSource Λ t₀ δ X) p =
        2*pd D false X.2.2 p*pd D j (pd D false X.2.2) p -
        2*pd D true X.2.2 p*pd D j (pd D true X.2.2) p +
        2*|Λ| *Real.exp (X.2.1 p)*pd D j X.2.1 p := by
      cases j
      · exact (hform p hp).2
      · exact (hform p hp).1
    rw [hh]
    ring
  rw [zNorm_congr hEq]
  have h12 := (zNorm_add α D _ _).trans (add_le_add h1 h2)
  refine ((zNorm_add α D _ _).trans (add_le_add h12 h3)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),show |(-2:ℝ)| = 2 by norm_num,
    abs_of_nonneg (by positivity : 0 ≤ 2*|Λ|)]
  have hh := mul_le_mul_of_nonneg_right hκ.2.1 (sq_nonneg l)
  change 2*(l*B)+2*(l*B)+(2*|Λ|)*(l*l) ≤ 4*l*B+2*k*l^2
  nlinarith

/-- Graph node CTX-MT2: the five radius
monomial units give `2kℓ² B+8kℓ⁴`, with only the lapse second
partial treated as a top factor. -/
theorem radiusSource_second_mt2_of_factors {D : Set (ℝ × ℝ)} {α Λ k l B : ℝ}
    {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 2 X.1 D) (hw : ContDiffOn ℝ 2 X.2.1 D)
    (hk : 0 ≤ k) (hl : 1 ≤ l) (hB : 0 ≤ B) (hΛ : |Λ| ≤ k)
    (nE : zNorm α D (fun p => Real.exp (X.2.1 p)) ≤ ENNReal.ofReal l)
    (nr : zNorm α D X.1 ≤ ENNReal.ofReal l)
    (nrt : zNorm α D (pd D false X.1) ≤ ENNReal.ofReal l)
    (nrtt : zNorm α D (pd D false (pd D false X.1)) ≤ ENNReal.ofReal l)
    (nwt : zNorm α D (pd D false X.2.1) ≤ ENNReal.ofReal l)
    (nwtt : zNorm α D (pd D false (pd D false X.2.1)) ≤ ENNReal.ofReal B) :
    zNorm α D (pd D false (pd D false (radiusSource Λ X))) ≤ ENNReal.ofReal (2*k*l^2*B+8*k*l^4) := by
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
      pd D false X.1 p*pd D false X.2.1 p + pd D false X.1 p*pd D false X.2.1 p +
      X.1 p*pd D false X.2.1 p*pd D false X.2.1 p + X.1 p*pd D false (pd D false X.2.1) p) ≤
      ENNReal.ofReal (l+l*l+l*l+(l*l)*l+l*B) := by
    refine h12345.trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hfull := zNorm_mul3_le_real (α := α) (Ω := D) (2*|Λ|) l
    (l+l*l+l*l+(l*l)*l+l*B) _ _ hl0 nE hsum
  rw [zNorm_congr (radiusSource_second Λ hD hr hw false false)]
  refine hfull.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [abs_of_nonneg (by positivity : 0 ≤ 2*|Λ|)]
  have hsq : l ≤ l^2 := by nlinarith [sq_nonneg (l-1)]
  have hcube : l^2 ≤ l^3 := by nlinarith [mul_nonneg (show 0 ≤ l-1 by linarith) (sq_nonneg l)]
  have hinner : l+l*l+l*l+(l*l)*l+l*B ≤ 4*l^3+l*B := by nlinarith
  calc _ ≤ 2*k*(l*(l+l*l+l*l+(l*l)*l+l*B)) := by gcongr
    _ ≤ 2*k*(l*(4*l^3+l*B)) := by gcongr
    _ = _ := by ring

/-- Graph node CTX-MT2: the actual second
radius-source time derivative obeys the displayed source bound,
using the existing source T and Z₂ rather than a new top-size premise. -/
theorem ctxMt2_radiusSource_second_zNorm {Λ t₀ δ α k z₁ Z : ℝ} {F : ℝ → ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hα : 1/2 < α) (hα1 : α < 1)
    (hz₁ : 0 ≤ z₁) (hZ : 0 ≤ Z)
    {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hX : X ∈ classUJ Λ F t₀ δ)
    (hκ : LowerOrderSizeBound Λ k (deltaJ t₀ δ)
      (fun p => Real.exp (X.2.1 p)) X.1 X.2.2 (loc4R t₀ δ X.1))
    (hz : levelOneSize α (deltaJ t₀ δ) X ≤ ENNReal.ofReal z₁)
    (hz2 : levelTwoSize α (deltaJ t₀ δ) X ≤ ENNReal.ofReal Z) :
    zNorm α (deltaJ t₀ δ) (pd (deltaJ t₀ δ) false (pd (deltaJ t₀ δ) false (radiusSource Λ X))) ≤
      ENNReal.ofReal (2*k*(mt2Ell k z₁)^2*(topTripleNorm 2 (deltaJ t₀ δ) X+3*Z)+8*k*(mt2Ell k z₁)^4) := by
  let l := mt2Ell k z₁
  have hk := hκ.1
  have hk0 : 0 ≤ k := by linarith
  have hl : 1 ≤ l := by
    have hk3 : 1 ≤ k^3 := one_le_pow₀ hk
    dsimp [l,mt2Ell]
    nlinarith [mul_nonneg hz₁ (pow_nonneg hk0 3)]
  have nE := (ctxMt2_qExp_lowerFactors hδ hδ1 hα hα1 hz₁ hX hκ).2
  obtain ⟨nr,nrt⟩ := ctxMt2_radius_lowerFactors hδ hδ1 hα hα1 hz₁ hX hκ
  have nrtt := ctxMt2_radiusSecond_lowerFactors hz₁ hκ hz false false
  have nwt := (ctxMt2_scalarLapse_lowerFactors hz₁ hκ hz).2 false
  have nwtt := (ctxMt2_topScalarLapse hδ hZ hX hz2).1 false false
  exact radiusSource_second_mt2_of_factors (uniqueDiffOn_deltaJ t₀ hδ)
    (hX.1.of_le (by norm_num)) hX.2.1 hk0 hl
    (add_nonneg (topTripleNorm_nonneg _ _ _) (by positivity)) hκ.2.1 nE nr (nrt false) nrtt nwt nwtt

end CriticalCollapse.Znorm186

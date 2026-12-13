module

public import CriticalCollapse.Proofs.Ctx202.Difference

@[expose] public section
namespace CriticalCollapse.Ctx202
open Set ZClass ReadyD179 Znorm186 Znorm195 Loc4 Loc4b Flat Abel GtCt14 SmallSet2
open CtxSmall CtxSmall2 CtxSmall3 GtMisc DoubleNull
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/--: Delta X is componentwise subtraction of the
radius, logarithmic lapse and scalar, on their common source domain. -/
def deltaTriple (X Y : Triple) : Triple :=
  (fun p => X.1 p-Y.1 p,fun p => X.2.1 p-Y.2.1 p,fun p => X.2.2 p-Y.2.2 p)

/-- Graph node CTX-X1: Delta X has finite Z1
because each component retains one spare within-domain classical derivative. -/
theorem ctxX1_delta_finite {Λ α t₀ δ : ℝ} {F G : ℝ → ℝ} {X Y : Triple}
    (hα1 : α < 1) (hδ : 0 < δ)
    (hX : X ∈ classUJ Λ F t₀ δ) (hY : Y ∈ classUJ Λ G t₀ δ) :
    levelOneSize α (deltaJ t₀ δ) (deltaTriple X Y) < ⊤ := by
  have hfin := ctxL1_derivativeSize_finite (uniqueDiffOn_deltaJ t₀ hδ)
    (convex_deltaJ t₀ δ) (isCompact_deltaJ t₀ δ) hα1.le
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
    ⟨hfin 2 (hX.1.sub hY.1),hfin 1 (hX.2.1.sub hY.2.1)⟩,
      hfin 1 (hX.2.2.1.sub hY.2.2.1)⟩

/-- Graph node CTX-X1: within-domain first
partials commute with subtraction on the closed nondegenerate triangle. -/
theorem pd_sub_eq {D : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D)
    {f g : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f D) (hg : ContDiffOn ℝ 1 g D)
    (j : Bool) : EqOn (pd D j (fun p => f p-g p)) (fun p => pd D j f p-pd D j g p) D := by
  cases j
  · exact partialV_sub hu (hf.differentiableOn one_ne_zero) (hg.differentiableOn one_ne_zero)
  · exact partialU_sub hu (hf.differentiableOn one_ne_zero) (hg.differentiableOn one_ne_zero)

/-- Graph node CTX-X1: the scalar and lapse
first-derivative differences have Z norm at most Lambda_low + Z1(Delta X). -/
theorem ctxX1_first_differences {Λ α t₀ δ : ℝ} {F G : ℝ → ℝ} {X Y : Triple}
    (hδ : 0 < δ) (hα1 : α < 1)
    (hX : X ∈ classUJ Λ F t₀ δ) (hY : Y ∈ classUJ Λ G t₀ δ) :
    let D := deltaJ t₀ δ
    let L := lambdaLow D (deltaTriple X Y).1 (deltaTriple X Y).2.1 (deltaTriple X Y).2.2
    let Z := (levelOneSize α D (deltaTriple X Y)).toReal
    (∀ j : Bool, zNorm α D (fun p => pd D j X.2.2 p-pd D j Y.2.2 p) ≤ ENNReal.ofReal (L+Z)) ∧
    (∀ j : Bool, zNorm α D (fun p => pd D j X.2.1 p-pd D j Y.2.1 p) ≤ ENNReal.ofReal (L+Z)) := by
  dsimp only
  let D := deltaJ t₀ δ
  let dX := deltaTriple X Y
  let L := lambdaLow D dX.1 dX.2.1 dX.2.2
  let Z := (levelOneSize α D dX).toReal
  have hZfin := ctxX1_delta_finite hα1 hδ hX hY
  have hZ : levelOneSize α D dX ≤ ENNReal.ofReal Z :=
    le_of_eq (ENNReal.ofReal_toReal hZfin.ne).symm
  have hL0 : 0 ≤ L := by
    dsimp [L,lambdaLow]
    exact add_nonneg (add_nonneg (fieldOrderNorm_nonneg _ _ _) (fieldOrderNorm_nonneg _ _ _))
      (fieldOrderNorm_nonneg _ _ _)
  have hZ0 : 0 ≤ Z := ENNReal.toReal_nonneg
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  have bound {f g : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f D) (hg : ContDiffOn ℝ 2 g D)
      (hL : fieldOrderNorm 1 D (fun p => f p-g p) ≤ L)
      (hs : c3xWeightedDerivativeSize 1 α D (fun p => f p-g p) ≤ ENNReal.ofReal Z)
      (j : Bool) : zNorm α D (fun p => pd D j f p-pd D j g p) ≤ ENNReal.ofReal (L+Z) := by
    have he := pd_sub_eq hu (hf.of_le (by norm_num)) (hg.of_le (by norm_num)) j
    rw [← zNorm_congr he]
    have hb := gtCt14L_firstJet hδ ((hf.sub hg).of_le (by norm_num)) hL
    have h0 : ∀ p ∈ D, |pd D j (fun p => f p-g p) p| ≤ L := by
      intro p hp
      cases j
      · exact (hb p hp).2
      · exact (hb p hp).1
    have hsemi := (ctxL1_firstSemi_le_size j).trans hs
    exact (add_le_add (supNorm_le_ofReal h0) hsemi).trans_eq (ENNReal.ofReal_add hL0 hZ0).symm
  constructor
  · apply bound hX.2.2.1 hY.2.2.1
    · change fieldOrderNorm 1 D dX.2.2 ≤ L
      dsimp [L,lambdaLow]
      linarith [fieldOrderNorm_nonneg 2 D dX.1,fieldOrderNorm_nonneg 1 D dX.2.1]
    · exact le_add_self.trans hZ
  · apply bound hX.2.1 hY.2.1
    · change fieldOrderNorm 1 D dX.2.1 ≤ L
      dsimp [L,lambdaLow]
      linarith [fieldOrderNorm_nonneg 2 D dX.1,fieldOrderNorm_nonneg 1 D dX.2.2]
    · exact (le_add_self.trans le_self_add).trans hZ

/-- Graph node CTX-X1: the averaged-radius
value difference has Z norm at most 4 Lambda_low. -/
theorem ctxX1_radiusFactor_difference {Λ α t₀ δ : ℝ} {F G : ℝ → ℝ} {X Y : Triple}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hα : 1/2 < α) (hα1 : α < 1)
    (hX : X ∈ classUJ Λ F t₀ δ) (hY : Y ∈ classUJ Λ G t₀ δ) :
    let D := deltaJ t₀ δ
    let L := lambdaLow D (deltaTriple X Y).1 (deltaTriple X Y).2.1 (deltaTriple X Y).2.2
    zNorm α D (fun p => loc4R t₀ δ X.1 p-loc4R t₀ δ Y.1 p) ≤ ENNReal.ofReal (4*L) := by
  dsimp only
  let D := deltaJ t₀ δ
  let L := lambdaLow D (deltaTriple X Y).1 (deltaTriple X Y).2.1 (deltaTriple X Y).2.2
  let R := fieldOrderNorm 2 D (fun p => X.1 p-Y.1 p)
  have hR0 : 0 ≤ R := fieldOrderNorm_nonneg _ _ _
  have hRL : R ≤ L := by
    dsimp [R,L,lambdaLow,deltaTriple]
    linarith [fieldOrderNorm_nonneg 1 D (fun p => X.2.1 p-Y.2.1 p),
      fieldOrderNorm_nonneg 1 D (fun p => X.2.2 p-Y.2.2 p)]
  have hreg := ((ctxRepr_radiusFactor hδ hX).1.sub (ctxRepr_radiusFactor hδ hY).1).of_le (show (1:WithTop ℕ∞) ≤ 2 by norm_num)
  apply ctxL1_zNorm_le_four hδ hδ1 hα hα1 (hR0.trans hRL) hreg
  · intro p hp
    have hh := (gtCt14L_factorDifferenceBounds hδ hX hY p hp).1
    exact hh.trans ((mul_le_of_le_one_left hR0 (by linarith : δ/2 ≤ 1)).trans hRL)
  · intro j p hp
    have he := pd_sub_eq (uniqueDiffOn_deltaJ t₀ hδ)
      ((ctxRepr_radiusFactor hδ hX).1.of_le (by norm_num))
      ((ctxRepr_radiusFactor hδ hY).1.of_le (by norm_num)) j hp
    rw [he]
    have hh := (gtCt14L_factorDifferenceBounds hδ hX hY p hp).2
    cases j
    · exact hh.2.trans hRL
    · exact hh.1.trans hRL

/-- Graph node CTX-X1: first averaged-radius
derivative differences have Z norm at most Lambda_low + 3 Z1(Delta X). -/
theorem ctxX1_radiusFactor_first_difference {Λ α t₀ δ : ℝ} {F G : ℝ → ℝ} {X Y : Triple}
    (hδ : 0 < δ) (hα : 1/2 < α) (hα1 : α < 1)
    (hX : X ∈ classUJ Λ F t₀ δ) (hY : Y ∈ classUJ Λ G t₀ δ) :
    let D := deltaJ t₀ δ
    let L := lambdaLow D (deltaTriple X Y).1 (deltaTriple X Y).2.1 (deltaTriple X Y).2.2
    let Z := (levelOneSize α D (deltaTriple X Y)).toReal
    ∀ j : Bool, zNorm α D (fun p => pd D j (loc4R t₀ δ X.1) p-pd D j (loc4R t₀ δ Y.1) p) ≤
      ENNReal.ofReal (L+3*Z) := by
  dsimp only
  let D := deltaJ t₀ δ
  let dX := deltaTriple X Y
  let L := lambdaLow D dX.1 dX.2.1 dX.2.2
  let Z := (levelOneSize α D dX).toReal
  have hZfin := ctxX1_delta_finite hα1 hδ hX hY
  have hZ : levelOneSize α D dX ≤ ENNReal.ofReal Z :=
    le_of_eq (ENNReal.ofReal_toReal hZfin.ne).symm
  have hL0 := gtCt14L_nonneg D dX.1 dX.2.1 dX.2.2
  have hRL : fieldOrderNorm 2 D dX.1 ≤ L := by
    dsimp [L,lambdaLow]
    linarith [fieldOrderNorm_nonneg 1 D dX.2.1,fieldOrderNorm_nonneg 1 D dX.2.2]
  have hReq := gtCt14L_factorDifference_eq hδ hX hY
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  intro j
  have hpd := pd_sub_eq hu
    ((ctxRepr_radiusFactor hδ hX).1.of_le (by norm_num))
    ((ctxRepr_radiusFactor hδ hY).1.of_le (by norm_num)) j
  have he := (GC3.pd_congr hReq j).trans hpd
  have hs := ctxL1_avgRadius_first_zSemi hδ hα hα1 (hX.1.sub hY.1) j
  have hsemi : zSemi α D
      (fun p => pd D j (loc4R t₀ δ X.1) p-pd D j (loc4R t₀ δ Y.1) p) ≤ ENNReal.ofReal (3*Z) := by
    rw [← C3Ab3Full.zSemi_congr he]
    refine hs.trans ((mul_le_mul' le_rfl ((le_self_add.trans le_self_add).trans hZ)).trans_eq ?_)
    rw [ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hsup : ZClass.supNorm D
      (fun p => pd D j (loc4R t₀ δ X.1) p-pd D j (loc4R t₀ δ Y.1) p) ≤ ENNReal.ofReal L := by
    apply supNorm_le_ofReal
    intro p hp
    have hh := (gtCt14L_factorDifferenceBounds hδ hX hY p hp).2
    cases j
    · exact hh.2.trans hRL
    · exact hh.1.trans hRL
  exact (add_le_add hsup hsemi).trans_eq (ENNReal.ofReal_add hL0 (by positivity)).symm

/-- Graph node CTX-X1: the exponential difference
has Z norm at most 16 k squared Lambda_low, derived by first-jet calculus. -/
theorem ctxX1_exp_difference {Λ α t₀ δ k : ℝ} {F G : ℝ → ℝ} {X Y : Triple}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hα : 1/2 < α) (hα1 : α < 1)
    (hX : X ∈ classUJ Λ F t₀ δ) (hY : Y ∈ classUJ Λ G t₀ δ)
    (hbX : LowerOrderSizeBound Λ k (deltaJ t₀ δ)
      (fun p => Real.exp (X.2.1 p)) X.1 X.2.2 (loc4R t₀ δ X.1))
    (hbY : LowerOrderSizeBound Λ k (deltaJ t₀ δ)
      (fun p => Real.exp (Y.2.1 p)) Y.1 Y.2.2 (loc4R t₀ δ Y.1)) :
    let D := deltaJ t₀ δ
    let L := lambdaLow D (deltaTriple X Y).1 (deltaTriple X Y).2.1 (deltaTriple X Y).2.2
    zNorm α D (fun p => Real.exp (X.2.1 p)-Real.exp (Y.2.1 p)) ≤ ENNReal.ofReal (16*k^2*L) := by
  dsimp only
  let D := deltaJ t₀ δ
  let dX := deltaTriple X Y
  let L := lambdaLow D dX.1 dX.2.1 dX.2.2
  have hL0 := gtCt14L_nonneg D dX.1 dX.2.1 dX.2.2
  have hWL : fieldOrderNorm 1 D dX.2.1 ≤ L := by
    dsimp [L,lambdaLow]
    linarith [fieldOrderNorm_nonneg 2 D dX.1,fieldOrderNorm_nonneg 1 D dX.2.2]
  have hk := hbX.1
  have hk0 : 0 ≤ k := by linarith
  have hx := lower_order_bridge hδ hX hbX
  have hy := lower_order_bridge hδ hY hbY
  have hwX : ContDiffOn ℝ 1 X.2.1 D := hX.2.1.of_le (by norm_num)
  have hwY : ContDiffOn ℝ 1 Y.2.1 D := hY.2.1.of_le (by norm_num)
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  have hvalue (p : ℝ × ℝ) (hp : p ∈ D) : |X.2.1 p-Y.2.1 p| ≤ L :=
    ((gtCt14L_metricDifferenceBounds hδ hδ1 hX hY p hp).2.2.2.1).trans hWL
  have hexp (p : ℝ × ℝ) (hp : p ∈ D) :
      |Real.exp (X.2.1 p)-Real.exp (Y.2.1 p)| ≤ k*L :=
    (gtCt14L_expDifference (hx.exponential p hp) (hy.exponential p hp)).trans
      (mul_le_mul_of_nonneg_left (hvalue p hp) hk0)
  have hfirst : ∀ j : Bool, ∀ p ∈ D,
      |pd D j (fun p => Real.exp (X.2.1 p)-Real.exp (Y.2.1 p)) p| ≤ 2*k^2*L := by
    intro j p hp
    rw [pd_sub_eq hu hwX.exp hwY.exp j hp]
    have hdx := partial_exp (hu p hp) (hwX.differentiableOn one_ne_zero p hp)
    have hdy := partial_exp (hu p hp) (hwY.differentiableOn one_ne_zero p hp)
    have hd : |pd D j X.2.1 p-pd D j Y.2.1 p| ≤ L := by
      have hh := gtCt14Uniqueness_firstDifference hδ hwX hwY hp
      cases j
      · exact hh.2.trans hWL
      · exact hh.1.trans hWL
    have hbase : |pd D j Y.2.1 p| ≤ k := by
      simpa only [Real.log_exp] using hbY.2.2.2.2.2.2.1 j p hp
    have heX : |Real.exp (X.2.1 p)| ≤ k := by
      rw [abs_of_pos (Real.exp_pos _)]
      exact (Real.exp_le_exp.mpr (le_abs_self _)).trans (hx.exponential p hp)
    have hformula : pd D j (fun q => Real.exp (X.2.1 q)) p = Real.exp (X.2.1 p)*pd D j X.2.1 p := by
      cases j
      · exact hdx.2
      · exact hdx.1
    have hformulaY : pd D j (fun q => Real.exp (Y.2.1 q)) p = Real.exp (Y.2.1 p)*pd D j Y.2.1 p := by
      cases j
      · exact hdy.2
      · exact hdy.1
    dsimp only
    rw [hformula,hformulaY]
    have hid : Real.exp (X.2.1 p)*pd D j X.2.1 p-Real.exp (Y.2.1 p)*pd D j Y.2.1 p =
      Real.exp (X.2.1 p)*(pd D j X.2.1 p-pd D j Y.2.1 p)+
        (Real.exp (X.2.1 p)-Real.exp (Y.2.1 p))*pd D j Y.2.1 p := by ring
    rw [hid]
    have h1 := mul_le_mul heX hd (abs_nonneg _) hk0
    have h2 := mul_le_mul (hexp p hp) hbase (abs_nonneg _) (by positivity : 0 ≤ k*L)
    have hpow : k ≤ k^2 := by nlinarith [sq_nonneg (k-1)]
    have h3 := mul_le_mul_of_nonneg_right hpow hL0
    nlinarith [abs_add_le (Real.exp (X.2.1 p)*(pd D j X.2.1 p-pd D j Y.2.1 p))
      ((Real.exp (X.2.1 p)-Real.exp (Y.2.1 p))*pd D j Y.2.1 p),
      abs_mul (Real.exp (X.2.1 p)) (pd D j X.2.1 p-pd D j Y.2.1 p),
      abs_mul (Real.exp (X.2.1 p)-Real.exp (Y.2.1 p)) (pd D j Y.2.1 p)]
  have hh := zNorm_le_of_bounds hδ hδ1 hα hα1 (hwX.exp.sub hwY.exp) hexp
    (fun p hp => ⟨hfirst true p hp,hfirst false p hp⟩)
  refine hh.trans (ENNReal.ofReal_le_ofReal ?_)
  have hpow : k ≤ k^2 := by nlinarith [sq_nonneg (k-1)]
  nlinarith [mul_le_mul_of_nonneg_right hpow hL0,mul_nonneg (sq_nonneg k) hL0]

end CriticalCollapse.Ctx202

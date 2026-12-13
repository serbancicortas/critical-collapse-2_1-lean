module

public import CriticalCollapse.Proofs.CtxSmall3.L1ZMore
public import CriticalCollapse.Proofs.ZClass.Z3
public import CriticalCollapse.Proofs.C3Ab3Full.FieldBridge

@[expose] public section

namespace CriticalCollapse.CtxSmall3

open Set CentreExt DoubleNull Loc4b Loc4 SmallSet2 CtxSmall CtxSmall2 ZClass
open scoped ENNReal

/-- The local integral average and the landed Z-class average agree at
integer weights. -/
theorem avgI_eq_rhoAvg (a : ℕ) (f : ℝ × ℝ → ℝ) :
    avgI a f = rhoAvg (a : ℝ) f := by
  funext p
  simp [avgI, rhoAvg, scaleRho, Real.rpow_natCast]

/-- Each exact second within-domain partial seminorm is a summand of
the radius order-two size in `Z₁`. -/
theorem ctxL1_secondSemi_le_size {α : ℝ} {E : Set (ℝ × ℝ)}
    {r : ℝ × ℝ → ℝ} (j₁ j₂ : Bool) :
    zSemi α E (pd E j₁ (pd E j₂ r)) ≤
      c3xWeightedDerivativeSize 2 α E r := by
  unfold c3xWeightedDerivativeSize
  have hh := le_iSup (fun d : Fin 2 → Bool =>
    zSemi α E ((List.ofFn d).foldr (fun b g => pd E b g) r))
    (fun i => if i = 0 then j₁ else j₂)
  simpa [GC3.foldr_ofFn_succ] using hh

/-- C3X-Z3 converts a second radius derivative's source Z seminorm
into that of its within-domain averaged derivative. -/
theorem ctxL1_avgSecondSemi_le {t₀ δ α : ℝ} (hα : 1/2 < α)
    (hα1 : α < 1)
    (a : ℕ) {r : ℝ × ℝ → ℝ} (hδ : 0 < δ)
    (hr : ContDiffOn ℝ 3 r (deltaJ t₀ δ))
    (j₁ j₂ : Bool) :
    zSemi α (deltaJ t₀ δ)
      (avgI a (pd (deltaJ t₀ δ) j₁
        (pd (deltaJ t₀ δ) j₂ r))) ≤
      3 * c3xWeightedDerivativeSize 2 α (deltaJ t₀ δ) r := by
  have hfin := ctxL1_derivativeSize_finite (uniqueDiffOn_deltaJ t₀ hδ)
    (convex_deltaJ t₀ δ) (isCompact_deltaJ t₀ δ) (by linarith : α ≤ 1)
    2 hr
  have hsemi := ctxL1_secondSemi_le_size (α := α)
    (E := deltaJ t₀ δ) (r := r) j₁ j₂
  have hsemiFin : zSemi α (deltaJ t₀ δ)
      (pd (deltaJ t₀ δ) j₁ (pd (deltaJ t₀ δ) j₂ r)) < ⊤ :=
    lt_of_le_of_lt hsemi hfin
  have hreg : ContinuousOn
      (pd (deltaJ t₀ δ) j₁ (pd (deltaJ t₀ δ) j₂ r))
      (deltaJ t₀ δ) := by
    have h := ctxL1_word_regular (uniqueDiffOn_deltaJ t₀ hδ) 2 1 hr
      (fun i => if i = 0 then j₁ else j₂)
    simpa [GC3.foldr_ofFn_succ] using h.continuousOn
  rw [avgI_eq_rhoAvg]
  have hs : zSemi α (sidewaysTriangle t₀ δ)
      (pd (deltaJ t₀ δ) j₁ (pd (deltaJ t₀ δ) j₂ r)) ≤
      c3xWeightedDerivativeSize 2 α (deltaJ t₀ δ) r := by
    simpa only [sidewaysTriangle, deltaJ] using hsemi
  exact ((c3xZ3_rhoAvg t₀ δ α a hα (by positivity) _ hreg hsemiFin).2.2.2.1).trans
    (by gcongr)

/-- Graph node CTX-L1: either first
within-triangle derivative of the actual averaged radius has Z
seminorm at most three times the second radius derivative size. -/
theorem ctxL1_avgRadius_first_zSemi {t₀ δ α : ℝ}
    (hδ : 0 < δ) (hα : 1/2 < α) (hα1 : α < 1)
    {r : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ 3 r (deltaJ t₀ δ))
    (j : Bool) :
    zSemi α (deltaJ t₀ δ) (pd (deltaJ t₀ δ) j (loc4R t₀ δ r)) ≤
      3 * c3xWeightedDerivativeSize 2 α (deltaJ t₀ δ) r := by
  let E := deltaJ t₀ δ
  have hE : UniqueDiffOn ℝ E := uniqueDiffOn_deltaJ t₀ hδ
  have hder : ContDiffOn ℝ 1 (partialU E r) E := by
    rw [partialU_eq_dirD]
    exact contDiffOn_dirD hE (hr.of_le (by norm_num))
  cases j
  · have he : EqOn (pd E false (loc4R t₀ δ r))
        (avgI 0 (pd E false (pd E true r))) E := by
      intro p hp
      change partialV E (loc4R t₀ δ r) p = _
      rw [loc4R_eq_avgI]
      exact partialV_avgI (isCompact_deltaJ t₀ δ) (convex_deltaJ t₀ δ)
        (rhoStar_deltaJ t₀ δ) hE 0 hder hp
    rw [C3Ab3Full.zSemi_congr he]
    exact ctxL1_avgSecondSemi_le hα hα1 0 hδ hr false true
  · have he : EqOn (pd E true (loc4R t₀ δ r))
        (avgI 1 (pd E true (pd E true r))) E := by
      intro p hp
      change partialU E (loc4R t₀ δ r) p = _
      rw [loc4R_eq_avgI]
      exact partialU_avgI (isCompact_deltaJ t₀ δ) (convex_deltaJ t₀ δ)
        (rhoStar_deltaJ t₀ δ) hE 0 hder hp
    rw [C3Ab3Full.zSemi_congr he]
    exact ctxL1_avgSecondSemi_le hα hα1 1 hδ hr true true

/-- CTX-L1 and CTX-MT2:
the actual first averaged-radius factors satisfy the stated lower-order
Z bound `k + 3 Z₁`. -/
theorem ctxL1_avgRadius_first_zNorm {Λ t₀ δ α k z₁ : ℝ} {F : ℝ → ℝ}
    (hδ : 0 < δ) (hα : 1/2 < α) (hα1 : α < 1)
    {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hX : X ∈ classUJ Λ F t₀ δ)
    (hκ : LowerOrderSizeBound Λ k (deltaJ t₀ δ)
      (fun p => Real.exp (X.2.1 p)) X.1 X.2.2 (loc4R t₀ δ X.1))
    (hz : levelOneSize α (deltaJ t₀ δ) X ≤ ENNReal.ofReal z₁) :
    ∀ j : Bool,
      zNorm α (deltaJ t₀ δ) (pd (deltaJ t₀ δ) j (loc4R t₀ δ X.1)) ≤
        ENNReal.ofReal k + 3 * ENNReal.ofReal z₁ := by
  rcases hκ with ⟨_hk,_hΛ,_hω0,_hexp,_hr1,hr2,_hω1,_hφ1,_hQ0,_hQ1⟩
  have hR1 := ctxL1_avgRadius_first hδ (hX.1.of_le (by norm_num)) hr2
  have hsize : c3xWeightedDerivativeSize 2 α (deltaJ t₀ δ) X.1 ≤
      levelOneSize α (deltaJ t₀ δ) X := by
    dsimp [levelOneSize]
    exact le_trans le_self_add le_self_add
  intro j
  have hsup := supNorm_le_ofReal (hR1 j)
  have hsemi := ctxL1_avgRadius_first_zSemi hδ hα hα1 hX.1 j
  calc
    zNorm α (deltaJ t₀ δ) (pd (deltaJ t₀ δ) j (loc4R t₀ δ X.1))
        = supNorm (deltaJ t₀ δ) (pd (deltaJ t₀ δ) j (loc4R t₀ δ X.1)) +
          zSemi α (deltaJ t₀ δ) (pd (deltaJ t₀ δ) j (loc4R t₀ δ X.1)) := rfl
    _ ≤ ENNReal.ofReal k + 3 * ENNReal.ofReal z₁ := by
      gcongr
      exact hsemi.trans (by gcongr; exact hsize.trans hz)

/-- Graph node CTX-MT2, averaged-radius
lower-order subcase: R and each first derivative have the source
factor bound `ℓ=64k³(1+Z₁)` in the exact Z norm. -/
theorem ctxMt2_avgRadius_lowerFactors {Λ t₀ δ α k z₁ : ℝ} {F : ℝ → ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hα : 1/2 < α) (hα1 : α < 1) (hz₁ : 0 ≤ z₁)
    {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hX : X ∈ classUJ Λ F t₀ δ)
    (hκ : LowerOrderSizeBound Λ k (deltaJ t₀ δ)
      (fun p => Real.exp (X.2.1 p)) X.1 X.2.2 (loc4R t₀ δ X.1))
    (hz : levelOneSize α (deltaJ t₀ δ) X ≤ ENNReal.ofReal z₁) :
    zNorm α (deltaJ t₀ δ) (loc4R t₀ δ X.1) ≤
        ENNReal.ofReal (mt2Ell k z₁) ∧
      ∀ j : Bool,
        zNorm α (deltaJ t₀ δ) (pd (deltaJ t₀ δ) j (loc4R t₀ δ X.1)) ≤
          ENNReal.ofReal (mt2Ell k z₁) := by
  have hk := hκ.1
  have hK3 : k ≤ k^3 := by
    nlinarith [mul_nonneg (show 0 ≤ k-1 by linarith)
      (show 0 ≤ k^2+k by positivity)]
  have hℓ₀ : 4*k ≤ mt2Ell k z₁ := by
    dsimp [mt2Ell]
    nlinarith [mul_nonneg hz₁ (show 0 ≤ k^3 by positivity),hK3]
  have hℓ₁ : k+3*z₁ ≤ mt2Ell k z₁ := by
    dsimp [mt2Ell]
    have hzK : 0 ≤ z₁*(k^3-1) := mul_nonneg hz₁ (by linarith)
    nlinarith [hK3,hzK]
  have hEq : ENNReal.ofReal k + 3 * ENNReal.ofReal z₁ =
      ENNReal.ofReal (k + 3*z₁) := by
    have hmul : (3:ℝ≥0∞) * ENNReal.ofReal z₁ = ENNReal.ofReal (3*z₁) := by
      rw [show (3:ℝ≥0∞) = ENNReal.ofReal (3:ℝ) by norm_num,
        ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3)]
    rw [hmul,← ENNReal.ofReal_add (by linarith : 0 ≤ k)
      (by positivity : 0 ≤ 3*z₁)]
  constructor
  · exact (ctxL1_avgRadius_zNorm hδ hδ1 hα hα1 hX hκ).trans
      (ENNReal.ofReal_le_ofReal hℓ₀)
  intro j
  have hR := ctxL1_avgRadius_first_zNorm hδ hα hα1 hX hκ hz j
  rw [hEq] at hR
  exact hR.trans (ENNReal.ofReal_le_ofReal hℓ₁)

/-- CTX-MT2: every second within-domain
radius derivative has source lower-factor Z norm at most ℓ. -/
theorem ctxMt2_radiusSecond_lowerFactors {Λ t₀ δ α k z₁ : ℝ}
    (hz₁ : 0 ≤ z₁)
    {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hκ : LowerOrderSizeBound Λ k (deltaJ t₀ δ)
      (fun p => Real.exp (X.2.1 p)) X.1 X.2.2 (loc4R t₀ δ X.1))
    (hz : levelOneSize α (deltaJ t₀ δ) X ≤ ENNReal.ofReal z₁) :
    ∀ j₁ j₂ : Bool,
      zNorm α (deltaJ t₀ δ)
        (pd (deltaJ t₀ δ) j₁ (pd (deltaJ t₀ δ) j₂ X.1)) ≤
          ENNReal.ofReal (mt2Ell k z₁) := by
  rcases hκ with ⟨hk,_hΛ,_hω0,_hexp,_hr1,hr2,_hω1,_hφ1,_hQ0,_hQ1⟩
  have hK3 : k ≤ k^3 := by
    nlinarith [mul_nonneg (show 0 ≤ k-1 by linarith)
      (show 0 ≤ k^2+k by positivity)]
  have hℓ : k+z₁ ≤ mt2Ell k z₁ := by
    dsimp [mt2Ell]
    have hzK : 0 ≤ z₁*(k^3-1) := mul_nonneg hz₁ (by linarith)
    nlinarith [hK3,hzK]
  have hEq : ENNReal.ofReal k + ENNReal.ofReal z₁ =
      ENNReal.ofReal (k+z₁) :=
    (ENNReal.ofReal_add (by linarith : 0 ≤ k) hz₁).symm
  have hsize : c3xWeightedDerivativeSize 2 α (deltaJ t₀ δ) X.1 ≤
      levelOneSize α (deltaJ t₀ δ) X := by
    dsimp [levelOneSize]
    exact le_trans le_self_add le_self_add
  intro j₁ j₂
  have hsup := supNorm_le_ofReal (hr2 j₁ j₂)
  have hsemi := (ctxL1_secondSemi_le_size (α := α)
    (E := deltaJ t₀ δ) (r := X.1) j₁ j₂).trans (hsize.trans hz)
  calc
    zNorm α (deltaJ t₀ δ)
        (pd (deltaJ t₀ δ) j₁ (pd (deltaJ t₀ δ) j₂ X.1)) ≤
          ENNReal.ofReal k + ENNReal.ofReal z₁ :=
            add_le_add hsup hsemi
    _ = ENNReal.ofReal (k+z₁) := hEq
    _ ≤ ENNReal.ofReal (mt2Ell k z₁) := ENNReal.ofReal_le_ofReal hℓ

end CriticalCollapse.CtxSmall3

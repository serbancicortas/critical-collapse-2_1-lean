module

public import CriticalCollapse.Proofs.CtxSmall3.L1ZFactors
public import CriticalCollapse.Proofs.CtxSmall.Levels

@[expose] public section

namespace CriticalCollapse.CtxSmall3

open Set CentreExt DoubleNull Loc4b Loc4 SmallSet2 CtxSmall CtxSmall2 ZClass
open scoped ENNReal

/-- Graph node CTX-L1: one first partial's
exact weighted Z seminorm is a summand of the source's order-one
derivative size. The word is evaluated within the same closed domain. -/
theorem ctxL1_firstSemi_le_size {α : ℝ} {E : Set (ℝ × ℝ)}
    {f : ℝ × ℝ → ℝ} (j : Bool) :
    zSemi α E (pd E j f) ≤ c3xWeightedDerivativeSize 1 α E f := by
  unfold c3xWeightedDerivativeSize
  have hh := le_iSup (fun d : Fin 1 → Bool =>
    zSemi α E ((List.ofFn d).foldr (fun b g => pd E b g) f))
    (fun _ => j)
  simpa using hh

/-- Graph node CTX-L1 and CTX-MT2:
the actual first scalar and lapse factors have Z norm at most `k+Z₁`.
This extracts their seminorms from the genuine level-one size, while
their value bounds come from κ. -/
theorem ctxL1_scalarLapse_zNorm {Λ t₀ δ α k z₁ : ℝ}
    {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hκ : LowerOrderSizeBound Λ k (deltaJ t₀ δ)
      (fun p => Real.exp (X.2.1 p)) X.1 X.2.2 (loc4R t₀ δ X.1))
    (hz : levelOneSize α (deltaJ t₀ δ) X ≤ ENNReal.ofReal z₁) :
    (∀ j : Bool, zNorm α (deltaJ t₀ δ) (pd (deltaJ t₀ δ) j X.2.2) ≤
      ENNReal.ofReal k + ENNReal.ofReal z₁) ∧
    (∀ j : Bool, zNorm α (deltaJ t₀ δ) (pd (deltaJ t₀ δ) j X.2.1) ≤
      ENNReal.ofReal k + ENNReal.ofReal z₁) := by
  rcases hκ with ⟨_hk,_hΛ,_hω0,_hexp,_hr1,_hr2,hω1,hφ1,_hQ0,_hQ1⟩
  have hφsemi (j : Bool) :
      zSemi α (deltaJ t₀ δ) (pd (deltaJ t₀ δ) j X.2.2) ≤ ENNReal.ofReal z₁ := by
    have h := ctxL1_firstSemi_le_size (α := α) (E := deltaJ t₀ δ) (f := X.2.2) j
    have hsize : c3xWeightedDerivativeSize 1 α (deltaJ t₀ δ) X.2.2 ≤
        levelOneSize α (deltaJ t₀ δ) X := by
      dsimp [levelOneSize]
      exact le_add_of_nonneg_left zero_le
    exact (h.trans hsize).trans hz
  have hωsemi (j : Bool) :
      zSemi α (deltaJ t₀ δ) (pd (deltaJ t₀ δ) j X.2.1) ≤ ENNReal.ofReal z₁ := by
    have h := ctxL1_firstSemi_le_size (α := α) (E := deltaJ t₀ δ) (f := X.2.1) j
    have hsize : c3xWeightedDerivativeSize 1 α (deltaJ t₀ δ) X.2.1 ≤
        levelOneSize α (deltaJ t₀ δ) X := by
      dsimp [levelOneSize]
      exact (le_add_of_nonneg_left zero_le).trans le_self_add
    exact (h.trans hsize).trans hz
  constructor
  · intro j
    have hsup := supNorm_le_ofReal (fun p hp => hφ1 j p hp)
    exact add_le_add hsup (hφsemi j)
  · intro j
    have heq : (fun p => Real.log (Real.exp (X.2.1 p))) = X.2.1 := by
      funext p
      exact Real.log_exp _
    rw [heq] at hω1
    have hsup := supNorm_le_ofReal (fun p hp => hω1 j p hp)
    exact add_le_add hsup (hωsemi j)

/-- Graph node CTX-MT2: both actual
first scalar and log-lapse factors fit under the source lower-order
constant `ℓ=64k³(1+z₁)` once the level-one size is bounded by z₁. -/
theorem ctxMt2_scalarLapse_lowerFactors {Λ t₀ δ α k z₁ : ℝ}
    (hz₁ : 0 ≤ z₁)
    {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hκ : LowerOrderSizeBound Λ k (deltaJ t₀ δ)
      (fun p => Real.exp (X.2.1 p)) X.1 X.2.2 (loc4R t₀ δ X.1))
    (hz : levelOneSize α (deltaJ t₀ δ) X ≤ ENNReal.ofReal z₁) :
    (∀ j : Bool,
      zNorm α (deltaJ t₀ δ) (pd (deltaJ t₀ δ) j X.2.2) ≤
        ENNReal.ofReal (mt2Ell k z₁)) ∧
    (∀ j : Bool,
      zNorm α (deltaJ t₀ δ) (pd (deltaJ t₀ δ) j X.2.1) ≤
        ENNReal.ofReal (mt2Ell k z₁)) := by
  have hk := hκ.1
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
  obtain ⟨hφ,hω⟩ := ctxL1_scalarLapse_zNorm hκ hz
  constructor
  · intro j
    rw [hEq] at hφ
    exact (hφ j).trans (ENNReal.ofReal_le_ofReal hℓ)
  · intro j
    rw [hEq] at hω
    exact (hω j).trans (ENNReal.ofReal_le_ofReal hℓ)

end CriticalCollapse.CtxSmall3

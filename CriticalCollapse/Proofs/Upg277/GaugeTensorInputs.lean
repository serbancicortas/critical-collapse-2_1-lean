module

public import CriticalCollapse.Proofs.Upg277.TensorInputs
public import CriticalCollapse.Proofs.GC2.C3xGC2

@[expose] public section
namespace CriticalCollapse.Upg277
open Set CentreExt DoubleNull Loc4b ZClass Cxt273
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node C3-UPG(iv), numerical weighted chaining in C3X-GC
(619–622): a positive low slope cap fixes the
finite source chain and both top tensor increments after composition.
The coefficient is explicit and linear in the original tracked size.
No high derivative of the chart is used by this composition step. -/
theorem c3Upg_gauge_composed_tensor_pairs {n : ℕ} {α c C : ℝ} {N : ℕ}
    {G Gi : ℝ → ℝ} {I I' : Set ℝ} {S T : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hc : 0 < c) (hα : 1/2 ≤ α) (hC : 0 ≤ C)
    (hG : IsIncrDiffeoOn 4 G Gi I I')
    (hslope : ∀ z ∈ I, c ≤ derivWithin G I z ∧ derivWithin G I z ≤ c⁻¹)
    (hS : Convex ℝ S) (hT : UniqueDiffOn ℝ T)
    (hcoord : ∀ q ∈ S, q.2-q.1 ∈ I ∧ q.2+q.1 ∈ I)
    (hρ : ∀ q ∈ S, 0 ≤ q.1) (hN : 2 ≤ c^2*(N:ℝ))
    (hm : MapsTo (diagonalGaugeRhoT G) S T)
    (hf : ContDiffOn ℝ n f T)
    (hTop : c3xWeightedDerivativeSize n α T f ≤ ENNReal.ofReal C) :
    let A := (c⁻¹)^(α-1/2)+Real.sqrt 2*(c⁻¹)^(1/2:ℝ)*N*(c⁻¹)^α
    (∀ x ∈ S, ∀ y ∈ S,
      ‖iteratedFDerivWithin ℝ n f T (diagonalGaugeRhoT G x)-
        iteratedFDerivWithin ℝ n f T (diagonalGaugeRhoT G y)‖ ≤
          (2:ℝ)^n*(A*C)*zDist x y^(α-1/2)) ∧
    (∀ x ∈ S, ∀ y ∈ S, 0 < zDist x y → zDist x y ≤ x.1/2 →
      ‖iteratedFDerivWithin ℝ n f T (diagonalGaugeRhoT G x)-
        iteratedFDerivWithin ℝ n f T (diagonalGaugeRhoT G y)‖*x.1^(1/2:ℝ) ≤
          (2:ℝ)^n*(A*C)*zDist x y^α) := by
  dsimp only
  let Ψ := diagonalGaugeRhoT G
  let A := (c⁻¹)^(α-1/2)+Real.sqrt 2*(c⁻¹)^(1/2:ℝ)*N*(c⁻¹)^α
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hZ (w : Fin n → Fin 2) :
      zSemi α S ((fun p => fieldPartial n T f p w) ∘ Ψ) ≤ ENNReal.ofReal (A*C) := by
    let F := fun p => fieldPartial n T f p w
    have hz : zSemi α T F ≤ ENNReal.ofReal C := by
      rw [C3Ab3Full.zSemi_congr (fieldPartial_eq_foldr hT hf w)]
      exact (le_iSup (fun d : Fin n → Bool => zSemi α T
        ((List.ofFn d).foldr (fun b g => pd T b g) f)) (fun i => decide (w i=0))).trans hTop
    have hh : holderSemi (α-1/2) T F ≤ ENNReal.ofReal C := le_self_add.trans hz
    have hw : weightedSemi α T F ≤ ENNReal.ofReal C := le_add_self.trans hz
    have hhr : (holderSemi (α-1/2) T F).toReal ≤ C := by
      simpa only [ENNReal.toReal_ofReal hC] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
    have hwr : (weightedSemi α T F).toReal ≤ C := by
      simpa only [ENNReal.toReal_ofReal hC] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hw
    have hb := GC2.c3xGC2_zSemi_diagonal_comp hc hα hG hslope hS hcoord hρ N hN hm
      (hz.trans_lt ENNReal.ofReal_lt_top)
    apply hb.trans
    calc _ ≤ ENNReal.ofReal ((c⁻¹)^(α-1/2)*C)+
        ENNReal.ofReal (Real.sqrt 2*(c⁻¹)^(1/2:ℝ)*N*(c⁻¹)^α*C) := by gcongr
      _ = ENNReal.ofReal (A*C) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        dsimp [A]
        ring
  constructor
  · intro x hx y hy
    apply (c3Upg_multilinear_norm_le _
      (mul_nonneg (mul_nonneg hA hC) (Real.rpow_nonneg (zDist_nonneg _ _) _)) ?_).trans_eq (by ring)
    intro w
    have hs : holderSemi (α-1/2) S ((fun p => fieldPartial n T f p w) ∘ Ψ) ≤ ENNReal.ofReal (A*C) :=
      le_self_add.trans (hZ w)
    have hnum : (holderSemi (α-1/2) S ((fun p => fieldPartial n T f p w) ∘ Ψ)).toReal ≤ A*C := by
      simpa only [ENNReal.toReal_ofReal (mul_nonneg hA hC)] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hs
    exact (abs_sub_le_holderSemi (hs.trans_lt ENNReal.ofReal_lt_top).ne hx hy).trans
      (mul_le_mul_of_nonneg_right hnum (Real.rpow_nonneg (zDist_nonneg _ _) _))
  · intro x hx y hy hpos hsmall
    apply (c3Upg_multilinear_norm_weighted_le _
      (mul_nonneg (mul_nonneg hA hC) (Real.rpow_nonneg (zDist_nonneg _ _) _))
      (Real.rpow_nonneg (hρ x hx) _) ?_).trans_eq (by ring)
    intro w
    have hs : weightedSemi α S ((fun p => fieldPartial n T f p w) ∘ Ψ) ≤ ENNReal.ofReal (A*C) :=
      le_add_self.trans (hZ w)
    have hnum : (weightedSemi α S ((fun p => fieldPartial n T f p w) ∘ Ψ)).toReal ≤ A*C := by
      simpa only [ENNReal.toReal_ofReal (mul_nonneg hA hC)] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hs
    have hh := (weighted_le_weightedSemi (hs.trans_lt ENNReal.ofReal_lt_top).ne hx hy hpos hsmall).trans
      (mul_le_mul_of_nonneg_right hnum (Real.rpow_nonneg (zDist_nonneg _ _) _))
    simpa only [Function.comp_apply,fieldPartial,sub_apply,mul_comm] using hh

end CriticalCollapse.Upg277

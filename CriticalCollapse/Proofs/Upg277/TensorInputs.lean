module

public import CriticalCollapse.Proofs.Upg277.TensorCoordinates
public import CriticalCollapse.Proofs.Cxt273.WeightedTrace

@[expose] public section
namespace CriticalCollapse.Upg277
open Set CentreExt DoubleNull Loc4b ZClass Cxt273
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node C3-UPG(iv), input Holder tensor bound for C3X-GC
(470–472): the actual source maximum of coordinate
seminorms controls the full top tensor increment with factor 2^n. -/
theorem c3Upg_tensor_pairs_of_holderSize {n : ℕ} {β C : ℝ}
    {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hS : UniqueDiffOn ℝ S) (hf : ContDiffOn ℝ n f S) (hC : 0 ≤ C)
    (hTop : c3xHolderDerivativeSize n β S f ≤ ENNReal.ofReal C)
    {x y : ℝ × ℝ} (hx : x ∈ S) (hy : y ∈ S) :
    ‖iteratedFDerivWithin ℝ n f S x-iteratedFDerivWithin ℝ n f S y‖ ≤
      (2:ℝ)^n*C*zDist x y^β := by
  apply (c3Upg_multilinear_norm_le _ (mul_nonneg hC (Real.rpow_nonneg (zDist_nonneg _ _) _)) ?_).trans_eq
    (by ring)
  intro w
  have he := fieldPartial_eq_foldr hS hf w
  have hs : holderSemi β S (fun p => fieldPartial n S f p w) ≤ ENNReal.ofReal C :=
    (CextO2.holderSemi_mono_congr Subset.rfl he β).trans
      ((le_iSup (fun d : Fin n → Bool => holderSemi β S
        ((List.ofFn d).foldr (fun b g => pd S b g) f)) (fun i => decide (w i=0))).trans hTop)
  have hnum : (holderSemi β S (fun p => fieldPartial n S f p w)).toReal ≤ C := by
    simpa only [ENNReal.toReal_ofReal hC] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hs
  exact (abs_sub_le_holderSemi (hs.trans_lt ENNReal.ofReal_lt_top).ne hx hy).trans
    (mul_le_mul_of_nonneg_right hnum (Real.rpow_nonneg (zDist_nonneg _ _) _))

/-- Graph node C3-UPG(iv), input weighted tensor bound for C3X-GC
(470–472): the actual scalar Z maximum controls
the weighted tensor increments, retaining the source small-pair rule. -/
theorem c3Upg_tensor_pairs_of_weightedSize {n : ℕ} {α C : ℝ}
    {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hS : UniqueDiffOn ℝ S) (hf : ContDiffOn ℝ n f S) (hC : 0 ≤ C)
    (hTop : c3xWeightedDerivativeSize n α S f ≤ ENNReal.ofReal C)
    {x y : ℝ × ℝ} (hx : x ∈ S) (hy : y ∈ S)
    (hpos : 0 < zDist x y) (hsmall : zDist x y ≤ x.1/2) :
    ‖iteratedFDerivWithin ℝ n f S x-iteratedFDerivWithin ℝ n f S y‖*x.1^(1/2:ℝ) ≤
      (2:ℝ)^n*C*zDist x y^α := by
  have hρ : 0 ≤ x.1 := by linarith
  apply (c3Upg_multilinear_norm_weighted_le _
    (mul_nonneg hC (Real.rpow_nonneg (zDist_nonneg _ _) _)) (Real.rpow_nonneg hρ _) ?_).trans_eq
    (by ring)
  intro w
  let d := fun i => decide (w i=0)
  let F := (List.ofFn d).foldr (fun b g => pd S b g) f
  have hz : zSemi α S F ≤ ENNReal.ofReal C := (le_iSup
    (fun d : Fin n → Bool => zSemi α S ((List.ofFn d).foldr (fun b g => pd S b g) f)) d).trans hTop
  have hs : weightedSemi α S F ≤ ENNReal.ofReal C := le_add_self.trans hz
  have hnum : (weightedSemi α S F).toReal ≤ C := by
    simpa only [ENNReal.toReal_ofReal hC] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hs
  have hh := (weighted_le_weightedSemi (hs.trans_lt ENNReal.ofReal_lt_top).ne hx hy hpos hsmall).trans
    (mul_le_mul_of_nonneg_right hnum (Real.rpow_nonneg (zDist_nonneg _ _) _))
  have he := fieldPartial_eq_foldr hS hf w
  change x.1^(1/2:ℝ)*|F x-F y| ≤ _ at hh
  dsimp only [F,d] at hh
  rw [← he hx,← he hy] at hh
  simpa only [fieldPartial,sub_apply,mul_comm] using hh

end CriticalCollapse.Upg277

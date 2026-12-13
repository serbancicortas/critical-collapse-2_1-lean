module

public import CriticalCollapse.Proofs.Upg277.TensorCoordinates
public import CriticalCollapse.Proofs.Cxt273.WeightedTrace

@[expose] public section
namespace CriticalCollapse.Upg277
open Set CentreExt DoubleNull Loc4b ZClass Cxt273
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node C3-UPG(iv), coordinate evaluation
(470–472): a tensor evaluated on the source unit
coordinate directions is bounded by its operator norm. -/
theorem c3Upg_coordinate_apply_le_norm {n : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin n => ℝ × ℝ) ℝ)
    (d : Fin n → Fin 2) : |M (fun i => coordDir (d i))| ≤ ‖M‖ := by
  have hd : ∀ i : Fin n, ‖coordDir (d i)‖ ≤ (1:ℝ) := by
    intro i
    by_cases hi : d i=0
    · norm_num [hi,coordDir,Prod.norm_def]
    · have hi' : d i=1 := by have hh := (d i).isLt; omega
      norm_num [hi',coordDir,Prod.norm_def]
  simpa only [Real.norm_eq_abs,Finset.prod_const_one,mul_one] using M.le_opNorm_mul_prod_of_le hd

/-- Graph node C3-UPG(iv), actual derivative word identification
: every Boolean derivative word equals the
corresponding coordinate evaluation of the within-domain tensor. -/
theorem c3Upg_word_eq_tensor {n : ℕ} {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hS : UniqueDiffOn ℝ S) (hf : ContDiffOn ℝ n f S) (d : Fin n → Bool)
    {x : ℝ × ℝ} (hx : x ∈ S) :
    ((List.ofFn d).foldr (fun b g => pd S b g) f) x =
      iteratedFDerivWithin ℝ n f S x (fun i => coordDir (if d i then 0 else 1)) := by
  have he : (fun i => decide ((if d i then (0:Fin 2) else 1)=0))=d := by
    funext i
    cases d i <;> rfl
  have hh := fieldPartial_eq_foldr hS hf (fun i => if d i then 0 else 1) hx
  rw [he] at hh
  exact hh.symm

/-- Graph node C3-UPG(iv), numerical Holder tensor conversion
(470–472): a top tensor increment bound controls
the actual maximum over all source derivative words. -/
theorem c3Upg_holderSize_of_tensor_pairs {n : ℕ} {β C : ℝ}
    {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hS : UniqueDiffOn ℝ S) (hf : ContDiffOn ℝ n f S)
    (hpair : ∀ x ∈ S, ∀ y ∈ S,
      ‖iteratedFDerivWithin ℝ n f S x-iteratedFDerivWithin ℝ n f S y‖ ≤ C*zDist x y^β) :
    c3xHolderDerivativeSize n β S f ≤ ENNReal.ofReal C := by
  apply iSup_le
  intro d
  apply holderSemi_le_ofReal
  intro x hx y hy _
  rw [c3Upg_word_eq_tensor hS hf d hx,c3Upg_word_eq_tensor hS hf d hy]
  exact (c3Upg_coordinate_apply_le_norm
    (iteratedFDerivWithin ℝ n f S x-iteratedFDerivWithin ℝ n f S y) _).trans (hpair x hx y hy)

/-- Graph node C3-UPG(iv), numerical weighted tensor conversion
(470–472): the two tensor increment bounds give
the actual full scalar Z maximum, with no lost weighted summand. -/
theorem c3Upg_weightedSize_of_tensor_pairs {n : ℕ} {α H W : ℝ}
    {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hS : UniqueDiffOn ℝ S) (hf : ContDiffOn ℝ n f S) (hH : 0 ≤ H) (hW : 0 ≤ W)
    (hpair : ∀ x ∈ S, ∀ y ∈ S,
      ‖iteratedFDerivWithin ℝ n f S x-iteratedFDerivWithin ℝ n f S y‖ ≤ H*zDist x y^(α-1/2))
    (hweighted : ∀ x ∈ S, ∀ y ∈ S, 0 < zDist x y → zDist x y ≤ x.1/2 →
      ‖iteratedFDerivWithin ℝ n f S x-iteratedFDerivWithin ℝ n f S y‖*x.1^(1/2:ℝ) ≤ W*zDist x y^α) :
    c3xWeightedDerivativeSize n α S f ≤ ENNReal.ofReal (H+W) := by
  apply iSup_le
  intro d
  have hh : holderSemi (α-1/2) S ((List.ofFn d).foldr (fun b g => pd S b g) f) ≤ ENNReal.ofReal H :=
    (le_iSup (fun d : Fin n → Bool => holderSemi (α-1/2) S
      ((List.ofFn d).foldr (fun b g => pd S b g) f)) d).trans
        (c3Upg_holderSize_of_tensor_pairs hS hf hpair)
  have hw : weightedSemi α S ((List.ofFn d).foldr (fun b g => pd S b g) f) ≤ ENNReal.ofReal W := by
    apply weightedSemi_le_ofReal
    intro x hx y hy hpos hsmall
    rw [c3Upg_word_eq_tensor hS hf d hx,c3Upg_word_eq_tensor hS hf d hy]
    have hρ : 0 ≤ x.1 := by linarith
    calc x.1^(1/2:ℝ)*|iteratedFDerivWithin ℝ n f S x (fun i => coordDir (if d i then 0 else 1))-
        iteratedFDerivWithin ℝ n f S y (fun i => coordDir (if d i then 0 else 1))| ≤
        x.1^(1/2:ℝ)*‖iteratedFDerivWithin ℝ n f S x-iteratedFDerivWithin ℝ n f S y‖ :=
          mul_le_mul_of_nonneg_left (by
            simpa only [sub_apply] using c3Upg_coordinate_apply_le_norm
              (iteratedFDerivWithin ℝ n f S x-iteratedFDerivWithin ℝ n f S y)
              (fun i => if d i then 0 else 1)) (Real.rpow_nonneg hρ _)
      _ ≤ _ := by simpa only [mul_comm] using hweighted x hx y hy hpos hsmall
  exact (add_le_add hh hw).trans_eq (ENNReal.ofReal_add hH hW).symm

end CriticalCollapse.Upg277

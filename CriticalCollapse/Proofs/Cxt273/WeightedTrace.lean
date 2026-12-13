module

public import CriticalCollapse.Proofs.Cxt273.AffineTrace
public import CriticalCollapse.Proofs.CextO2.AwayHolder
public import CriticalCollapse.Proofs.Znorm186.WordSizes

@[expose] public section
namespace CriticalCollapse.Cxt273
open Set CentreExt DoubleNull Loc4b ZClass Loc4D3
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node C3-UPG#far-rectangle, coordinate convention
: each multilinear coordinate jet is one of the
source Boolean derivative words, with the two orders matched. -/
theorem fieldPartial_eq_foldr {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {n : ℕ}
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ n f D) (w : Fin n → Fin 2) :
    EqOn (fun p => fieldPartial n D f p w)
      ((List.ofFn (fun i => decide (w i = 0))).foldr (fun b g => pd D b g) f) D := by
  intro p hp
  change fieldPartial n D f p w = _
  rw [C3Ab3Full.fieldPartial_eq_word hD hf n le_rfl w p hp,
    Znorm186.flatWord_eq_foldr_reverse]
  simp only [C3Ab3Full.fieldWord,List.reverse_reverse]

/-- Graph node C3-UPG#far-rectangle, geometry edge trace
: the finite source unweighted top-jet size yields
finite within-edge Holder top derivative along an affine null edge. -/
theorem affine_trace_holder_of_holder {n : ℕ} {a b β : ℝ} {D : Set (ℝ × ℝ)}
    {f : ℝ × ℝ → ℝ} {γ : ℝ → ℝ × ℝ} {v : ℝ × ℝ}
    (hab : a < b) (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ n f D)
    (hγ : ∀ t, HasDerivAt γ v t) (hmap : MapsTo γ (Icc a b) D)
    (hv1 : |v.1| ≤ 1) (hv2 : |v.2| ≤ 1) (hβ : 0 ≤ β)
    (hlip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, zDist (γ x) (γ y) ≤ |x-y|)
    (hsize : c3xHolderDerivativeSize n β D f < ⊤) :
    holderSemi1 β (Icc a b) (iteratedDerivWithin n (f ∘ γ) (Icc a b)) < ⊤ := by
  let C := (c3xHolderDerivativeSize n β D f).toReal
  apply affine_trace_holder hab hD hf hγ hmap hv1 hv2 ENNReal.toReal_nonneg
  intro x hx y hy w
  have hs : ZClass.holderSemi β D (fun p => fieldPartial n D f p w) ≤ c3xHolderDerivativeSize n β D f :=
    (CextO2.holderSemi_mono_congr Subset.rfl (fieldPartial_eq_foldr hD hf w) β).trans
      (le_iSup (fun d : Fin n → Bool => ZClass.holderSemi β D
        ((List.ofFn d).foldr (fun b g => pd D b g) f)) (fun i => decide (w i = 0)))
  have hsfin := hs.trans_lt hsize
  exact (ZClass.abs_sub_le_holderSemi hsfin.ne (hmap hx) (hmap hy)).trans
    (mul_le_mul (ENNReal.toReal_mono hsize.ne hs)
      (Real.rpow_le_rpow (zDist_nonneg _ _) (hlip x hx y hy) hβ)
      (Real.rpow_nonneg (zDist_nonneg _ _) _) ENNReal.toReal_nonneg)

/-- Graph node C3-UPG#far-rectangle, scalar edge trace
: away from the centre, the old finite weighted
third-order size yields ordinary alpha Holder top derivatives on the
bottom edge. Sup bounds come from classical regularity on the compact
old triangle and are proved internally. -/
theorem affine_trace_holder_of_weighted {n : ℕ} {a b α ρ0 : ℝ} {D : Set (ℝ × ℝ)}
    {f : ℝ × ℝ → ℝ} {γ : ℝ → ℝ × ℝ} {v : ℝ × ℝ}
    (hab : a < b) (hD : UniqueDiffOn ℝ D) (hcpt : IsCompact D) (hf : ContDiffOn ℝ n f D)
    (hγ : ∀ t, HasDerivAt γ v t) (hmap : MapsTo γ (Icc a b) D)
    (hv1 : |v.1| ≤ 1) (hv2 : |v.2| ≤ 1)
    (hα : 0 ≤ α ∧ α ≤ 1) (hρ0 : 0 < ρ0)
    (hρ : ∀ x ∈ Icc a b, ρ0 ≤ (γ x).1)
    (hlip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, zDist (γ x) (γ y) ≤ |x-y|)
    (hsize : c3xWeightedDerivativeSize n α D f < ⊤) :
    holderSemi1 α (Icc a b) (iteratedDerivWithin n (f ∘ γ) (Icc a b)) < ⊤ := by
  let S := γ '' Icc a b
  let W := (c3xWeightedDerivativeSize n α D f).toReal
  let B := fieldOrderNorm n D f
  let A := ρ0^(-(1/2:ℝ))*W+4*ρ0^(-α)*B
  have hW : 0 ≤ W := ENNReal.toReal_nonneg
  have hB : 0 ≤ B := fieldOrderNorm_nonneg _ _ _
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hSD : S ⊆ D := image_subset_iff.mpr hmap
  have hρS : ∀ x ∈ S, ρ0 ≤ x.1 := by rintro _ ⟨x,hx,rfl⟩; exact hρ x hx
  apply affine_trace_holder hab hD hf hγ hmap hv1 hv2 hA
  intro x hx y hy w
  have hs : zSemi α D (fun p => fieldPartial n D f p w) ≤ c3xWeightedDerivativeSize n α D f :=
    (CextO2.zSemi_mono_congr Subset.rfl (fieldPartial_eq_foldr hD hf w) α).trans
      (le_iSup (fun d : Fin n → Bool => zSemi α D
        ((List.ofFn d).foldr (fun b g => pd D b g) f)) (fun i => decide (w i = 0)))
  have hws : weightedSemi α D (fun p => fieldPartial n D f p w) ≤ c3xWeightedDerivativeSize n α D f :=
    le_add_self.trans hs
  have hwsfin := hws.trans_lt hsize
  have hpair := CextO2.awayHolder_pair_bound hρ0 hα.1 hα.2 hB hW hρS
    (fun p hp => abs_fieldPartial_le_orderNorm hcpt hD hf (hSD hp) w)
    (fun p hp q hq hz hsmall => (weighted_le_weightedSemi hwsfin.ne (hSD hp) (hSD hq) hz hsmall).trans
      (mul_le_mul_of_nonneg_right (ENNReal.toReal_mono hsize.ne hws) (Real.rpow_nonneg (zDist_nonneg _ _) _)))
    (γ x) ⟨x,hx,rfl⟩ (γ y) ⟨y,hy,rfl⟩
  exact hpair.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (zDist_nonneg _ _) (hlip x hx y hy) hα.1) hA)

end CriticalCollapse.Cxt273

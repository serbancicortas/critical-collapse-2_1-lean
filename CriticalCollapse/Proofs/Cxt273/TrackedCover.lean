module

public import CriticalCollapse.Proofs.Cxt273.TrackedRestriction
public import CriticalCollapse.Proofs.CextO3.C3SeminormGlue
public import CriticalCollapse.Proofs.GC3.C3xGC3

@[expose] public section
namespace CriticalCollapse.Cxt273
open Set CentreExt DoubleNull Loc4b ZClass CextO3
open scoped ENNReal

/-- Graph node C3-UPG#cover, weighted derivative gluing: unique within-domain derivatives on each of the three
closed convex pieces give the source coefficient six for the full
weighted derivative size, at any fixed classical order. -/
theorem weightedSize_union_three {A B C K : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {n : ℕ} {α : ℝ}
    (hα : 1/2 < α) (hcover : K = A ∪ B ∪ C)
    (hAc : IsClosed A) (hBc : IsClosed B) (hCc : IsClosed C)
    (hAv : Convex ℝ A) (hBv : Convex ℝ B) (hCv : Convex ℝ C) (hKv : Convex ℝ K)
    (hA : UniqueDiffOn ℝ A) (hB : UniqueDiffOn ℝ B) (hC : UniqueDiffOn ℝ C) (hK : UniqueDiffOn ℝ K)
    (hf : ContDiffOn ℝ n f K) :
    c3xWeightedDerivativeSize n α K f ≤
      6*max (c3xWeightedDerivativeSize n α A f)
        (max (c3xWeightedDerivativeSize n α B f) (c3xWeightedDerivativeSize n α C f)) := by
  have hAK : A ⊆ K := by rw [hcover]; exact subset_union_of_subset_left subset_union_left _
  have hBK : B ⊆ K := by rw [hcover]; exact subset_union_of_subset_left subset_union_right _
  have hCK : C ⊆ K := by rw [hcover]; exact subset_union_right
  unfold c3xWeightedDerivativeSize
  apply iSup_le
  intro w
  let F := (List.ofFn w).foldr (fun b g => pd K b g) f
  have hp (P : Set (ℝ × ℝ)) (hPK : P ⊆ K) (hP : UniqueDiffOn ℝ P) :
      zSemi α P F ≤ c3xWeightedDerivativeSize n α P f := by
    apply (CextO2.zSemi_mono_congr Subset.rfl (fun p hp =>
      (CextO2.word_subset hPK hP hK n hf w hp).symm) α).trans
    exact le_iSup (fun d : Fin n → Bool => zSemi α P ((List.ofFn d).foldr (fun b g => pd P b g) f)) w
  have hh : zSemi α K F ≤ 6*max (zSemi α A F) (max (zSemi α B F) (zSemi α C F)) := by
    rw [hcover]
    apply c3xZ4_gluing_of_convex α hα A B C hAc hBc hCc hAv hBv hCv
    rw [← hcover]
    exact hKv
  exact hh.trans (mul_le_mul' le_rfl (max_le_max (hp A hAK hA)
    (max_le_max (hp B hBK hB) (hp C hCK hC))))

/-- Graph node C3-UPG#cover, geometry derivative gluing: the analogous unweighted Holder derivative size glues
with coefficient three, using its actual restricted derivatives. -/
theorem holderSize_union_three {A B C K : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {n : ℕ} {β : ℝ}
    (hβ : 0 ≤ β) (hcover : K = A ∪ B ∪ C)
    (hAc : IsClosed A) (hBc : IsClosed B) (hCc : IsClosed C)
    (hAv : Convex ℝ A) (hBv : Convex ℝ B) (hCv : Convex ℝ C) (hKv : Convex ℝ K)
    (hA : UniqueDiffOn ℝ A) (hB : UniqueDiffOn ℝ B) (hC : UniqueDiffOn ℝ C) (hK : UniqueDiffOn ℝ K)
    (hf : ContDiffOn ℝ n f K) :
    c3xHolderDerivativeSize n β K f ≤
      3*max (c3xHolderDerivativeSize n β A f)
        (max (c3xHolderDerivativeSize n β B f) (c3xHolderDerivativeSize n β C f)) := by
  have hAK : A ⊆ K := by rw [hcover]; exact subset_union_of_subset_left subset_union_left _
  have hBK : B ⊆ K := by rw [hcover]; exact subset_union_of_subset_left subset_union_right _
  have hCK : C ⊆ K := by rw [hcover]; exact subset_union_right
  unfold c3xHolderDerivativeSize
  apply iSup_le
  intro w
  let F := (List.ofFn w).foldr (fun b g => pd K b g) f
  have hp (P : Set (ℝ × ℝ)) (hPK : P ⊆ K) (hP : UniqueDiffOn ℝ P) :
      holderSemi β P F ≤ c3xHolderDerivativeSize n β P f := by
    apply (CextO2.holderSemi_mono_congr Subset.rfl (fun p hp =>
      (CextO2.word_subset hPK hP hK n hf w hp).symm) β).trans
    exact le_iSup (fun d : Fin n → Bool => holderSemi β P ((List.ofFn d).foldr (fun b g => pd P b g) f)) w
  have hh : holderSemi β K F ≤ 3*max (holderSemi β A F) (max (holderSemi β B F) (holderSemi β C F)) := by
    rw [hcover]
    apply holderSemi_threePiece hβ A B C hAc hBc hCc hAv hBv hCv
    rw [← hcover]
    exact hKv
  exact hh.trans (mul_le_mul' le_rfl (max_le_max (hp A hAK hA)
    (max_le_max (hp B hBK hB) (hp C hCK hC))))

end CriticalCollapse.Cxt273

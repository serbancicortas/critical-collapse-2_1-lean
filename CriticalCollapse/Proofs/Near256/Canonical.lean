module

public import CriticalCollapse.Proofs.Cext206.TopWords
public import CriticalCollapse.Proofs.Znorm186.WordSizes

@[expose] public section
namespace CriticalCollapse.Near256
open Set CentreExt CextO CextO2 Cext206 Loc4 Loc4b DoubleNull ZClass
open _root_.CriticalCollapse.Inv

/-- Graph node CTX-NEAR: an order-one
coordinate partial is one of the two source first derivatives. -/
theorem fieldPartial_one_canonical {S : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ}
    (hS : UniqueDiffOn ℝ S) (hF : ContDiffOn ℝ 1 F S) (d : Fin 1 → Fin 2) :
    ∃ b : Bool, EqOn (fun p => fieldPartial 1 S F p d) (pd S b F) S := by
  have hlen : (C3Ab3Full.fieldWord d).reverse.length = 1 := by simp [C3Ab3Full.fieldWord]
  obtain ⟨b,hb⟩ : ∃ b : Bool, (C3Ab3Full.fieldWord d).reverse = [b] := List.length_eq_one_iff.mp hlen
  refine ⟨b, fun p hp => ?_⟩
  dsimp only
  rw [C3Ab3Full.fieldPartial_eq_word hS hF 1 le_rfl d p hp,
    Znorm186.flatWord_eq_foldr_reverse,hb]
  rfl

/-- Graph node CTX-NEAR: the coordinate second
partials are precisely the three canonical derivatives on a classical domain. -/
theorem fieldPartial_two_canonical {S : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ}
    (hS : UniqueDiffOn ℝ S) (hacc : S ⊆ closure (interior S))
    (hF : ContDiffOn ℝ 2 F S) (d : Fin 2 → Fin 2) :
    ∃ i : Fin 3, EqOn (fun p => fieldPartial 2 S F p d) (secondPartials S F i) S := by
  have hlen : (C3Ab3Full.fieldWord d).reverse.length = 2 := by simp [C3Ab3Full.fieldWord]
  obtain ⟨i,j,hw⟩ : ∃ i j : Bool, (C3Ab3Full.fieldWord d).reverse = [i,j] := by
    match (C3Ab3Full.fieldWord d).reverse, hlen with
    | [i,j], _ => exact ⟨i,j,rfl⟩
  have he : EqOn (fun p => fieldPartial 2 S F p d) (pd S i (pd S j F)) S := by
    intro p hp
    dsimp only
    rw [C3Ab3Full.fieldPartial_eq_word hS hF 2 le_rfl d p hp,
      Znorm186.flatWord_eq_foldr_reverse, hw]
    rfl
  cases i <;> cases j
  · exact ⟨2, he⟩
  · refine ⟨1, fun p hp => (he hp).trans ?_⟩
    exact (partialU_partialV_comm hF hS hp (hacc hp)).symm
  · exact ⟨1, he⟩
  · exact ⟨0, he⟩

/-- Graph node CTX-NEAR: the coordinate third
radius partials are precisely the four canonical derivatives, including
within-domain boundary jets. -/
theorem fieldPartial_three_canonical {S : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ}
    (hS : UniqueDiffOn ℝ S) (hacc : S ⊆ closure (interior S))
    (hF : ContDiffOn ℝ 3 F S) (d : Fin 3 → Fin 2) :
    ∃ i : Fin 4, EqOn (fun p => fieldPartial 3 S F p d) (thirdPartials S F i) S := by
  have hlen : (C3Ab3Full.fieldWord d).reverse.length = 3 := by simp [C3Ab3Full.fieldWord]
  obtain ⟨i,j,k,hw⟩ : ∃ i j k : Bool, (C3Ab3Full.fieldWord d).reverse = [i,j,k] := by
    match (C3Ab3Full.fieldWord d).reverse, hlen with
    | [i,j,k], _ => exact ⟨i,j,k,rfl⟩
  have he : EqOn (fun p => fieldPartial 3 S F p d) (pd S i (pd S j (pd S k F))) S := by
    intro p hp
    dsimp only
    rw [C3Ab3Full.fieldPartial_eq_word hS hF 3 le_rfl d p hp,
      Znorm186.flatWord_eq_foldr_reverse, hw]
    rfl
  have hU : ContDiffOn ℝ 2 (partialU S F) S := contDiffOn_partialU hF hS
  have hV : ContDiffOn ℝ 2 (partialV S F) S := contDiffOn_partialV hF hS
  have hcomm : EqOn (partialV S (partialU S F)) (partialU S (partialV S F)) S :=
    fun p hp => (partialU_partialV_comm (hF.of_le (by norm_num)) hS hp (hacc hp)).symm
  cases i <;> cases j <;> cases k
  · exact ⟨3,he⟩
  · refine ⟨2,fun p hp => (he hp).trans ?_⟩
    change partialV S (partialV S (partialU S F)) p = partialU S (partialV S (partialV S F)) p
    rw [DoubleNull.partialV_congr hcomm hp]
    exact (partialU_partialV_comm hV hS hp (hacc hp)).symm
  · refine ⟨2,fun p hp => (he hp).trans ?_⟩
    exact (partialU_partialV_comm hV hS hp (hacc hp)).symm
  · refine ⟨1,fun p hp => (he hp).trans ?_⟩
    change partialV S (partialU S (partialU S F)) p = partialU S (partialU S (partialV S F)) p
    rw [← partialU_partialV_comm hU hS hp (hacc hp)]
    exact DoubleNull.partialU_congr hcomm hp
  · exact ⟨2,he⟩
  · refine ⟨1,fun p hp => (he hp).trans ?_⟩
    exact DoubleNull.partialU_congr hcomm hp
  · exact ⟨1,he⟩
  · exact ⟨0,he⟩

end CriticalCollapse.Near256

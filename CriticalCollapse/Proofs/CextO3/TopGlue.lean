module

public import CriticalCollapse.Proofs.CextO3.HolderGlue

@[expose] public section

namespace CriticalCollapse.CextO3

open Set ZClass CextO CextO2
open scoped ENNReal

/-- Graph node GT-CT-PERS-L, GLUE:
equal traces on three convex pieces give the unweighted estimate. -/
theorem holderSemi_threePiece_congr {β : ℝ} (hβ : 0 ≤ β)
    {A B C : Set (ℝ × ℝ)} (hA : IsClosed A) (hB : IsClosed B) (hC : IsClosed C)
    (cA : Convex ℝ A) (cB : Convex ℝ B) (cC : Convex ℝ C)
    (cU : Convex ℝ (A ∪ B ∪ C)) {f fA fB fC : ℝ × ℝ → ℝ}
    (eA : EqOn f fA A) (eB : EqOn f fB B) (eC : EqOn f fC C) :
    holderSemi β (A ∪ B ∪ C) f ≤
      6 * (holderSemi β A fA + holderSemi β B fB + holderSemi β C fC) := by
  have h₁ := holderSemi_mono_congr (Subset.refl A) eA β
  have h₂ := holderSemi_mono_congr (Subset.refl B) eB β
  have h₃ := holderSemi_mono_congr (Subset.refl C) eC β
  have hm : max (holderSemi β A f) (max (holderSemi β B f) (holderSemi β C f)) ≤
      holderSemi β A fA + holderSemi β B fB + holderSemi β C fC := by
    apply max_le
    · exact h₁.trans (le_self_add.trans le_self_add)
    · apply max_le
      · exact h₂.trans (le_add_self.trans le_self_add)
      · exact h₃.trans le_add_self
  exact (holderSemi_threePiece hβ A B C hA hB hC cA cB cC cU f).trans
    (mul_le_mul (by norm_num) hm (by positivity) (by positivity))

/-- Graph node GT-CT-PERS-L, GLUE:
equal traces retain the model rho weight when gluing. -/
theorem zSemi_threePiece_congr {α : ℝ} (hα : 1/2 < α)
    {A B C : Set (ℝ × ℝ)} (hA : IsClosed A) (hB : IsClosed B) (hC : IsClosed C)
    (cA : Convex ℝ A) (cB : Convex ℝ B) (cC : Convex ℝ C)
    (cU : Convex ℝ (A ∪ B ∪ C)) {f fA fB fC : ℝ × ℝ → ℝ}
    (eA : EqOn f fA A) (eB : EqOn f fB B) (eC : EqOn f fC C) :
    zSemi α (A ∪ B ∪ C) f ≤
      6 * (zSemi α A fA + zSemi α B fB + zSemi α C fC) := by
  have h₁ := zSemi_mono_congr (Subset.refl A) eA α
  have h₂ := zSemi_mono_congr (Subset.refl B) eB α
  have h₃ := zSemi_mono_congr (Subset.refl C) eC α
  have hm : max (zSemi α A f) (max (zSemi α B f) (zSemi α C f)) ≤
      zSemi α A fA + zSemi α B fB + zSemi α C fC := by
    apply max_le
    · exact h₁.trans (le_self_add.trans le_self_add)
    · apply max_le
      · exact h₂.trans (le_add_self.trans le_self_add)
      · exact h₃.trans le_add_self
  exact (c3xZ4_gluing_of_convex α hα A B C hA hB hC cA cB cC cU f).trans
    (mul_le_mul_of_nonneg_left hm (by positivity))

/-- Graph node GT-CT-PERS-L, sup part of GLUE:
equal traces control the supremum on the union by the sum of piece suprema. -/
theorem supNorm_threePiece_congr {A B C : Set (ℝ × ℝ)}
    {f fA fB fC : ℝ × ℝ → ℝ}
    (eA : EqOn f fA A) (eB : EqOn f fB B) (eC : EqOn f fC C) :
    supNorm (A ∪ B ∪ C) f ≤ supNorm A fA + supNorm B fB + supNorm C fC := by
  apply iSup₂_le
  intro x hx
  rcases hx with (hx | hx) | hx
  · rw [eA hx]
    exact (le_iSup₂ (f := fun x hx => ENNReal.ofReal |fA x|) x hx).trans
      (le_self_add.trans le_self_add)
  · rw [eB hx]
    exact (le_iSup₂ (f := fun x hx => ENNReal.ofReal |fB x|) x hx).trans
      (le_add_self.trans le_self_add)
  · rw [eC hx]
    exact (le_iSup₂ (f := fun x hx => ENNReal.ofReal |fC x|) x hx).trans le_add_self

/-- Graph node GT-CT-PERS-L, full GLUE:
all topTwo components, with their actual within-carrier derivatives, glue
with the source coefficient six on a convex union of three closed convex
uniquely differentiable pieces. -/
theorem topTwo_threePiece {α : ℝ} (hα : 1/2 < α)
    {A B C : Set (ℝ × ℝ)} (hA : IsClosed A) (hB : IsClosed B) (hC : IsClosed C)
    (cA : Convex ℝ A) (cB : Convex ℝ B) (cC : Convex ℝ C)
    (cU : Convex ℝ (A ∪ B ∪ C))
    (uA : UniqueDiffOn ℝ A) (uB : UniqueDiffOn ℝ B) (uC : UniqueDiffOn ℝ C)
    (uU : UniqueDiffOn ℝ (A ∪ B ∪ C)) {ω r φ : ℝ × ℝ → ℝ}
    (hω : ContDiffOn ℝ 2 ω (A ∪ B ∪ C))
    (hr : ContDiffOn ℝ 3 r (A ∪ B ∪ C))
    (hφ : ContDiffOn ℝ 2 φ (A ∪ B ∪ C)) :
    topTwo α (A ∪ B ∪ C) ω r φ ≤
      6 * (topTwo α A ω r φ + topTwo α B ω r φ + topTwo α C ω r φ) := by
  have sA : A ⊆ A ∪ B ∪ C := fun _ h => Or.inl (Or.inl h)
  have sB : B ⊆ A ∪ B ∪ C := fun _ h => Or.inl (Or.inr h)
  have sC : C ⊆ A ∪ B ∪ C := fun _ h => Or.inr h
  have eφA := secondPartials_subset sA uA uU hφ
  have eφB := secondPartials_subset sB uB uU hφ
  have eφC := secondPartials_subset sC uC uU hφ
  have eωA := secondPartials_subset sA uA uU hω
  have eωB := secondPartials_subset sB uB uU hω
  have eωC := secondPartials_subset sC uC uU hω
  have erA := thirdPartials_subset sA uA uU hr
  have erB := thirdPartials_subset sB uB uU hr
  have erC := thirdPartials_subset sC uC uU hr
  let V (S : Set (ℝ × ℝ)) (p : ℝ × ℝ) :=
    maxAbsPartials (secondPartials S φ) p + maxAbsPartials (secondPartials S ω) p +
      maxAbsPartials (thirdPartials S r) p
  have eV {S : Set (ℝ × ℝ)}
      (eφ : ∀ i, EqOn (secondPartials S φ i) (secondPartials (A ∪ B ∪ C) φ i) S)
      (eω : ∀ i, EqOn (secondPartials S ω i) (secondPartials (A ∪ B ∪ C) ω i) S)
      (er : ∀ i, EqOn (thirdPartials S r i) (thirdPartials (A ∪ B ∪ C) r i) S) :
      EqOn (V (A ∪ B ∪ C)) (V S) S := by
    intro p hp
    dsimp [V]
    rw [maxAbsPartials_congr eφ hp, maxAbsPartials_congr eω hp, maxAbsPartials_congr er hp]
  have hsup := supNorm_threePiece_congr (eV eφA eωA erA) (eV eφB eωB erB) (eV eφC eωC erC)
  have hsup6 : supNorm (A ∪ B ∪ C) (V (A ∪ B ∪ C)) ≤
      6 * (supNorm A (V A) + supNorm B (V B) + supNorm C (V C)) := by
    exact hsup.trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hφsemi : (⨆ i : Fin 3, zSemi α (A ∪ B ∪ C) (secondPartials (A ∪ B ∪ C) φ i)) ≤
      6 * ((⨆ i : Fin 3, zSemi α A (secondPartials A φ i)) +
        (⨆ i : Fin 3, zSemi α B (secondPartials B φ i)) +
        (⨆ i : Fin 3, zSemi α C (secondPartials C φ i))) := by
    apply iSup_le
    intro i
    exact (zSemi_threePiece_congr hα hA hB hC cA cB cC cU
      (eφA i).symm (eφB i).symm (eφC i).symm).trans
      (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
        (show zSemi α A (secondPartials A φ i) ≤
          ⨆ j : Fin 3, zSemi α A (secondPartials A φ j) from le_iSup (fun j : Fin 3 => zSemi α A (secondPartials A φ j)) i)
        (show zSemi α B (secondPartials B φ i) ≤
          ⨆ j : Fin 3, zSemi α B (secondPartials B φ j) from le_iSup (fun j : Fin 3 => zSemi α B (secondPartials B φ j)) i))
        (show zSemi α C (secondPartials C φ i) ≤
          ⨆ j : Fin 3, zSemi α C (secondPartials C φ j) from le_iSup (fun j : Fin 3 => zSemi α C (secondPartials C φ j)) i)) (by positivity))
  have hωsemi : (⨆ i : Fin 3, holderSemi (α-1/2) (A ∪ B ∪ C) (secondPartials (A ∪ B ∪ C) ω i)) ≤
      6 * ((⨆ i : Fin 3, holderSemi (α-1/2) A (secondPartials A ω i)) +
        (⨆ i : Fin 3, holderSemi (α-1/2) B (secondPartials B ω i)) +
        (⨆ i : Fin 3, holderSemi (α-1/2) C (secondPartials C ω i))) := by
    apply iSup_le
    intro i
    exact (holderSemi_threePiece_congr (by linarith : 0 ≤ α-1/2) hA hB hC cA cB cC cU
      (eωA i).symm (eωB i).symm (eωC i).symm).trans
      (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
        (show holderSemi (α-1/2) A (secondPartials A ω i) ≤
          ⨆ j : Fin 3, holderSemi (α-1/2) A (secondPartials A ω j) from le_iSup (fun j : Fin 3 => holderSemi (α-1/2) A (secondPartials A ω j)) i)
        (show holderSemi (α-1/2) B (secondPartials B ω i) ≤
          ⨆ j : Fin 3, holderSemi (α-1/2) B (secondPartials B ω j) from le_iSup (fun j : Fin 3 => holderSemi (α-1/2) B (secondPartials B ω j)) i))
        (show holderSemi (α-1/2) C (secondPartials C ω i) ≤
          ⨆ j : Fin 3, holderSemi (α-1/2) C (secondPartials C ω j) from le_iSup (fun j : Fin 3 => holderSemi (α-1/2) C (secondPartials C ω j)) i))
        (by positivity))
  have hrsemi : (⨆ i : Fin 4, holderSemi (α-1/2) (A ∪ B ∪ C) (thirdPartials (A ∪ B ∪ C) r i)) ≤
      6 * ((⨆ i : Fin 4, holderSemi (α-1/2) A (thirdPartials A r i)) +
        (⨆ i : Fin 4, holderSemi (α-1/2) B (thirdPartials B r i)) +
        (⨆ i : Fin 4, holderSemi (α-1/2) C (thirdPartials C r i))) := by
    apply iSup_le
    intro i
    exact (holderSemi_threePiece_congr (by linarith : 0 ≤ α-1/2) hA hB hC cA cB cC cU
      (erA i).symm (erB i).symm (erC i).symm).trans
      (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
        (show holderSemi (α-1/2) A (thirdPartials A r i) ≤
          ⨆ j : Fin 4, holderSemi (α-1/2) A (thirdPartials A r j) from le_iSup (fun j : Fin 4 => holderSemi (α-1/2) A (thirdPartials A r j)) i)
        (show holderSemi (α-1/2) B (thirdPartials B r i) ≤
          ⨆ j : Fin 4, holderSemi (α-1/2) B (thirdPartials B r j) from le_iSup (fun j : Fin 4 => holderSemi (α-1/2) B (thirdPartials B r j)) i))
        (show holderSemi (α-1/2) C (thirdPartials C r i) ≤
          ⨆ j : Fin 4, holderSemi (α-1/2) C (thirdPartials C r j) from le_iSup (fun j : Fin 4 => holderSemi (α-1/2) C (thirdPartials C r j)) i))
        (by positivity))
  unfold topTwo
  calc _ ≤ _ := add_le_add (add_le_add (add_le_add hsup6 hφsemi) hωsemi) hrsemi
    _ = _ := by dsimp [V]; ring

end CriticalCollapse.CextO3

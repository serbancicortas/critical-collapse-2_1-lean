module

public import CriticalCollapse.Proofs.CextO3.ActualGlue
public import CriticalCollapse.Proofs.CtxGs187.Carriers

@[expose] public section
namespace CriticalCollapse.Near256
open Set CentreExt CextO CextO2 CextO3 ZClass Loc4b DoubleNull BdBondi
open scoped ENNReal

/-- Graph node GT-CT-PERS-L, level-one
GLUE: the three actual first/second derivative families glue on a convex
union with a uniform coefficient. Derivatives remain within each carrier. -/
theorem topOne_threePiece {α : ℝ} (hα : 1/2 < α)
    {A B C : Set (ℝ × ℝ)} (hA : IsClosed A) (hB : IsClosed B) (hC : IsClosed C)
    (cA : Convex ℝ A) (cB : Convex ℝ B) (cC : Convex ℝ C)
    (cU : Convex ℝ (A ∪ B ∪ C))
    (uA : UniqueDiffOn ℝ A) (uB : UniqueDiffOn ℝ B) (uC : UniqueDiffOn ℝ C)
    (uU : UniqueDiffOn ℝ (A ∪ B ∪ C)) {ω r φ : ℝ × ℝ → ℝ}
    (hω : ContDiffOn ℝ 1 ω (A ∪ B ∪ C)) (hr : ContDiffOn ℝ 2 r (A ∪ B ∪ C))
    (hφ : ContDiffOn ℝ 1 φ (A ∪ B ∪ C)) :
    topOne α (A ∪ B ∪ C) ω r φ ≤ 18*(topOne α A ω r φ+topOne α B ω r φ+topOne α C ω r φ) := by
  let U := A ∪ B ∪ C
  let S := topOne α A ω r φ+topOne α B ω r φ+topOne α C ω r φ
  have sA : A ⊆ U := fun _ h => Or.inl (Or.inl h)
  have sB : B ⊆ U := fun _ h => Or.inl (Or.inr h)
  have sC : C ⊆ U := fun _ h => Or.inr h
  have ep {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f U)
      {Q : Set (ℝ × ℝ)} (sQ : Q ⊆ U) (uQ : UniqueDiffOn ℝ Q) (b : Bool) :
      EqOn (pd U b f) (pd Q b f) Q := by
    intro p hp
    cases b
    · exact (Model2.partialV_subset sQ uQ hp (hf.differentiableOn (by norm_num) p (sQ hp))).symm
    · exact (Model2.partialU_subset sQ uQ hp (hf.differentiableOn (by norm_num) p (sQ hp))).symm
  have pφ (Q : Set (ℝ × ℝ)) (b : Bool) : zSemi α Q (pd Q b φ) ≤ topOne α Q ω r φ := by
    cases b
    · exact (le_max_right _ _).trans (le_self_add.trans le_self_add)
    · exact (le_max_left _ _).trans (le_self_add.trans le_self_add)
  have pω (Q : Set (ℝ × ℝ)) (b : Bool) : holderSemi (α-1/2) Q (pd Q b ω) ≤ topOne α Q ω r φ := by
    cases b
    · exact (le_max_right _ _).trans (le_add_self.trans le_self_add)
    · exact (le_max_left _ _).trans (le_add_self.trans le_self_add)
  have pr (Q : Set (ℝ × ℝ)) (i : Fin 3) : holderSemi (α-1/2) Q (secondPartials Q r i) ≤ topOne α Q ω r φ := by
    fin_cases i
    · exact (le_max_left _ _).trans ((le_max_left _ _).trans le_add_self)
    · exact (le_max_right _ _).trans ((le_max_left _ _).trans le_add_self)
    · exact (le_max_right _ _).trans le_add_self
  have gφ (b : Bool) : zSemi α U (pd U b φ) ≤ 6*S :=
    (zSemi_threePiece_congr hα hA hB hC cA cB cC cU (ep hφ sA uA b) (ep hφ sB uB b) (ep hφ sC uC b)).trans
      (mul_le_mul_right (add_le_add (add_le_add (pφ A b) (pφ B b)) (pφ C b)) _)
  have gω (b : Bool) : holderSemi (α-1/2) U (pd U b ω) ≤ 6*S :=
    (holderSemi_threePiece_congr (by linarith only [hα]) hA hB hC cA cB cC cU
      (ep hω sA uA b) (ep hω sB uB b) (ep hω sC uC b)).trans
      (mul_le_mul_right (add_le_add (add_le_add (pω A b) (pω B b)) (pω C b)) _)
  have gr (i : Fin 3) : holderSemi (α-1/2) U (secondPartials U r i) ≤ 6*S :=
    (holderSemi_threePiece_congr (by linarith only [hα]) hA hB hC cA cB cC cU
      (fun _ hp => (secondPartials_subset sA uA uU hr i hp).symm)
      (fun _ hp => (secondPartials_subset sB uB uU hr i hp).symm)
      (fun _ hp => (secondPartials_subset sC uC uU hr i hp).symm)).trans
      (mul_le_mul_right (add_le_add (add_le_add (pr A i) (pr B i)) (pr C i)) _)
  calc topOne α U ω r φ ≤ 6*S+6*S+6*S :=
      add_le_add (add_le_add (max_le (gφ true) (gφ false)) (max_le (gω true) (gω false)))
        (max_le (max_le (gr 0) (gr 1)) (gr 2))
    _ = _ := by ring

/-- Graph node GT-CT-PERS-L, actual
model level-one GLUE on the old/far/near cover. -/
theorem truncatedTopOne_threePiece {Λ R a α ε τ : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hfill : centreTriangle 0 a \ {(a,a)} ⊆ D)
    (hα : 1/2 < α) (hτ : τ ∈ Ioo 0 a) (hε : 0 < ε) (hτ3 : 3*ε < τ) :
    truncatedTopOne α τ Ω r φ ≤ 18*(truncatedTopOne α (τ-ε) Ω r φ+
      CtxGs187.modelTopOne α (farBand ε τ) Ω r φ+CtxGs187.modelTopOne α (nearTriangle ε τ) Ω r φ) := by
  let A := rhoTDomain (centreTriangle 0 (τ-ε))
  let B := rhoTDomain (farBand ε τ)
  let C := rhoTDomain (nearTriangle ε τ)
  have hA : IsClosed A := rhoTDomain_isClosed (centreTriangle_isClosed _ _)
  have hB : IsClosed B := rhoTDomain_isClosed (farBand_isClosed _ _)
  have hC : IsClosed C := rhoTDomain_isClosed (centreTriangle_isClosed _ _)
  have cA : Convex ℝ A := rhoTDomain_convex (convex_centreTriangle _ _)
  have cB : Convex ℝ B := rhoTDomain_convex (farBand_convex _ _)
  have cC : Convex ℝ C := rhoTDomain_convex (convex_centreTriangle _ _)
  have uA : UniqueDiffOn ℝ A := uniqueDiffOn_rhoTDomain (uniqueDiffOn_centreTriangle (by linarith))
  have uB : UniqueDiffOn ℝ B := uniqueDiffOn_rhoTDomain (farBand_uniqueDiff hε hτ3)
  have uC : UniqueDiffOn ℝ C := uniqueDiffOn_rhoTDomain (uniqueDiffOn_centreTriangle (by linarith : τ-3*ε < τ))
  have hcov : A ∪ B ∪ C = rhoTDomain (centreTriangle 0 τ) := (rhoTDomain_threePieceCover hε.le hτ3.le).symm
  have cU : Convex ℝ (A ∪ B ∪ C) := by rw [hcov]; exact rhoTDomain_convex (convex_centreTriangle _ _)
  have uU : UniqueDiffOn ℝ (A ∪ B ∪ C) := by rw [hcov]; exact uniqueDiffOn_rhoTDomain (uniqueDiffOn_centreTriangle hτ.1)
  have hTD := truncatedTriangle_subset_lowerRegion hdev hfill hτ.2
  have hsub : centreTriangle 0 τ ⊆ D := fun _ hp => (hTD hp).2.2.2
  have hs := hdev.2.2.2.2.2.1
  have hω : ContDiffOn ℝ 1 (pullbackRhoT (fun p => Real.log (Ω p))) (A ∪ B ∪ C) := by
    rw [hcov]
    exact (contDiffOn_pullbackRhoT ((hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')).mono hsub)).of_le (by norm_num)
  have hr : ContDiffOn ℝ 2 (pullbackRhoT r) (A ∪ B ∪ C) := by
    rw [hcov]; exact (contDiffOn_pullbackRhoT (hs.2.2.2.1.mono hsub)).of_le (by norm_num)
  have hφ : ContDiffOn ℝ 1 (pullbackRhoT φ) (A ∪ B ∪ C) := by
    rw [hcov]; exact (contDiffOn_pullbackRhoT (hs.2.2.2.2.1.mono hsub)).of_le (by norm_num)
  have hh := topOne_threePiece hα hA hB hC cA cB cC cU uA uB uC uU hω hr hφ
  simpa only [hcov,A,B,C,CtxGs187.modelTopOne,truncatedTopOne] using hh

end CriticalCollapse.Near256

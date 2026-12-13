module

public import CriticalCollapse.Proofs.Mgi284.Algebra

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set

/-- Graph node `MG-H1-IMP`, uniform numerical
closing: bound the supremum of the slice energy and the supremum of the
increasing truncated bulk separately. The source constants have enough margin
to control their sum, even when the two suprema occur at different truncations. -/
theorem mgH1Imp_uniformClosing {ι : Type*} {T : Set ι} {S B : ι → ℝ} {A At : ℝ}
    (hT : T.Nonempty) (hA : 0 ≤ A) (hAt : 0 ≤ At)
    (hS : ∀ t ∈ T, 0 ≤ S t) (hB : ∀ t ∈ T, 0 ≤ B t)
    (h : ∀ t ∈ T, S t + B t / 10 ≤
      At ^ 2 / 1000 + (13 / 10000000 : ℝ) * A ^ 2) :
    sSup (S '' T) + sSup (B '' T) ≤ (A ^ 2 + At ^ 2) / 50 ∧
      (A ^ 2 + At ^ 2) / 50 ≤ A ^ 2 + At ^ 2 ∧
      ∀ t ∈ T, Real.sqrt (S t) ≤ (A + At) / 30 := by
  let C := At ^ 2 / 1000 + (13 / 10000000 : ℝ) * A ^ 2
  have hs : sSup (S '' T) ≤ C := by
    apply csSup_le (hT.image S)
    rintro _ ⟨t,ht,rfl⟩
    have hh := h t ht
    have hb := hB t ht
    dsimp only [C]
    linarith
  have hb : sSup (B '' T) ≤ 10 * C := by
    apply csSup_le (hT.image B)
    rintro _ ⟨t,ht,rfl⟩
    have hh := h t ht
    have hs := hS t ht
    dsimp only [C]
    linarith
  refine ⟨?_,by nlinarith [sq_nonneg A,sq_nonneg At],?_⟩
  · dsimp only [C] at hs hb
    nlinarith [sq_nonneg A,sq_nonneg At]
  · intro t ht
    exact (mgH1Imp_closing (hS t ht) (hB t ht) hA hAt (h t ht)).2.2.1

end CriticalCollapse.Mgi284

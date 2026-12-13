module

public import CriticalCollapse.Proofs.Loc4Tame157.Norms
public import CriticalCollapse.Proofs.Loc4Tame157.Regularity

@[expose] public section
namespace CriticalCollapse.Loc4Tame157
open Set Abel Loc4 Loc4b GtCt14 Loc4D3 _root_.CriticalCollapse.Inv

/-- Graph node LOC4-TAME: unpacking the source maximum norm. -/
theorem lowerTripleNorm_le_iff {m : ℕ} {D : Set (ℝ × ℝ)} {X : Triple} {L : ℝ} :
    lowerTripleNorm m D X ≤ L ↔ 1 ≤ L ∧ fieldCkNorm (m + 1) D X.1 ≤ L ∧
      fieldCkNorm m D X.2.1 ≤ L ∧ fieldCkNorm m D X.2.2 ≤ L := by
  simp only [lowerTripleNorm, max_le_iff]

/-- Graph node LOC4-TAME: P2 in the source's exact-order norm. -/
theorem orderNorm_R_le {t₀ δ : ℝ} (hδ : 0 < δ) {m j : ℕ} {r : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ (m + 1 : ℕ) r (deltaJ t₀ δ)) (hj : j ≤ m) :
    fieldOrderNorm j (deltaJ t₀ δ) (loc4R t₀ δ r) ≤ fieldOrderNorm (j + 1) (deltaJ t₀ δ) r := by
  have hR := loc4Prod_R t₀ hδ m hr
  apply orderNorm_le_of_mixed (uniqueDiffOn_deltaJ t₀ hδ) (subset_closure_interior_deltaJ t₀ hδ)
    (hR.1.of_le (by exact_mod_cast hj)) (fieldOrderNorm_nonneg _ _ _)
  apply hR.2 j hj
  intro a b hab p hp
  have hf : ContDiffOn ℝ (a + b : ℕ) r (deltaJ t₀ δ) := hr.of_le (by exact_mod_cast (by omega : a + b ≤ m + 1))
  simpa only [hab] using mixed_le_orderNorm (isCompact_deltaJ t₀ δ) (uniqueDiffOn_deltaJ t₀ hδ) hf hp

/-- Graph node LOC4-TAME: all lower input norms and
all three top input norms, including R, follow from the source hypotheses. -/
theorem loc4Tame_inputBounds {t₀ δ L : ℝ} {m : ℕ} (hδ : 0 < δ) (hm : 3 ≤ m) {X : Triple}
    (hr : ContDiffOn ℝ (m + 1 : ℕ) X.1 (deltaJ t₀ δ))
    (hω : ContDiffOn ℝ m X.2.1 (deltaJ t₀ δ))
    (hφ : ContDiffOn ℝ m X.2.2 (deltaJ t₀ δ))
    (hL : lowerTripleNorm (m - 1) (deltaJ t₀ δ) X ≤ L) :
    1 ≤ L ∧
    (∀ j ≤ m, fieldOrderNorm j (deltaJ t₀ δ) X.1 ≤ L) ∧
    (∀ j ≤ m - 1, fieldOrderNorm j (deltaJ t₀ δ) X.2.1 ≤ L) ∧
    (∀ j ≤ m - 1, fieldOrderNorm j (deltaJ t₀ δ) X.2.2 ≤ L) ∧
    (∀ j ≤ m - 1, fieldOrderNorm j (deltaJ t₀ δ) (loc4R t₀ δ X.1) ≤ L) ∧
    fieldOrderNorm (m + 1) (deltaJ t₀ δ) X.1 ≤ topTripleNorm m (deltaJ t₀ δ) X ∧
    fieldOrderNorm m (deltaJ t₀ δ) X.2.1 ≤ topTripleNorm m (deltaJ t₀ δ) X ∧
    fieldOrderNorm m (deltaJ t₀ δ) X.2.2 ≤ topTripleNorm m (deltaJ t₀ δ) X ∧
    fieldOrderNorm m (deltaJ t₀ δ) (loc4R t₀ δ X.1) ≤ topTripleNorm m (deltaJ t₀ δ) X := by
  obtain ⟨hL1, hrL, hωL, hφL⟩ := lowerTripleNorm_le_iff.mp hL
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  have hc := isCompact_deltaJ t₀ δ
  have hm1 : m - 1 + 1 = m := by omega
  rw [hm1] at hrL
  have hrlo : ∀ j ≤ m, fieldOrderNorm j (deltaJ t₀ δ) X.1 ≤ L := fun j hj =>
    (orderNorm_le_ckNorm hc hu (hr.of_le (by exact_mod_cast Nat.le_succ m)) hj).trans hrL
  have hrt : fieldOrderNorm (m + 1) (deltaJ t₀ δ) X.1 ≤ topTripleNorm m (deltaJ t₀ δ) X := by
    unfold topTripleNorm
    linarith [fieldOrderNorm_nonneg m (deltaJ t₀ δ) X.2.1, fieldOrderNorm_nonneg m (deltaJ t₀ δ) X.2.2]
  refine ⟨hL1, hrlo, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, hrt, ?_, ?_, ?_⟩
  · exact (orderNorm_le_ckNorm hc hu (hω.of_le (by exact_mod_cast Nat.sub_le m 1)) hj).trans hωL
  · exact (orderNorm_le_ckNorm hc hu (hφ.of_le (by exact_mod_cast Nat.sub_le m 1)) hj).trans hφL
  · exact (orderNorm_R_le hδ hr (by omega)).trans (hrlo (j + 1) (by omega))
  · unfold topTripleNorm
    linarith [fieldOrderNorm_nonneg (m + 1) (deltaJ t₀ δ) X.1, fieldOrderNorm_nonneg m (deltaJ t₀ δ) X.2.2]
  · unfold topTripleNorm
    linarith [fieldOrderNorm_nonneg (m + 1) (deltaJ t₀ δ) X.1, fieldOrderNorm_nonneg m (deltaJ t₀ δ) X.2.1]
  · exact (orderNorm_R_le hδ hr le_rfl).trans hrt

end CriticalCollapse.Loc4Tame157

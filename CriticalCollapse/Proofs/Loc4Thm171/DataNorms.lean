module

public import CriticalCollapse.Proofs.Loc4Inv163.Main

@[expose] public section
namespace CriticalCollapse.Loc4Thm171
open Set Abel Loc4 Loc4b GtCt14 Loc4Tame157 Loc4Inv163 Flat

/-- Graph node LOC4-MAIN: maximum C^j interval norms
are finite for data of the stated within-interval regularity. -/
theorem intervalCkNorm_ne_top {t₀ δ : ℝ} (hδ : 0 < δ) {F : ℝ → ℝ} {j : ℕ}
    (hF : ContDiffOn ℝ j F (Icc t₀ (t₀ + δ))) : flatIntervalCmNorm t₀ δ j F ≠ ⊤ := by
  unfold flatIntervalCmNorm
  have h : ∀ k : Fin (j + 1), flatIntervalOrderSemi t₀ δ k.1 F ≠ ⊤ := fun k =>
    flACm3_intervalOrderSemi_ne_top k.1 hδ (hF.of_le (by exact_mod_cast (by omega : k.1 ≤ j)))
  refine ne_top_of_le_ne_top (b := ∑ k : Fin (j + 1), flatIntervalOrderSemi t₀ δ k.1 F) ?_ ?_
  · exact ENNReal.sum_ne_top.2 (fun k _ => h k)
  · exact iSup_le fun k => Finset.single_le_sum
      (f := fun k : Fin (j + 1) => flatIntervalOrderSemi t₀ δ k.1 F) (fun _ _ => zero_le) (Finset.mem_univ k)

/-- Graph node LOC4-MAIN: a C^4 bound controls the lower
C^j norms without global smoothness hypotheses. -/
theorem intervalCkNorm_mono {t₀ δ : ℝ} (hδ : 0 < δ) {F : ℝ → ℝ} {i j : ℕ}
    (hF : ContDiffOn ℝ j F (Icc t₀ (t₀ + δ))) (hij : i ≤ j) :
    (flatIntervalCmNorm t₀ δ i F).toReal ≤ (flatIntervalCmNorm t₀ δ j F).toReal := by
  apply ENNReal.toReal_mono (intervalCkNorm_ne_top hδ hF)
  unfold flatIntervalCmNorm
  exact iSup_le fun k => le_iSup_of_le (⟨k.1, by omega⟩ : Fin (j + 1)) le_rfl

end CriticalCollapse.Loc4Thm171

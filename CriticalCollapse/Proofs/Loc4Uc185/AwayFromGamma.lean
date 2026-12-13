module

public import CriticalCollapse.Proofs.SmallSet2.Uniqueness

@[expose] public section

namespace CriticalCollapse.Loc4Uc185

open Set Loc4 SmallSet2.Unique

/-- Graph node LOC4-UC#away-from-gamma: once the centre-data
solution and a member of the uniqueness class are considered on the same triangle,
their three fields agree on the whole triangle. This strengthens the source's
rectangle-by-rectangle propagation conclusion and is applicable to its near-Gamma
output `Sigma(F)`, which lies in `classUJ`. -/
theorem loc4Uc185_awayFromGamma {Λ t₀ δ : ℝ} {F : ℝ → ℝ}
    (hδ : 0 < δ) {X Y : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hX : X ∈ classUJ Λ F t₀ δ) (hY : Y ∈ classUJ Λ F t₀ δ) :
    EqOn X.1 Y.1 (deltaJ t₀ δ) ∧
    EqOn X.2.1 Y.2.1 (deltaJ t₀ δ) ∧
    EqOn X.2.2 Y.2.2 (deltaJ t₀ δ) := by
  have h := gtCt14Uniqueness hδ hX hY
  refine ⟨?_, ?_, ?_⟩ <;> intro p hp
  · exact congrArg Prod.fst (h hp)
  · exact congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) (h hp)
  · exact congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) (h hp)

end CriticalCollapse.Loc4Uc185

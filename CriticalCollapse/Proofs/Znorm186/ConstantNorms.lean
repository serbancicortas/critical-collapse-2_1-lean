module

public import CriticalCollapse.Proofs.Znorm186.Algebra

@[expose] public section
namespace CriticalCollapse.Znorm186
open Set ZClass
open scoped ENNReal

/-- Graph node C3X-Z2 (93): constant functions
have exactly zero ordinary-plus-weighted seminorm. -/
theorem zSemi_const_eq_zero (α : ℝ) (D : Set (ℝ × ℝ)) (c : ℝ) :
    zSemi α D (fun _ => c) = 0 := by
  simp [zSemi,holderSemi,weightedSemi]

/-- Graph node C3X-Z2 (93): on a nonempty source
domain the norm of a constant is exactly its absolute value. -/
theorem zNorm_const_eq (α : ℝ) {D : Set (ℝ × ℝ)} (hD : D.Nonempty) (c : ℝ) :
    zNorm α D (fun _ => c) = ENNReal.ofReal |c| := by
  apply le_antisymm (zNorm_const α D c)
  obtain ⟨p,hp⟩ := hD
  exact (le_iSup₂_of_le p hp le_rfl : ENNReal.ofReal |c| ≤ supNorm D (fun _ => c)).trans le_self_add

end CriticalCollapse.Znorm186

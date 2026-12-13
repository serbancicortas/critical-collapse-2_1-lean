module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.BpChainC
open Set

/-- BP-PERT#openness-closedness-existence,
the final topological step. This helper uses relative openness/closedness;
it does not replace the separate PDE existence proof at a limiting height. -/
theorem bpPert_height_eq {v : ℝ} {W : Set ℝ} (hsub : W ⊆ Ioc 0 v)
    (hne : W.Nonempty)
    (hopen : IsOpen ((Subtype.val : Ioc (0 : ℝ) v → ℝ) ⁻¹' W))
    (hclosed : IsClosed ((Subtype.val : Ioc (0 : ℝ) v → ℝ) ⁻¹' W)) :
    W = Ioc 0 v := by
  letI : PreconnectedSpace (Ioc (0 : ℝ) v) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioc
  have heq : (Subtype.val : Ioc (0 : ℝ) v → ℝ) ⁻¹' W = univ := by
    apply (show IsClopen ((Subtype.val : Ioc (0 : ℝ) v → ℝ) ⁻¹' W) from ⟨hclosed, hopen⟩).eq_univ
    obtain ⟨w, hw⟩ := hne
    exact ⟨⟨w, hsub hw⟩, hw⟩
  apply subset_antisymm hsub
  intro w hw
  have hmem : (⟨w, hw⟩ : Ioc (0 : ℝ) v) ∈
      (Subtype.val : Ioc (0 : ℝ) v → ℝ) ⁻¹' W := by rw [heq]; trivial
  exact hmem

/-- BP-PERT#openness-closedness-existence, target-height consequence of
the preceding topological step (L.654). Positive height is essential for
membership in W; height zero must be handled using the cone data. -/
theorem bpPert_target_height {v : ℝ} {W : Set ℝ} (hv : 0 < v)
    (hsub : W ⊆ Ioc 0 v) (hne : W.Nonempty)
    (hopen : IsOpen ((Subtype.val : Ioc (0 : ℝ) v → ℝ) ⁻¹' W))
    (hclosed : IsClosed ((Subtype.val : Ioc (0 : ℝ) v → ℝ) ⁻¹' W)) :
    v ∈ W := by
  rw [bpPert_height_eq hsub hne hopen hclosed]
  exact ⟨hv, le_rfl⟩

end CriticalCollapse.BpChainC

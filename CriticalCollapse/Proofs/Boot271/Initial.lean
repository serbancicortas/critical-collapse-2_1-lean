module

public import CriticalCollapse.Proofs.Boot271.Topology

@[expose] public section
namespace CriticalCollapse.Boot271
open Set Geom

/-- Graph node GT-CONT-BOOT ( /L510–512;
 consumer edge): the initial two-edge bounds and the known-part
bounds supply BS1 in rectangle form. The zero-time set is the data corner. -/
theorem gtContBoot_bs1_of_edges {m : ℕ} {u₁ u₂ v₁ v₂ : ℝ}
    {P P₀ D : Set (ℝ × ℝ)} {q : Fin m → (ℝ × ℝ) → ℝ}
    (hPc : IsCompact P) (hP : P ⊆ kR u₁ u₂ v₁ v₂)
    (hedges : ∀ i, ∀ p ∈ D ∩ closure (P \ P₀),
      p ∈ dataR u₁ u₂ v₁ v₂ → q i p ≤ 1)
    (hknown : ∀ i, ∀ p ∈ D ∩ closure (P \ P₀), p ∈ P₀ → q i p ≤ 1) :
    ∀ i, ∀ p ∈ D ∩ closure (P \ P₀),
      tauR u₂ v₁ p = 0 ∨ p ∈ P₀ → q i p ≤ 1 := by
  intro i p hp hstart
  rcases hstart with hz | h₀
  · have hpK := hP (closure_minimal sdiff_subset hPc.isClosed hp.2)
    have hu : p.1 = u₂ := by unfold tauR at hz; linarith [hpK.1.2,hpK.2.1]
    exact hedges i p hp (Or.inl ⟨hu,hpK.2⟩)
  · exact hknown i p hp h₀

end CriticalCollapse.Boot271

module

public import CriticalCollapse.Proofs.LocRi191.Backward

@[expose] public section
namespace CriticalCollapse.Rm267
open Set

/-- Graph nodes GT-CONT-R and GT-CONT-M: a
positive slab extension at every known slice covers the compact test set.
Relative openness makes the omitted set compact. Its largest u-coordinate,
if it exists, contradicts the slab extension at that coordinate. -/
theorem gtContRM_sweep {K P D : Set (ℝ × ℝ)} {u₁ uK : ℝ}
    (hPc : IsCompact P) (hPK : P ⊆ K)
    (hopen : ∃ O, IsOpen O ∧ D = O ∩ K)
    (hrange : ∀ p ∈ P, p.1 ∈ Icc u₁ uK)
    (hstep : ∃ a > 0, ∀ s ∈ Icc u₁ uK,
      P ∩ {p | s < p.1} ⊆ D → P ∩ {p | s-a/2 < p.1} ⊆ D) :
    P ⊆ D := by
  classical
  obtain ⟨O,hO,hD⟩ := hopen
  have hdiff : P \ D = P \ O := by
    ext p
    simp only [mem_sdiff,hD,mem_inter_iff]
    exact ⟨fun h => ⟨h.1,fun hp => h.2 ⟨hp,hPK h.1⟩⟩,
      fun h => ⟨h.1,fun hp => h.2 hp.1⟩⟩
  have hc : IsCompact (P \ D) := by
    rw [hdiff]
    exact hPc.diff hO
  intro p hp
  by_contra hnot
  obtain ⟨q,hq,hqmax⟩ := hc.exists_isMaxOn ⟨p,hp,hnot⟩ continuous_fst.continuousOn
  have habove : P ∩ {p | q.1 < p.1} ⊆ D := by
    intro x hx
    by_contra hxnot
    exact (not_lt_of_ge (hqmax ⟨hx.1,hxnot⟩)) hx.2
  obtain ⟨a,ha,hs⟩ := hstep
  have hqin : q ∈ D := hs q.1 (hrange q hq.1) habove ⟨hq.1,by dsimp; linarith⟩
  exact hq.2 hqin

end CriticalCollapse.Rm267

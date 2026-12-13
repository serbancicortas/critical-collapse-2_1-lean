module

public import CriticalCollapse.Proofs.BondiDplus209.Degenerate
public import CriticalCollapse.Proofs.BondiGauge160.Main
public import CriticalCollapse.Proofs.Cont180.BondiEqMain
public import CriticalCollapse.Proofs.Mixed204.W3vGamma
public import CriticalCollapse.Proofs.Mixed204.W3vSchwarz

@[expose] public section

namespace CriticalCollapse.BondiS210

open Set Filter Topology Mg155 Cont180

/-- Graph node MG-W3V#bondi-forms (MASS-GAP L1107): a nondegenerate
past set off the centre is accumulated by its interior. At positive u the past
rectangle supplies interior; at u = 0 uniqueness excludes a locally isolated cone piece. -/
lemma pastSet_subset_closure_interior {R : ℝ} {Dp : Set (ℝ × ℝ)}
    (hDT : Dp ⊆ domainOfDependence R)
    (hpast : ∀ p ∈ Dp, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ Dp)
    (hSU : UniqueDiffOn ℝ (Dp \ centerLine)) :
    Dp \ centerLine ⊆ closure (interior (Dp \ centerLine)) := by
  have hpos : ∀ p ∈ Dp \ centerLine, 0 < p.1 →
      p ∈ closure (interior (Dp \ centerLine)) := by
    intro p hp hu
    have hpT := hDT hp.1
    have huv : p.1 < p.2 := lt_of_le_of_ne hpT.2.1 hp.2
    let Q := Icc 0 p.1 ×ˢ Icc ((p.1 + p.2) / 2) p.2
    have hQ : Q ⊆ Dp \ centerLine := by
      intro q hq
      have hlt : q.1 < q.2 := by dsimp [Q] at hq; linarith [hq.1.2, hq.2.1]
      exact ⟨hpast p hp.1 q ⟨hq.1.1, hlt.le, hq.2.2.trans hpT.2.2⟩ hq.1.2 hq.2.2,
        hlt.ne⟩
    have hQi : (interior Q).Nonempty := by
      refine ⟨(p.1 / 2, (p.1 + 3 * p.2) / 4), ?_⟩
      simp only [Q, interior_prod_eq, interior_Icc, mem_prod, mem_Ioo]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hpQ : p ∈ Q := ⟨⟨hu.le, le_rfl⟩, ⟨by linarith, le_rfl⟩⟩
    exact closure_mono (interior_mono hQ)
      (GT03.mem_closure_interior_of_convex ((convex_Icc _ _).prod (convex_Icc _ _)) hQi hpQ)
  intro p hp
  by_contra hnot
  let U := (closure (interior (Dp \ centerLine)))ᶜ
  have hU : U ∈ 𝓝 p := isClosed_closure.isOpen_compl.mem_nhds hnot
  have hline : ∀ q ∈ (Dp \ centerLine) ∩ U, q.1 = 0 := by
    intro q hq
    have hqT := hDT hq.1.1
    by_contra hq0
    exact hq.2 (hpos q hq.1 (lt_of_le_of_ne hqT.1 (Ne.symm hq0)))
  exact BondiDplus209.not_uniqueDiffWithinAt_of_subset_line hline ⟨hp, hnot⟩
    ((hSU p hp).inter hU)

end CriticalCollapse.BondiS210

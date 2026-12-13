module

public import CriticalCollapse.Proofs.EpsChainB.Bootstrap

@[expose] public section
namespace CriticalCollapse.EpsChainB
open Set

/-- Graph node P:region-ii-epsilon-part-1-proposition#c1-difference-double-null,
II-F-CLOSE §0.2: the actual first strip has negative coordinates, and
its incoming endpoint controls the absolute value of u. These facts are
derived from the source domain, rather than added as numerical inputs. -/
theorem firstStripV_coordinates {n : ℕ} {c Λ uIn ε : ℝ}
    (hc : 0 < c) (hΛ : Λ < 0) (hε : 0 < ε) (hε1 : ε < 1)
    {p : ℝ × ℝ} (hp : p ∈ firstStripV n c Λ uIn ε) :
    uIn ≤ p.1 ∧ p.1 ≤ Elem.uEps ε ∧ p.1 < 0 ∧ p.2 < 0 ∧
      0 < |p.1| ∧ |p.1| ≤ |uIn| := by
  obtain ⟨q, hq, rfl⟩ := hp
  have hu : q.1 < 0 := hq.1.2.1.trans_lt (Elem.uEps_neg hε)
  have hce : NCData.cEps c ε ≠ 0 := (mul_pos (sub_pos.mpr hε1) hc).ne'
  have hv : q.2 < 0 := hq.2.trans_lt
    (NCData.vCurveEps_neg c Λ ε (Elem.uEps ε) hΛ hce (Elem.uEps_neg hε))
  refine ⟨hq.1.1, hq.1.2.1, hu, B0.b0Vchart_neg hv,
    abs_pos.mpr hu.ne, ?_⟩
  change |q.1| ≤ |uIn|
  rw [abs_of_neg hu, abs_of_neg (hq.1.1.trans_lt hu)]
  linarith [hq.1.1]

/-- Graph node P:region-ii-epsilon-part-1-proposition#c1-difference-double-null,
II-F-CLOSE §3.5: shrinking the cone threshold by one gives the exact
positive, at-most-one base needed for every reviewed power weakening. -/
theorem firstStripV_unit_weight {n : ℕ} {c Λ U uIn ε : ℝ}
    (hc : 0 < c) (hΛ : Λ < 0) (hε : 0 < ε) (hε1 : ε < 1)
    (huIn : uIn ∈ Ico (-(min U 1)) 0)
    {p : ℝ × ℝ} (hp : p ∈ firstStripV n c Λ uIn ε) :
    uIn ∈ Ico (-U) 0 ∧ 0 < |p.1| ∧ |p.1| ≤ 1 := by
  obtain ⟨_, _, _, _, hpos, hbound⟩ := firstStripV_coordinates hc hΛ hε hε1 hp
  refine ⟨⟨?_, huIn.2⟩, hpos, hbound.trans ?_⟩
  · have := min_le_left U 1
    linarith [huIn.1]
  · rw [abs_of_neg huIn.2]
    have := min_le_right U 1
    linarith [huIn.1]

end CriticalCollapse.EpsChainB

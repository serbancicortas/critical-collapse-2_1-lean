module

public import CriticalCollapse.Proofs.Reg41b.Geometry
public import CriticalCollapse.Proofs.Reg41b.PureV

@[expose] public section

namespace CriticalCollapse.B0

open Set

/-- Graph node B0-REG41#R0-order01, R0.4:
commuting the radius wave equation gives its V transport equation. -/
theorem reg41_radius_VU {n : ℕ} (hn : 1 ≤ n) {Λ uIn : ℝ} (hΛ : Λ < 0)
    {Ω2 r φ : ℝ × ℝ → ℝ} (h : Reg41Inputs n Λ uIn Ω2 r φ) :
    EqOn (partialV (toUV n '' regionII n Λ uIn) (partialU (toUV n '' regionII n Λ uIn) r))
      (fun p => Λ / 2 * Ω2 p * r p) (toUV n '' regionII n Λ uIn) := by
  obtain ⟨_, hU, _, hr, _, _, heqs⟩ := h.smoothSolution 2 le_rfl
  intro p hp
  rw [Calc.partialV_partialU_comm hU (reg41_subset_closure_interior hn hΛ)
    (hr.of_le (by norm_num)) hp]
  have := (heqs p hp).2.1
  dsimp only
  linarith

/-- Graph node B0-REG41#R0-order01, R0.4:
the first u derivative of the radius extends continuously, by its wave equation. -/
theorem b0Reg41R0_radiusU {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) {uIn : ℝ}
    {Ω2 r φ : ℝ × ℝ → ℝ} (h : Reg41Inputs n Λ uIn Ω2 r φ) :
    Reg41Ext (toUV n '' regionII n Λ uIn) (coneC0minus uIn)
      (partialU (toUV n '' regionII n Λ uIn) r) := by
  obtain ⟨_, hU, _, hr, _, _, _⟩ := h.smoothSolution 2 le_rfl
  obtain ⟨r', _, hrc, hre, _, _⟩ := b0Reg41R0_radius hn hΛ h
  obtain ⟨_, Ω', _, _, _, hΩc, hΩe, _, _, _⟩ := b0Reg41R0_lapsePhi hn hΛ h
  have hHc : ContinuousOn (fun p => Λ / 2 * Ω' p * r' p)
      (toUV n '' regionII n Λ uIn ∪ coneC0minus uIn) :=
    (continuousOn_const.mul hΩc).mul hrc
  have hHe : EqOn (fun p => Λ / 2 * Ω' p * r' p)
      (partialV (toUV n '' regionII n Λ uIn) (partialU (toUV n '' regionII n Λ uIn) r))
      (toUV n '' regionII n Λ uIn) := by
    intro p hp
    rw [reg41_radius_VU (by omega) hΛ h hp]
    dsimp only
    rw [hΩe hp, hre hp]
  exact reg41_extend_of_partialV (by omega) hΛ
    ((Calc.contDiffOn_partialU hU hr).differentiableOn (by norm_num)) hHc hHe

end CriticalCollapse.B0

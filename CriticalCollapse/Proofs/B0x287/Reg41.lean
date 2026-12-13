module

public import CriticalCollapse.Proofs.Reg41b.Milestones

@[expose] public section

namespace CriticalCollapse.B0x287

open Set B0

/-- Graph node B0-REG41#R0-order01: the exact
Q0 and six Q1' source inputs give all twelve continuous extensions, with the
extended lapse equal to the exponential of the extended logarithm and positive. -/
theorem b0Reg41R0_order01 {n : ℕ} (hn : 4 ≤ n) {Λ uIn : ℝ} (hΛ : Λ < 0)
    {Ω2 r φ : ℝ × ℝ → ℝ} (h : Reg41Inputs n Λ uIn Ω2 r φ) :
    let R := toUV n '' regionII n Λ uIn
    let C := coneC0minus uIn
    (∃ l' Ω2' φ' : ℝ × ℝ → ℝ,
      ContinuousOn l' (R ∪ C) ∧ EqOn l' (fun p => Real.log (Ω2 p)) R ∧
      ContinuousOn Ω2' (R ∪ C) ∧ EqOn Ω2' Ω2 R ∧
      (∀ p, Ω2' p = Real.exp (l' p) ∧ 0 < Ω2' p) ∧
      ContinuousOn φ' (R ∪ C) ∧ EqOn φ' φ R) ∧
    (∀ j : ℕ, j ≤ 4 → ∃ F : ℝ × ℝ → ℝ,
      ContinuousOn F (R ∪ C) ∧ EqOn F (reg41PureVWord R j r) R) ∧
    (∃ F : ℝ × ℝ → ℝ, ContinuousOn F (R ∪ C) ∧ EqOn F (partialU R r) R) ∧
    (∃ F : ℝ × ℝ → ℝ, ContinuousOn F (R ∪ C) ∧ EqOn F (partialU R φ) R) ∧
    (∃ F : ℝ × ℝ → ℝ, ContinuousOn F (R ∪ C) ∧
      EqOn F (partialU R (fun p => Real.log (Ω2 p))) R) ∧
    (∃ F : ℝ × ℝ → ℝ, ContinuousOn F (R ∪ C) ∧
      EqOn F (partialU R (partialU R r)) R) := by
  exact ⟨b0Reg41R0_lapsePhi hn hΛ h, b0Reg41R0_remaining hn hΛ h⟩

end CriticalCollapse.B0x287

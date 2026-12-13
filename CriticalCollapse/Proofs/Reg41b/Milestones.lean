module

public import CriticalCollapse.Proofs.Reg41b.Unconditional

@[expose] public section

namespace CriticalCollapse.B0

open Set

/-- Graph node B0-REG41#R0-order01:
all remaining R0 clauses, in the original region and original within-domain derivatives. -/
theorem b0Reg41R0_remaining {n : ℕ} (hn : 4 ≤ n) {Λ uIn : ℝ} (hΛ : Λ < 0)
    {Ω2 r φ : ℝ × ℝ → ℝ} (h : Reg41Inputs n Λ uIn Ω2 r φ) :
    let R := toUV n '' regionII n Λ uIn
    let C := coneC0minus uIn
    Reg41GoodV R C 4 r ∧ Reg41Ext R C (partialU R r) ∧
      Reg41Ext R C (partialU R φ) ∧
      Reg41Ext R C (partialU R (fun p => Real.log (Ω2 p))) ∧
      Reg41Ext R C (partialU R (partialU R r)) :=
  ⟨b0Reg41R0_radiusPureV hn hΛ h, b0Reg41R0_radiusU hn hΛ h,
    b0Reg41R0_scalarU hn hΛ h, b0Reg41R0_lapseU hn hΛ h, b0Reg41R0_radiusUU hn hΛ h⟩

/-- Graph node B0-REG41#S2-pure-u-derivatives:
pure-u words on the original region extend to the original region union cone through the
required orders three, three, and four. -/
theorem b0Reg41S2_pureU {n : ℕ} (hn : 4 ≤ n) {Λ uIn : ℝ} (hΛ : Λ < 0)
    {Ω2 r φ : ℝ × ℝ → ℝ} (h : Reg41Inputs n Λ uIn Ω2 r φ) :
    let R := toUV n '' regionII n Λ uIn
    let C := coneC0minus uIn
    Reg41AlongGood R R (R ∪ C) true 3 φ ∧
      Reg41AlongGood R R (R ∪ C) true 3 (fun p => Real.log (Ω2 p)) ∧
      Reg41AlongGood R R (R ∪ C) true 4 r := by
  obtain ⟨hp, hl, hr, _, _⟩ := b0Reg41S2_pureU_local hn hΛ h
  obtain ⟨hrs, hps, hls⟩ := reg41_smooth_inputs h
  have hU := (h.smoothSolution 2 le_rfl).2.1
  have transfer : ∀ {f : ℝ × ℝ → ℝ} {m : ℕ}, Reg41Smooth (toUV n '' regionII n Λ uIn) f →
      Reg41AlongGood (toUV n '' regionII n Λ uIn) (reg41Above n Λ uIn)
        (reg41Strip n Λ uIn) true m f →
      Reg41AlongGood (toUV n '' regionII n Λ uIn) (toUV n '' regionII n Λ uIn)
        (toUV n '' regionII n Λ uIn ∪ coneC0minus uIn) true m f := by
    intro f m hfs hf j hj
    have hjs : Reg41Smooth (toUV n '' regionII n Λ uIn)
        (reg41Along (toUV n '' regionII n Λ uIn) true j f) := by
      induction j with
      | zero => exact hfs
      | succ j ih => exact reg41Smooth_partial hU true (ih (by omega))
    exact reg41_ext_of_localExt (by omega) hΛ (hjs 0).continuousOn (hf j hj)
  exact ⟨transfer hps hp, transfer hls hl, transfer hrs hr⟩

end CriticalCollapse.B0

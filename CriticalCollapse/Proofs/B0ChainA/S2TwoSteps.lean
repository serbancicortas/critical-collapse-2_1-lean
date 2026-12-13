module

public import CriticalCollapse.Proofs.B0ChainA.S2Induction
public import CriticalCollapse.Proofs.Reg41b.Milestones

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.B0ChainA

open Set B0

/-- Graph node B0-REG41#S2-pure-u-derivatives (BRANCH-ZERO L.343-358):
assemble BOTH a=2,3 induction steps from precisely the R0/S1 induction data,
and extend the resulting original-domain words to the entire Region II union
cone. The six Q1-prime hypotheses are absent. -/
theorem b0Reg41S2_two_steps {n : ℕ} (hn : 1 ≤ n) {Λ uIn : ℝ} (hΛ : Λ < 0)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hSmooth : ∀ k : ℕ, 2 ≤ k →
      IsDoubleNullSolution k Λ (toUV n '' regionII n Λ uIn) Ω r φ)
    (hR0radius : ∃ rE : ℝ × ℝ → ℝ,
      ContinuousOn rE (reg41Strip n Λ uIn) ∧
      EqOn rE r (reg41Above n Λ uIn) ∧
      ∀ p ∈ reg41Strip n Λ uIn, 0 < rE p)
    (hInductive : Reg41UState (toUV n '' regionII n Λ uIn) (reg41Above n Λ uIn)
      (reg41Strip n Λ uIn) 0 r (fun p => Real.log (Ω p)) φ) :
    let R := toUV n '' regionII n Λ uIn
    ∀ a : ℕ, 2 ≤ a → a ≤ 3 →
      Reg41Ext R (coneC0minus uIn) (reg41Along R true a φ) ∧
      Reg41Ext R (coneC0minus uIn) (reg41Along R true a (fun p => Real.log (Ω p))) ∧
      Reg41Ext R (coneC0minus uIn) (reg41Along R true (a+1) r) := by
  have h1 := b0Reg41S2_induction_step hn hΛ hSmooth hR0radius 0 hInductive
  have h2 := b0Reg41S2_induction_step hn hΛ hSmooth hR0radius 1 h1
  let R := toUV n '' regionII n Λ uIn
  have hU := (hSmooth 2 le_rfl).2.1
  have hrs : Reg41Smooth R r := fun j =>
    (hSmooth (j+2) (by omega)).2.2.2.1.of_le (by norm_cast; omega)
  have hps : Reg41Smooth R φ := fun j =>
    (hSmooth (j+2) (by omega)).2.2.2.2.1.of_le (by norm_cast; omega)
  have hls : Reg41Smooth R (fun p => Real.log (Ω p)) := fun j =>
    ((hSmooth (j+2) (by omega)).2.2.1.of_le (by norm_cast; omega)).log
      (fun p hp => ((hSmooth 2 le_rfl).2.2.2.2.2.1 p hp).ne')
  have transfer {f : ℝ × ℝ → ℝ} (hfs : Reg41Smooth R f) (j : ℕ)
      (he : Reg41LocalExt (reg41Above n Λ uIn) (reg41Strip n Λ uIn)
        (reg41Along R true j f)) :
      Reg41Ext R (coneC0minus uIn) (reg41Along R true j f) := by
    have hjs : Reg41Smooth R (reg41Along R true j f) := by
      clear he
      induction j with
      | zero => exact hfs
      | succ j ih => exact reg41Smooth_partial hU true ih
    exact reg41_ext_of_localExt hn hΛ (hjs 0).continuousOn he
  dsimp only
  intro a ha ha3
  exact ⟨transfer hps a (h2.1 a (by omega)),
    transfer hls a (h2.2.1 a (by omega)),
    transfer hrs (a+1) (h2.2.2.1 (a+1) (by omega))⟩

end CriticalCollapse.B0ChainA

module

public import CriticalCollapse.Proofs.B0x287.Reg41
public import CriticalCollapse.Proofs.B0x287.S1Node

@[expose] public section

namespace CriticalCollapse.B0ChainA

open Set B0 B0x287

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
  exact B0x287.b0Reg41R0_order01 hn hΛ h

/-- Graph node B0-REG41#S1-mixed-to-pure:
all three exact mixed-reduction identities, the continuity implication at each
order N<=3, and the radius implication at order four. The pure-jet and reciprocal
continuity statements occur as antecedents of the claimed implication; they are
not assumed to be already established for the background. All calculus is within
Region II and uses precisely C3 scalar/log-lapse and C4 radius regularity. -/
theorem b0Reg41S1_mixedToPure {n : ℕ} (hn : 4 ≤ n) {Λ uIn : ℝ} (hΛ : Λ < 0)
    {r l φ : ℝ × ℝ → ℝ}
    (hps : ContDiffOn ℝ 3 φ (toUV n '' B0.regionII n Λ uIn))
    (hls : ContDiffOn ℝ 3 l (toUV n '' B0.regionII n Λ uIn))
    (hrs : ContDiffOn ℝ 4 r (toUV n '' B0.regionII n Λ uIn))
    (heG : EqOn (partialU (toUV n '' B0.regionII n Λ uIn)
        (partialV (toUV n '' B0.regionII n Λ uIn) φ))
      (reg41G (toUV n '' B0.regionII n Λ uIn) r φ) (toUV n '' B0.regionII n Λ uIn))
    (heHL : EqOn (partialU (toUV n '' B0.regionII n Λ uIn)
        (partialV (toUV n '' B0.regionII n Λ uIn) l))
      (reg41HL (toUV n '' B0.regionII n Λ uIn) Λ l φ) (toUV n '' B0.regionII n Λ uIn))
    (heHR : EqOn (partialU (toUV n '' B0.regionII n Λ uIn)
        (partialV (toUV n '' B0.regionII n Λ uIn) r))
      (reg41HR Λ l r) (toUV n '' B0.regionII n Λ uIn))
    (hrpos : ∀ p ∈ toUV n '' B0.regionII n Λ uIn, 0 < r p) :
    let R := toUV n '' B0.regionII n Λ uIn
    let S := R ∪ coneC0minus uIn
    (∀ a b : ℕ, 1 ≤ a → 1 ≤ b → a + b ≤ 3 →
      EqOn (mixedUV R a b φ) (mixedUV R (a - 1) (b - 1) (reg41G R r φ)) R) ∧
    (∀ a b : ℕ, 1 ≤ a → 1 ≤ b → a + b ≤ 3 →
      EqOn (mixedUV R a b l) (mixedUV R (a - 1) (b - 1) (reg41HL R Λ l φ)) R) ∧
    (∀ a b : ℕ, 1 ≤ a → 1 ≤ b → a + b ≤ 4 →
      EqOn (mixedUV R a b r) (mixedUV R (a - 1) (b - 1) (reg41HR Λ l r)) R) ∧
    (∀ N : ℕ, N ≤ 3 →
      (∀ j ≤ N, (∃ F, ContinuousOn F S ∧ EqOn F (reg41Along R true j φ) R) ∧
        (∃ F, ContinuousOn F S ∧ EqOn F (reg41Along R false j φ) R)) →
      (∀ j ≤ N, (∃ F, ContinuousOn F S ∧ EqOn F (reg41Along R true j l) R) ∧
        (∃ F, ContinuousOn F S ∧ EqOn F (reg41Along R false j l) R)) →
      (∀ j ≤ N, (∃ F, ContinuousOn F S ∧ EqOn F (reg41Along R true j r) R) ∧
        (∃ F, ContinuousOn F S ∧ EqOn F (reg41Along R false j r) R)) →
      (∃ F, ContinuousOn F S ∧ EqOn F (fun p => (r p)⁻¹) R) →
      (∀ j ≤ N, ∀ w : Fin j → Bool,
        ∃ F, ContinuousOn F S ∧ EqOn F (reg41Word R j w φ) R) ∧
      (∀ j ≤ N, ∀ w : Fin j → Bool,
        ∃ F, ContinuousOn F S ∧ EqOn F (reg41Word R j w l) R) ∧
      (∀ j ≤ N, ∀ w : Fin j → Bool,
        ∃ F, ContinuousOn F S ∧ EqOn F (reg41Word R j w r) R)) ∧
    ((∀ j ≤ 3, (∃ F, ContinuousOn F S ∧ EqOn F (reg41Along R true j φ) R) ∧
        (∃ F, ContinuousOn F S ∧ EqOn F (reg41Along R false j φ) R)) →
      (∀ j ≤ 3, (∃ F, ContinuousOn F S ∧ EqOn F (reg41Along R true j l) R) ∧
        (∃ F, ContinuousOn F S ∧ EqOn F (reg41Along R false j l) R)) →
      (∀ j ≤ 4, (∃ F, ContinuousOn F S ∧ EqOn F (reg41Along R true j r) R) ∧
        (∃ F, ContinuousOn F S ∧ EqOn F (reg41Along R false j r) R)) →
      (∃ F, ContinuousOn F S ∧ EqOn F (fun p => (r p)⁻¹) R) →
      ∀ j ≤ 4, ∀ w : Fin j → Bool,
        ∃ F, ContinuousOn F S ∧ EqOn F (reg41Word R j w r) R) := by
  exact B0x287.b0Reg41S1_mixedToPure hn hΛ hps hls hrs heG heHL heHR hrpos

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
  exact B0.b0Reg41S2_pureU hn hΛ h

/-- Graph node B0-REG41, unconditional conclusion:
phi and log lapse extend with one-sided C3 regularity, radius with C4 regularity, and the
positive lapse with C3 regularity, on every prescribed closed rectangle up to the cone. -/
theorem b0Reg41 {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) {uIn : ℝ}
    {Ω2 r φ : ℝ × ℝ → ℝ} (h : Reg41Inputs n Λ uIn Ω2 r φ) :
    ∃ Ω2' r' φ' : ℝ × ℝ → ℝ,
      EqOn Ω2' Ω2 (toUV n '' regionII n Λ uIn) ∧ EqOn r' r (toUV n '' regionII n Λ uIn) ∧
      EqOn φ' φ (toUV n '' regionII n Λ uIn) ∧
      ContinuousOn Ω2' (toUV n '' regionII n Λ uIn ∪ coneC0minus uIn) ∧
      ContinuousOn r' (toUV n '' regionII n Λ uIn ∪ coneC0minus uIn) ∧
      ContinuousOn φ' (toUV n '' regionII n Λ uIn ∪ coneC0minus uIn) ∧
      (∀ p ∈ coneC0minus uIn, 0 < Ω2' p) ∧
      ∀ u1 : ℝ, u1 < 0 → ∀ V1 ∈ Ioo (b0VC n Λ u1) 0,
        ContDiffOn ℝ 3 φ' (Icc uIn u1 ×ˢ Icc V1 0) ∧
        ContDiffOn ℝ 3 (fun p => Real.log (Ω2' p)) (Icc uIn u1 ×ˢ Icc V1 0) ∧
        ContDiffOn ℝ 4 r' (Icc uIn u1 ×ˢ Icc V1 0) ∧
        ContDiffOn ℝ 3 Ω2' (Icc uIn u1 ×ˢ Icc V1 0) := by
  exact B0.b0Reg41 hn hΛ h

/-- Graph node B0-REG41, first conclusion:
from precisely (Q0), (Q1'), every ordered coordinate word of phi and log lapse through
order three, and of radius through order four, extends continuously to Region II union the cone. -/
theorem b0Reg41_wordExtensions {n : ℕ} (hn : 4 ≤ n) {Λ uIn : ℝ} (hΛ : Λ < 0)
    {Ω2 r φ : ℝ × ℝ → ℝ} (h : Reg41Inputs n Λ uIn Ω2 r φ) :
    Reg41WordExtensions (toUV n '' regionII n Λ uIn) (coneC0minus uIn) 3 φ ∧
    Reg41WordExtensions (toUV n '' regionII n Λ uIn) (coneC0minus uIn) 3
      (fun p => Real.log (Ω2 p)) ∧
    Reg41WordExtensions (toUV n '' regionII n Λ uIn) (coneC0minus uIn) 4 r := by
  exact B0.b0Reg41_wordExtensions hn hΛ h

end CriticalCollapse.B0ChainA

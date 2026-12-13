module

public import CriticalCollapse.Proofs.B0x287.S1Identities
public import CriticalCollapse.Proofs.B0x287.S1Orders

@[expose] public section

namespace CriticalCollapse.B0x287

open Set B0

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
  intro R S
  obtain ⟨hφ,hl,hr⟩ := b0Reg41S1_identities hn hΛ hps hls hrs heG heHL heHR
  refine ⟨hφ,hl,hr,?_,?_⟩
  · intro N hN
    exact b0Reg41S1_orderN hn N hN hΛ hps hls hrs hrpos heG heHL heHR
  · intro hp hl hr hi
    exact (b0Reg41S1_extensions hn hΛ hps hls hrs hrpos heG heHL heHR hp hl hr hi).2.2

end CriticalCollapse.B0x287

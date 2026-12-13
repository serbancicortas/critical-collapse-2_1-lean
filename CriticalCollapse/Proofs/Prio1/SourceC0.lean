module

public import CriticalCollapse.Proofs.Prio1.C0Bounds
public import CriticalCollapse.Proofs.Prio1.SourceGeometry

@[expose] public section

namespace CriticalCollapse.Prio1

open Set

/-- Graph node RII-C0B (RII-MAIN-GAPS §5.2): the full C0B conclusion for
any source solution satisfying the geometric bootstrap estimates. A is the standing
coefficient of the caller's complete curve datum and precedes U,C. -/
theorem riiC0B_sourceBootstrap (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D Ω2 r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω2 r φ →
      (∀ q ∈ regionII c Λ uIn,
        |Ω2 q / partialV D r q - gammaA c Λ q| ≤
          |q.1| ^ ((2 - alphaC c) / 2) *
            (|q.2| ^ (c ^ 2) * |q.1| ^ (-c ^ 2) + |q.1| ^ (2 : ℕ))⁻¹ ∧
        |partialV D r q - dvRA c Λ q| ≤
          |q.1| ^ ((2 - alphaC c) / 2) *
            (1 + |q.1| ^ (c ^ 2 + 2) * |q.2| ^ (-c ^ 2))) →
      let P := regionIIV n c Λ uIn
      let w := Eiib299.chartW n
      let R : ℝ × ℝ → ℝ := fun p => r (w p)
      let O : ℝ × ℝ → ℝ := fun p =>
        (2 * (n : ℝ) * |p.2| ^ (2 * (n : ℝ) - 1)) * Ω2 (w p)
      (∀ p ∈ P,
        (|p.1| / 4 ≤ R p ∧ R p ≤ |p.1| ∧ 0 < R p) ∧
        (C⁻¹ * (|p.1| ^ (2 : ℕ) + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-c ^ 2))⁻¹ ≤
            O p / partialV P R p ∧
          O p / partialV P R p ≤ C *
            (|p.1| ^ (2 : ℕ) + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-c ^ 2))⁻¹) ∧
        (C⁻¹ * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ partialV P R p ∧
          partialV P R p ≤ C * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ∧
        (C⁻¹ * |p.1| ^ (c ^ 2) ≤ O p ∧ O p ≤ C * |p.1| ^ (c ^ 2)) ∧
        |partialU P R p + 1 / 2| ≤ C * |p.1| ^ (2 : ℕ) ∧
        |partialU P (partialV P R) p| ≤ C * |p.1| ^ (c ^ 2 + 1)) ∧
      ∃ R₀ U₀ : ℝ × ℝ → ℝ,
        ContinuousOn R₀ (P ∪ coneC0Minus uIn) ∧ EqOn R₀ R P ∧
        ContinuousOn U₀ (P ∪ coneC0Minus uIn) ∧ EqOn U₀ (partialU P R) P ∧
        ∀ p ∈ P ∪ coneC0Minus uIn,
          |p.1| / 4 ≤ R₀ p ∧ R₀ p ≤ |p.1| ∧ 0 < R₀ p ∧
          |U₀ p + 1 / 2| ≤ C * |p.1| ^ (2 : ℕ) := by
  obtain ⟨UC,hUC,C,hC,HC⟩ := riiC0B n hn Λ hΛ A hA
  obtain ⟨UG,hUG,HG⟩ := regionIISourceGeometry n hn Λ hΛ
  refine ⟨min UC UG,lt_min hUC hUG,C,hC,?_⟩
  intro c hc uIn huIn Ω2 r φ D hSol hCurve hA34
  have huC : uIn ∈ Ico (-UC) 0 := ⟨by linarith [huIn.1,min_le_left UC UG],huIn.2⟩
  have huG : uIn ∈ Ico (-UG) 0 := ⟨by linarith [huIn.1,min_le_right UC UG],huIn.2⟩
  obtain ⟨hRI,hRII,hcurve⟩ := HG c hc uIn huG Ω2 r φ hSol
  have hcne := (Phia285.canonicalParameter_bounds hn hc).2.2
  have hRID : regionI c Λ uIn ⊆ D := fun p hp =>
    ⟨hp.1,hp.2.2.1,hp.2.2.2.trans_lt (Riixi300.xi_vCurve_neg_of_neg hcne hΛ hp.2.1)⟩
  have hRIID : regionII c Λ uIn ⊆ D := fun p hp =>
    ⟨hp.1,(hcurve p.1 ⟨hp.1,hp.2.1⟩).le.trans hp.2.2.1,hp.2.2.2⟩
  exact HC c hc uIn huC D Ω2 r φ hRID hRIID hSol hCurve hA34

end CriticalCollapse.Prio1

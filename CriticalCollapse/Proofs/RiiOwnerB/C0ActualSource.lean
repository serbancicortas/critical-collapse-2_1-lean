module

public import CriticalCollapse.Proofs.RiiOwnerB.C0Source
public import CriticalCollapse.Proofs.Rii283.SourceRestriction
public import CriticalCollapse.Proofs.Rii283.XiData
public import CriticalCollapse.Proofs.Rii283.CurveInputs

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

open Set

/-- Graph node RII-C0B (RII-MAIN-GAPS §5.2): the complete C0B source export
for the original Region I curve datum and its common continuation. The curve
partial derivatives are transferred to the continuation domain internally,
using the actual source regularity and unique within-domain derivatives. -/
theorem riiC0B_actual_source (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ D : Set (ℝ × ℝ), ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      regionI c Λ uIn ⊆ D → regionII c Λ uIn ⊆ D →
      IsDoubleNullSolution 2 Λ D Ω2 r φ → HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω2 r φ →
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
  obtain ⟨UP, hUP, C, hC, HP⟩ := riiC0B_source n hn Λ hΛ A hA
  obtain ⟨UR, hUR, HR⟩ := Rii283.regionI_solution_of_extension n hn Λ hΛ
  obtain ⟨UC, hUC, HC⟩ := Rii283.scalarApproxOnCurveC_curve_inputs n hn Λ hΛ A hA
  refine ⟨min UP (min UR UC), lt_min hUP (lt_min hUR hUC), C, hC, ?_⟩
  intro c hc uIn huIn D Ω2 r φ hRI hRII hsol hdata hboot
  have huP : uIn ∈ Ico (-UP) 0 := ⟨by linarith [huIn.1, min_le_left UP (min UR UC)], huIn.2⟩
  have huR : uIn ∈ Ico (-UR) 0 := ⟨by linarith [huIn.1, min_le_right UP (min UR UC), min_le_left UR UC], huIn.2⟩
  have huC : uIn ∈ Ico (-UC) 0 := ⟨by linarith [huIn.1, min_le_right UP (min UR UC), min_le_right UR UC], huIn.2⟩
  have hsolRI := HR c hc uIn huR D Ω2 r φ hRI hsol
  have hcurve := HC c hc uIn huC Ω2 r φ hdata
  have hdataD : HasCurveCData c Λ uIn D A Ω2 r φ :=
    Rii283.Xi.hasCurveCData_extension hsol hsolRI.2.1 hRI (fun p hp => (hcurve p hp).1) hdata
  exact HP c hc uIn huP D Ω2 r φ hRII hsol hdataD hboot

end CriticalCollapse.RiiOwnerB

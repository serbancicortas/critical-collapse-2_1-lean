module

public import CriticalCollapse.Proofs.RiiOwnerC.Closure3.LapseThirdClosed

@[expose] public section
namespace CriticalCollapse.RiiOwnerC.Closure3
open Set Filter Topology

/-- Graph node P:main-proposition-region-ii#dV3-lapse-cancellation:
complete contract for the quantitative closed-extension consumer. All bound,
continuity, exact cancellation, size and borderline blow-up clauses remain;
global coefficient positivity is retained before the source fields. -/
theorem lapseCancellation_contract (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ UL > 0, ∃ CL > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*n) →
        ∀ uIn ∈ Ico (-UL) 0, ∀ Ω r φ : ℝ × ℝ → ℝ,
        let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
        IsDoubleNullSolution 2 Λ D Ω r φ → HasCenterData D (phiCenterLog c) Ω r φ →
        HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω r φ →
        let O : ℝ × ℝ → ℝ := fun p => (2*(n:ℝ)*|p.2|^(2*(n:ℝ)-1))*Ω (Eiib299.chartW n p)
    (∃ F : ℝ × ℝ → ℝ,
      ContinuousOn F (regionIIV n c Λ uIn ∪ coneC0Minus uIn) ∧
      EqOn F (partialV (regionIIV n c Λ uIn)
        (partialV (regionIIV n c Λ uIn)
          (partialV (regionIIV n c Λ uIn) (fun p => Real.log (O p)))))
        (regionIIV n c Λ uIn)) ∧
    (∀ p ∈ regionIIV n c Λ uIn,
      let R := regionIIV n c Λ uIn
      |partialV R (partialV R (partialV R (fun p => Real.log (O p)))) p| ≤
        CL * (|p.1| ^ (3 * c ^ 2 + 3) +
          |p.2| ^ (n - 2) * |uCurve c Λ (-|p.2| ^ (2 * n))| ^ (-1 / 2 : ℝ) +
          |p.2| ^ (n - 3) * |p.1| ^ (-1 / 2 : ℝ))) ∧
    (∀ V ∈ Ico (coordV n (vCurve c Λ uIn)) 0,
      let uC := uCurve c Λ (-|V| ^ (2 * n))
      4 * c ^ 2 * iteratedDerivWithin 3
          (fun W : ℝ => Real.log (1 + |W| ^ n / Real.sqrt |uC|)) (Iio 0) V +
        2 * c * iteratedDerivWithin 3 (GarfEight.chartPhi c n uC) (Iio 0) V = 0) ∧
    (let B : ℝ → ℝ := fun V => 2 * c * iteratedDerivWithin 3
        (GarfEight.chartPhi c n (uCurve c Λ (-|V| ^ (2 * n)))) (Iio 0) V;
      Asymptotics.IsTheta (𝓝[<] 0) B
        (fun V => |V| ^ (n - 3) * |uCurve c Λ (-|V| ^ (2 * n))| ^ (-1 / 2 : ℝ)) ∧
      Asymptotics.IsTheta (𝓝[<] 0)
        (fun V => |V| ^ (n - 3) * |uCurve c Λ (-|V| ^ (2 * n))| ^ (-1 / 2 : ℝ))
        (fun V => |V| ^ ((n : ℝ) - 3 - 2 * (n : ℝ) ^ 2 / (6 * n - 1))) ∧
      (n = 4 → Tendsto (fun V => |B V|) (𝓝[<] 0) atTop)) := by
  obtain ⟨U,hU,C,hC,H⟩ := dV3LapseCancellation n hn Λ hΛ A hA
  refine ⟨U,hU,C,hC,?_⟩
  intro c hc uIn huIn Ω r φ D hSol hData hCurve O
  exact (H c hc uIn huIn Ω r φ hSol hData hCurve).2

end CriticalCollapse.RiiOwnerC.Closure3

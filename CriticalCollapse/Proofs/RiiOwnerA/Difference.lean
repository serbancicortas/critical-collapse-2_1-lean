module

public import CriticalCollapse.Proofs.Rii283.DifferenceWeightedCharts
public import CriticalCollapse.Proofs.Rii283.WaveNormalization
public import CriticalCollapse.Proofs.RiiOwnerA.ScalarTraces

@[expose] public section

namespace CriticalCollapse.RiiOwnerA

open Set DoubleNull

/-- Graph node P:main-proposition-region-ii#difference-equation-psi
(arXiv v1 L.1539–1550): both radius-multiplied chart identities for the actual
Region I traces. This is an intermediate; radius cancellation remains open. -/
theorem differenceEquationPsi_weighted_sourceCharts (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
        let RI := regionI c Λ uIn
        let θC : ℝ → ℝ := fun v => Real.sqrt (r (uCurve c Λ v, v)) *
          partialV RI φ (uCurve c Λ v, v) / partialV RI r (uCurve c Λ v, v)
        let φC : ℝ → ℝ := fun u => φ (u, vCurve c Λ u)
        IsDoubleNullSolution 2 Λ RI Ω2 r φ → HasCurveCData c Λ uIn RI A Ω2 r φ →
        IsDoubleNullSolution 2 Λ (regionII c Λ uIn) Ω2 r φ →
        let R := regionII c Λ uIn
        let P := regionIIV n c Λ uIn
        let w := Eiib299.chartW n
        let φa := CriticalCollapse.phiA c Λ θC φC
        let ψ : ℝ × ℝ → ℝ := fun q => φ q - φa q
        let ψV : ℝ × ℝ → ℝ := fun q => φ (w q) - φa (w q)
        let Fa : ℝ × ℝ → ℝ := fun q =>
          2 * partialU R (partialV R φa) q + (-q.1 / 2)⁻¹ * (-(1 / 2)) * partialV R φa q +
            (-q.1 / 2)⁻¹ * dvRA c Λ q * partialU R φa q
        let Err : ℝ × ℝ → ℝ := fun q =>
          -Fa q - ((r q)⁻¹ * partialU R r q - (-q.1 / 2)⁻¹ * (-(1 / 2))) * partialV R φ q -
            ((r q)⁻¹ * partialV R r q - (-q.1 / 2)⁻¹ * dvRA c Λ q) * partialU R φ q
        (∀ p ∈ R,
          r p * (2 * partialU R (partialV R ψ) p + (-p.1 / 2)⁻¹ * (-(1 / 2)) * partialV R ψ p +
            (-p.1 / 2)⁻¹ * dvRA c Λ p * partialU R ψ p) = r p * Err p) ∧
        (∀ q ∈ P,
          r (w q) * (2 * partialU P (partialV P ψV) q - |q.1|⁻¹ * partialV P ψV q +
            (2 * (n : ℝ) * |q.1|⁻¹ * |q.2| ^ (2 * n - 1) + kappaLN n c Λ * |q.1| ^ (c ^ 2 + 1)) *
              partialU P ψV q) = r (w q) * (2 * (n : ℝ) * |q.2| ^ (2 * n - 1) * Err (w q))) := by
  obtain ⟨U, hU, HC⟩ := Rii283.scalarApproxOnCurveC_curve_inputs n hn Λ hΛ A hA
  refine ⟨U, hU, ?_⟩
  intro c hc uIn huIn Ω2 r φ RI θC φC hRI hdata hII
  have hcn := (Phia285.canonicalParameter_bounds hn hc).2.2
  obtain ⟨hθ, hφC⟩ := Rii283.scalarApproxOnCurveC_trace_regularity hcn hΛ huIn.2 Ω2 r φ hRI
    (HC c hc uIn huIn Ω2 r φ hdata)
  exact Rii283.differenceEquationPsi_weighted_charts n hn c Λ uIn hc hΛ huIn.2 Ω2 r φ θC φC hθ hφC hII

/-- Graph node P:main-proposition-region-ii#difference-equation-psi
(arXiv v1 L.824, L.1480–1486): exact remaining normalization obligation,
without inserting it into the source solution contract. -/
theorem differenceEquationPsi_normalization_iff {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hSol : IsDoubleNullSolution 2 Λ D Ω2 r φ)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    (2 * partialU D (partialV D φ) p + (r p)⁻¹ * partialU D r p * partialV D φ p +
      (r p)⁻¹ * partialV D r p * partialU D φ p = 0) ↔
      (r p = 0 → partialU D (partialV D φ) p = 0) :=
  Rii283.differenceEquationPsi_normalization_obligation hSol hp

end CriticalCollapse.RiiOwnerA

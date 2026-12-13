module

public import CriticalCollapse.Proofs.Rii283.DifferenceEquation

@[expose] public section

namespace CriticalCollapse.Rii283

open Set DoubleNull

/-- Graph node P:main-proposition-region-ii#difference-equation-psi
(arXiv v1 L.1539–1550): the exact radius-multiplied equation follows from the
undivided frozen wave equation without a radius-sign premise. This intermediate
isolates the remaining cancellation/typing obligation; it is not a proof of the
node's normalized equation. -/
theorem differenceEquationPsi_weighted_uv {Λ c : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ φa : ℝ × ℝ → ℝ} (hSol : IsDoubleNullSolution 2 Λ D Ω2 r φ)
    (hφa : ContDiffOn ℝ 1 φa D) (hφav : ContDiffOn ℝ 1 (partialV D φa) D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    let ψ : ℝ × ℝ → ℝ := fun q => φ q - φa q
    let Fa : ℝ × ℝ → ℝ := fun q =>
      2 * partialU D (partialV D φa) q + (-q.1 / 2)⁻¹ * (-(1 / 2)) * partialV D φa q +
        (-q.1 / 2)⁻¹ * dvRA c Λ q * partialU D φa q
    let Err : ℝ × ℝ → ℝ := fun q =>
      -Fa q - ((r q)⁻¹ * partialU D r q - (-q.1 / 2)⁻¹ * (-(1 / 2))) * partialV D φ q -
        ((r q)⁻¹ * partialV D r q - (-q.1 / 2)⁻¹ * dvRA c Λ q) * partialU D φ q
    r p * (2 * partialU D (partialV D ψ) p + (-p.1 / 2)⁻¹ * (-(1 / 2)) * partialV D ψ p +
      (-p.1 / 2)⁻¹ * dvRA c Λ p * partialU D ψ p) = r p * Err p := by
  intro ψ Fa Err
  by_cases hr : r p = 0
  · simp only [hr, zero_mul]
  · exact congrArg (fun x : ℝ => r p * x) (differenceEquationPsi_uv hSol hφa hφav hp hr)

/-- Graph node P:main-proposition-region-ii#difference-equation-psi
(arXiv v1 L.1486–1492, L.1480–1486): the actual integrated approximate scalar
satisfies the radius-multiplied source difference equation throughout Region II,
with no extra radius premise. Approximate regularity is discharged. -/
theorem differenceEquationPsi_weighted (n : ℕ) (hn : 4 ≤ n) (c Λ uIn : ℝ)
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0) (huIn : uIn < 0)
    (Ω2 r φ : ℝ × ℝ → ℝ) (θC φC : ℝ → ℝ)
    (hθ : ContDiffOn ℝ 1 θC (Ico (vCurve c Λ uIn) 0))
    (hφC : ContDiffOn ℝ 1 φC (Ico uIn 0))
    (hSol : IsDoubleNullSolution 2 Λ (regionII c Λ uIn) Ω2 r φ) :
    let R := regionII c Λ uIn
    let φa := CriticalCollapse.phiA c Λ θC φC
    let ψ : ℝ × ℝ → ℝ := fun q => φ q - φa q
    let Fa : ℝ × ℝ → ℝ := fun q =>
      2 * partialU R (partialV R φa) q + (-q.1 / 2)⁻¹ * (-(1 / 2)) * partialV R φa q +
        (-q.1 / 2)⁻¹ * dvRA c Λ q * partialU R φa q
    let Err : ℝ × ℝ → ℝ := fun q =>
      -Fa q - ((r q)⁻¹ * partialU R r q - (-q.1 / 2)⁻¹ * (-(1 / 2))) * partialV R φ q -
        ((r q)⁻¹ * partialV R r q - (-q.1 / 2)⁻¹ * dvRA c Λ q) * partialU R φ q
    ∀ p ∈ R,
      r p * (2 * partialU R (partialV R ψ) p + (-p.1 / 2)⁻¹ * (-(1 / 2)) * partialV R ψ p +
        (-p.1 / 2)⁻¹ * dvRA c Λ p * partialU R ψ p) = r p * Err p := by
  have hq0 := (Eiib299.csq_bounds_of_eq hn hc).2.2.1
  have hcn : c ≠ 0 := by intro hz; simp [hz] at hq0
  obtain ⟨hφa, hφav⟩ := differenceEquationPsi_approximate_regularity hn hcn hc hΛ huIn θC φC hθ hφC
  intro R φa ψ Fa Err p hp
  exact differenceEquationPsi_weighted_uv hSol hφa hφav hp

end CriticalCollapse.Rii283

module

public import CriticalCollapse.Proofs.BpChainB.Region

@[expose] public section
namespace CriticalCollapse.BpChainB
open Set

/--: Θ is the integral of the absolute difference
of the Ray-v integrands, with both derivatives within their solution domains. -/
noncomputable def thetaIntegralDifference (E D : Set (ℝ × ℝ))
    (r0 phi0 rl phil : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..q.2, |Model2.renormDvPhi D rl phil (q.1, v) ^ 2 * partialV D rl (q.1, v) -
    Model2.renormDvPhi E r0 phi0 (q.1, v) ^ 2 * partialV E r0 (q.1, v)|

/--: T is the supremum of the positive
normalized excess over the proposed a1 bound, on the source rectangle R. -/
noncomputable def excessSup (p : ℕ) (L u0 lam : ℝ) (E D R : Set (ℝ × ℝ))
    (O0 r0 rl : ℝ × ℝ → ℝ) : ℝ :=
  sSup ((fun q : ℝ × ℝ => Real.exp (coneB L u0 E O0 r0 (q.1, 0)) *
    max (|partialV D rl q - partialV E r0 q| -
      M1 L * |lam| * q.2 ^ (p + 1) * Real.exp (-coneB L u0 E O0 r0 (q.1, 0)) *
        coneX u0 E O0 r0 q.1 - 200 * lam ^ 2 * q.2 ^ (2 * p + 1)) 0) '' R)

/-- Graph node BP-PERT-a: assembly of all
six source clauses from the complete conclusions of the three open step nodes.
The coefficients are fixed source expressions, independent of λ and p.
The full predecessor also retains the graph's 0.0246 contraction clause;
the full region cutoff proves that bound in AbsorptionRegion.lean. -/
theorem bpPertA_of_inputs (p : ℕ) (L u0 A lam : ℝ)
    (E D R : Set (ℝ × ℝ)) (O0 r0 phi0 Ol rl phil : ℝ × ℝ → ℝ) :
    let U := |u0|
    let g0 := Model2.renormLapse E O0 r0
    let gl := Model2.renormLapse D Ol rl
    let gamma := fun u => g0 (u, 0)
    let b := fun u => coneB L u0 E O0 r0 (u, 0)
    let x := coneX u0 E O0 r0
    let Theta := thetaIntegralDifference E D r0 phi0 rl phil
    ∀ (hBPAbsorption : (∀ q ∈ R,
      |partialV D rl q - partialV E r0 q| ≤
        M1 L * |lam| * q.2 ^ (p + 1) * Real.exp (-b q.1) * x q.1 + 200 * lam ^ 2 * q.2 ^ (2 * p + 1) ∧
      (|gl q - g0 q| ≤ 2 * gamma q.1 * Theta q ∧
        Theta q ≤ 2100 * Real.sqrt L * |lam| * q.2 ^ (p + 1) * Real.sqrt (|q.1| * gamma q.1) +
          100 * lam ^ 2 * q.2 ^ (2 * p + 1) * Real.exp (b q.1)) ∧
      |rl q - r0 q| ≤
        M1 L * |lam| * q.2 ^ (p + 2) * Real.exp (-b q.1) * x q.1 + 200 * lam ^ 2 * q.2 ^ (2 * p + 2) ∧
      Real.exp (-b q.1) * |rl q * gl q - r0 q * g0 q| ≤
        2 * M1 L * |lam| * q.2 ^ (p + 2) * gamma q.1 * Real.exp (-2 * b q.1) * x q.1 +
        400 * lam ^ 2 * q.2 ^ (2 * p + 2) * gamma q.1 * Real.exp (-b q.1) +
        4200 * Real.sqrt L * |lam| * q.2 ^ (p + 1) * Real.exp (-b q.1) *
          (|q.1| * gamma q.1) ^ (3 / 2 : ℝ) +
        200 * lam ^ 2 * q.2 ^ (2 * p + 1) * |q.1| * gamma q.1) ∧
      excessSup p L u0 lam E D R O0 r0 rl = 0 ∧
      (∀ q ∈ R, (L / 4) * (8 + 2560000) * A * (q.2 * coneS L u0 E O0 r0 q.1) ≤ 246 / 10000) ∧
      (246 / 10000 : ℝ) < 1)
    (hBPDuR : ∀ q ∈ R, |partialU D rl q - partialU E r0 q| ≤
        K41 L U A * |lam| * q.2 ^ (p + 1) * Real.exp (-b q.1 / 2) * |q.1| ^ (1 / 2 : ℝ) * gamma q.1 +
          K42 L U * lam ^ 2 * q.2 ^ (2 * p + 1) * gamma q.1)
    (hBPDuPhi : ∀ q ∈ R, |Real.sqrt (rl q) * partialU D phil q - Real.sqrt (r0 q) * partialU E phi0 q| ≤
        K5 L U A * |lam| * |q.1|⁻¹ * q.2 ^ (p + 1)),
    ∀ q ∈ R,
      |partialV D rl q - partialV E r0 q| ≤
        M1 L * |lam| * q.2 ^ (p + 1) * Real.exp (-b q.1) * x q.1 + 200 * lam ^ 2 * q.2 ^ (2 * p + 1) ∧
      (|gl q - g0 q| ≤ 2 * gamma q.1 * Theta q ∧
        Theta q ≤ 2100 * Real.sqrt L * |lam| * q.2 ^ (p + 1) * Real.sqrt (|q.1| * gamma q.1) +
          100 * lam ^ 2 * q.2 ^ (2 * p + 1) * Real.exp (b q.1)) ∧
      |rl q - r0 q| ≤
        M1 L * |lam| * q.2 ^ (p + 2) * Real.exp (-b q.1) * x q.1 + 200 * lam ^ 2 * q.2 ^ (2 * p + 2) ∧
      |partialU D rl q - partialU E r0 q| ≤
        K41 L U A * |lam| * q.2 ^ (p + 1) * Real.exp (-b q.1 / 2) * |q.1| ^ (1 / 2 : ℝ) * gamma q.1 +
          K42 L U * lam ^ 2 * q.2 ^ (2 * p + 1) * gamma q.1 ∧
      |Real.sqrt (rl q) * partialU D phil q - Real.sqrt (r0 q) * partialU E phi0 q| ≤
        K5 L U A * |lam| * |q.1|⁻¹ * q.2 ^ (p + 1) ∧
      Real.exp (-b q.1) * |rl q * gl q - r0 q * g0 q| ≤
        2 * M1 L * |lam| * q.2 ^ (p + 2) * gamma q.1 * Real.exp (-2 * b q.1) * x q.1 +
        400 * lam ^ 2 * q.2 ^ (2 * p + 2) * gamma q.1 * Real.exp (-b q.1) +
        4200 * Real.sqrt L * |lam| * q.2 ^ (p + 1) * Real.exp (-b q.1) *
          (|q.1| * gamma q.1) ^ (3 / 2 : ℝ) +
        200 * lam ^ 2 * q.2 ^ (2 * p + 1) * |q.1| * gamma q.1 := by
  dsimp only
  intro hBPAbsorption hBPDuR hBPDuPhi q hq
  obtain ⟨ha1, ha2, ha3, ha6⟩ := hBPAbsorption.1 q hq
  exact ⟨ha1, ha2, ha3, hBPDuR q hq, hBPDuPhi q hq, ha6⟩

end CriticalCollapse.BpChainB

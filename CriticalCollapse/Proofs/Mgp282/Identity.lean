module

public import CriticalCollapse.Proofs.Mgp282.Owner

@[expose] public section
namespace CriticalCollapse.Mgp282
open Set BondiS210

/-- Graph node MG-PSI-ID (MASS-GAP L553–555): the pointwise Ψ
identity, stated as the exact classical derivative value along generators:
`2n(g) + (gb/r)g - (3gb/(4r²))Ψ - 2gb_r g - |Λ|γr²X²Ψ = G`.
HasDerivWithinAt encodes the one-sided derivative at source endpoints. -/
theorem mgPsiId {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D P : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ)
    (hf : ContDiffOn ℝ 3 φd (Icc 0 R)) (hP : P ⊆ D)
    (hpast : ∀ p ∈ P, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ P)
    (hv : ∀ q ∈ P, 0 < partialV D r q) (hSU : UniqueDiffOn ℝ (P \ centerLine)) :
    let U := bondiImage D r (P \ centerLine)
    let w := bondiW D r φ (P \ centerLine)
    let X := bondiX D r φ (P \ centerLine)
    let gb := bondiGamBar D r (P \ centerLine)
    let gam := bondiGam D Ω2 r (P \ centerLine)
    let g := partialV U (psi U w)
    ∀ v : ℝ, let χ := incomingCurve D P r v
      let I := incomingTimes D P r v
      ∀ s ∈ I, HasDerivWithinAt (fun t => g (χ t))
        ((sourceG U gb X (χ s) - gb (χ s) / (χ s).2 * g (χ s) +
          (3 * gb (χ s) / (4 * (χ s).2 ^ 2)) * psi U w (χ s) +
          2 * partialV U gb (χ s) * g (χ s) +
          |Λ| * gam (χ s) * (χ s).2 ^ 2 * X (χ s) ^ 2 * psi U w (χ s)) / 2) I s := by
  dsimp only
  intro v s hs
  have hd := (mgPsiReg hΛ h hf hP hpast hv hSU).2.1 v |>.2 s hs
  convert hd using 1
  unfold sourceH
  ring

end CriticalCollapse.Mgp282

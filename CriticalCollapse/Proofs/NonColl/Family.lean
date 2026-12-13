module

public import CriticalCollapse.Proofs.NonColl.Convergence
public import CriticalCollapse.Model.IsMaximalDevelopment
public import CriticalCollapse.Model.FormsSingularity

@[expose] public section

namespace CriticalCollapse.NonColl

open Set

/-- Graph node P:main-noncollapsing-proposition#in-particular-family
(BNASM-CLOSE §6.4): arbitrarily small C2 perturbations, existence of a
maximal classical C3 development for each family member, and every such
development has the full domain with regular centre. Both unproved
predecessor conclusions are retained in full: convergence includes C2
membership and every derivative order 0,1,2; BN-13 includes existence
and equality of the domain for every maximal development. -/
theorem mainNoncollapsingProposition_inParticularFamily_of_inputs
    {Λ rIn εfam : ℝ} {d : ℝ → ℝ → ℝ} {d0 : ℝ → ℝ}
    (hεfam : 0 < εfam)
    (hConvergenceOnCIn : ∃ C : ℝ, 0 < C ∧
      ContDiffOn ℝ 2 d0 (Icc 0 rIn) ∧
      ∀ ε ∈ Ioo (0 : ℝ) εfam,
        ContDiffOn ℝ 2 (d (-ε)) (Icc 0 rIn) ∧
        ∀ i ≤ 2, ∀ ρ ∈ Icc 0 rIn,
          |iteratedDerivWithin i (d (-ε)) (Icc 0 rIn) ρ -
            iteratedDerivWithin i d0 (Icc 0 rIn) ρ| ≤ C * ε)
    (hBN13 : ∀ lam ∈ Ioo (-εfam) (0 : ℝ),
      (∃ (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ rIn (d lam) D Ω2 r φ) ∧
      ∀ (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ rIn (d lam) D Ω2 r φ →
          D = domainOfDependence rIn) :
    ContDiffOn ℝ 2 d0 (Icc 0 rIn) ∧
    (∀ lam ∈ Ioo (-εfam) (0 : ℝ), ContDiffOn ℝ 2 (d lam) (Icc 0 rIn)) ∧
    (∀ δ > 0, ∃ ε ∈ Ioo (0 : ℝ) εfam, ∀ i ≤ 2, ∀ ρ ∈ Icc 0 rIn,
      |iteratedDerivWithin i (d (-ε)) (Icc 0 rIn) ρ -
        iteratedDerivWithin i d0 (Icc 0 rIn) ρ| < δ) ∧
    (∀ lam ∈ Ioo (-εfam) (0 : ℝ),
      ∃ (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ rIn (d lam) D Ω2 r φ) ∧
    (∀ lam ∈ Ioo (-εfam) (0 : ℝ),
      ∀ (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ rIn (d lam) D Ω2 r φ →
        D = domainOfDependence rIn ∧ ¬ FormsSingularity rIn D ∧
        (∀ p ∈ domainOfDependence rIn,
          0 ≤ r p ∧ (r p = 0 ↔ p ∈ centerLine)) ∧
        (∀ p ∈ domainOfDependence rIn,
          p ∈ centerLine → hawkingMass Λ D Ω2 r p = 0)) := by
  obtain ⟨C, hC, hd0, hconv⟩ := hConvergenceOnCIn
  refine ⟨hd0, ?_, ?_, ?_, ?_⟩
  · intro lam hlam
    have he : -lam ∈ Ioo (0 : ℝ) εfam := ⟨by linarith [hlam.2], by linarith [hlam.1]⟩
    simpa only [neg_neg] using (hconv (-lam) he).1
  · exact mainNoncollapsing_arbitrarilySmallC2 hεfam hC
      (fun ε hε => (hconv ε hε).2)
  · intro lam hlam
    exact (hBN13 lam hlam).1
  · intro lam hlam D Ω2 r φ hmax
    have hD := (hBN13 lam hlam).2 D Ω2 r φ hmax
    have hreg := hmax.1.2.2.2.2.2.2.1
    have hmass := hmax.1.2.2.2.2.2.2.2.1
    refine ⟨hD, ?_, ?_, ?_⟩
    · intro hsing
      exact hsing hD
    · intro p hp
      exact hreg p (hD.symm ▸ hp)
    · intro p hp hc
      exact hmass p (hD.symm ▸ hp) hc

end CriticalCollapse.NonColl

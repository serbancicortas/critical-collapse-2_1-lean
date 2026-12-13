module

public import CriticalCollapse.Proofs.Cm232.Calculus

@[expose] public section
namespace CriticalCollapse.P51x289
open Set

/-- Graph node P51E3-MIX (P51-E3-ROWS L150–168, Corr-6): all transverse
jets have classical u-slice derivatives given by the commuted mixed sources.
This applies through j=k for scalar/log-lapse and i=k+1 for radius. -/
theorem p51e3Mix {I J : Set ℝ} {k : ℕ} {Λ : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hI : I.OrdConnected) (hJ : J.OrdConnected) (hIn : I.Nontrivial) (hJn : J.Nontrivial)
    (hsol : IsDoubleNullSolution k Λ (I ×ˢ J) Ω2 r φ)
    (hr : ∀ p ∈ I ×ˢ J, 0 < r p) :
    (∀ j : ℕ, 1 ≤ j → j ≤ k → ∀ p ∈ I ×ˢ J,
      HasDerivWithinAt (fun u => ((partialV (I ×ˢ J))^[j] φ) (u,p.2))
        (((partialV (I ×ˢ J))^[j-1] (Ode4.bn08PhiSource (I ×ˢ J) r φ)) p) I p.1 ∧
      HasDerivWithinAt (fun u => ((partialV (I ×ˢ J))^[j]
        (fun q => Real.log (Ω2 q))) (u,p.2))
        (((partialV (I ×ˢ J))^[j-1] (Ode4.bn08LogSource Λ (I ×ˢ J) Ω2 φ)) p) I p.1) ∧
    (∀ i : ℕ, 1 ≤ i → i ≤ k+1 → ∀ p ∈ I ×ˢ J,
      HasDerivWithinAt (fun u => ((partialV (I ×ˢ J))^[i] r) (u,p.2))
        (((partialV (I ×ˢ J))^[i-1] (Ode4.bn08RadiusSource Λ Ω2 r)) p) I p.1) ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ k →
      ContinuousOn ((partialV (I ×ˢ J))^[j-1] (Ode4.bn08PhiSource (I ×ˢ J) r φ)) (I ×ˢ J) ∧
      ContinuousOn ((partialV (I ×ˢ J))^[j-1] (Ode4.bn08LogSource Λ (I ×ˢ J) Ω2 φ)) (I ×ˢ J)) ∧
    (∀ i : ℕ, 1 ≤ i → i ≤ k+1 →
      ContinuousOn ((partialV (I ×ˢ J))^[i-1] (Ode4.bn08RadiusSource Λ Ω2 r)) (I ×ˢ J)) := by
  have hd := Bnc04b.auxiliaryVanishingJets_transverseDerivatives hI hJ hIn hJn hsol hr
  obtain ⟨hF,hG,hH,_⟩ := Bnc04b.auxiliarySources hsol hr
  refine ⟨?_,?_,?_,?_⟩
  · intro j hj hjk p hp
    have hh := hd.1 (j-1) (by omega) p hp
    simpa only [Nat.sub_add_cancel hj] using hh
  · intro i hi hik p hp
    have hh := hd.2 (i-1) (by omega) p hp
    simpa only [Nat.sub_add_cancel hi] using hh
  · intro j hj hjk
    constructor
    · exact (Calc.contDiffOn_iterate_partialV hsol.2.1 (j-1) 0
        (hF.of_le (by exact_mod_cast (show 0+(j-1) ≤ k-1 by omega)))).continuousOn
    · exact (Calc.contDiffOn_iterate_partialV hsol.2.1 (j-1) 0
        (hG.of_le (by exact_mod_cast (show 0+(j-1) ≤ k-1 by omega)))).continuousOn
  · intro i hi hik
    exact (Calc.contDiffOn_iterate_partialV hsol.2.1 (i-1) 0
      (hH.of_le (by exact_mod_cast (show 0+(i-1) ≤ k by omega)))).continuousOn

end CriticalCollapse.P51x289

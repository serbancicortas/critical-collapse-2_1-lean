module

public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition.Chart

@[expose] public section

namespace CriticalCollapse.Cond

open Set DoubleNull

/-- All chart fields used by the Bondi and convergence premises pull back to the frozen operators. -/
theorem frozenChart_fields {D : Set (ℝ × ℝ)} {Λ : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 3 Λ D Ω r φ) (hv : ∀ p ∈ D, 0 < partialV D r p)
    (hi : InjOn (Gt36.bondiMap r) D)
    (hinv : ContDiffOn ℝ 3 (Function.invFunOn (Gt36.bondiMap r) D) (Gt36.bondiMap r '' D)) :
    let A := Gt36.bondiMap r
    let Dᵣ := A '' D
    let inv := Function.invFunOn A D
    let f := φ ∘ inv
    let g := lapseGamma D Ω r ∘ inv
    let h := lapseGammaBar D r ∘ inv
    let N := fun q => BondiConv2.bondiN Dᵣ (h q) f q
    (EqOn (f ∘ A) φ D ∧ EqOn (partialV Dᵣ f ∘ A) (bondiDr1 D r φ) D ∧
      EqOn (partialV Dᵣ (partialV Dᵣ f) ∘ A) (bondiDr2 D r φ) D ∧
      EqOn (partialV Dᵣ (partialV Dᵣ (partialV Dᵣ f)) ∘ A) (bondiDr3 D r φ) D) ∧
    (EqOn (g ∘ A) (lapseGamma D Ω r) D ∧
      EqOn (partialV Dᵣ g ∘ A) (bondiDr1 D r (lapseGamma D Ω r)) D ∧
      EqOn (partialV Dᵣ (partialV Dᵣ g) ∘ A) (bondiDr2 D r (lapseGamma D Ω r)) D ∧
      EqOn (partialV Dᵣ (partialV Dᵣ (partialV Dᵣ g)) ∘ A) (bondiDr3 D r (lapseGamma D Ω r)) D) ∧
    (EqOn (h ∘ A) (lapseGammaBar D r) D ∧
      EqOn (partialV Dᵣ h ∘ A) (bondiDr1 D r (lapseGammaBar D r)) D ∧
      EqOn (partialV Dᵣ (partialV Dᵣ h) ∘ A) (bondiDr2 D r (lapseGammaBar D r)) D ∧
      EqOn (partialV Dᵣ (partialV Dᵣ (partialV Dᵣ h)) ∘ A) (bondiDr3 D r (lapseGammaBar D r)) D) ∧
    (EqOn (N ∘ A) (partialU D φ) D ∧
      EqOn (partialV Dᵣ N ∘ A) (bondiDr1 D r (partialU D φ)) D ∧
      EqOn (partialV Dᵣ (partialV Dᵣ N) ∘ A) (bondiDr2 D r (partialU D φ)) D) := by
  intro A Dᵣ inv f g h N
  have hm : MapsTo inv Dᵣ D := (surjOn_image A D).mapsTo_invFunOn
  have hl (k : ℝ × ℝ → ℝ) : EqOn ((k ∘ inv) ∘ A) k D :=
    fun p hp => congrArg k (hi.leftInvOn_invFunOn hp)
  have hr := hSol.2.2.2.1.differentiableOn (by norm_num)
  have hf : ContDiffOn ℝ 3 f Dᵣ := hSol.2.2.2.2.1.comp hinv hm
  have hfields := Gt36.gt36_forward_regularity hSol hv
  have hg : ContDiffOn ℝ 3 g Dᵣ := hfields.2.1.comp hinv hm
  have hh : ContDiffOn ℝ 3 h Dᵣ := hfields.2.2.1.comp hinv hm
  have hn := frozenChart_null hSol.2.1 hr hi (hf.differentiableOn (by norm_num))
  have hN : ContDiffOn ℝ 2 N Dᵣ :=
    ((contDiffOn_partialU (n := 2) hSol.2.2.2.2.1 hSol.2.1).comp
      (hinv.of_le (by norm_num)) hm).congr hn
  have heN : EqOn (N ∘ A) (partialU D φ) D :=
    fun p hp => (hn (mem_image_of_mem A hp)).trans (hl (partialU D φ) hp)
  exact ⟨frozenChart_radial hSol.2.1 hr hv hf (hl _),
    frozenChart_radial hSol.2.1 hr hv hg (hl _),
    frozenChart_radial hSol.2.1 hr hv hh (hl _),
    frozenChart_radialTwo hSol.2.1 hr hv hN heN⟩

end CriticalCollapse.Cond

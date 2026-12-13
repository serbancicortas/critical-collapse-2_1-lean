module

public import CriticalCollapse.Proofs.Calc.PartialCalc
public import CriticalCollapse.Model.IsDoubleNullSolution

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set

/-- Graph node BNC-05#extension:
replacing each field by its equal extension on the old carrier preserves
the actual frozen solution predicate and all five within-domain equations. -/
theorem bnc05_solution_congr {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ Ω' r' φ' : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution k Λ D Ω r φ)
    (hΩ : EqOn Ω' Ω D) (hr : EqOn r' r D) (hφ : EqOn φ' φ D) :
    IsDoubleNullSolution k Λ D Ω' r' φ' := by
  obtain ⟨hk,hD,hΩreg,hrreg,hφreg,hpos,heq⟩ := hsol
  have hU {f g : ℝ × ℝ → ℝ} (he : EqOn f g D) :
      EqOn (partialU D f) (partialU D g) D := fun p hp => Calc.partialU_congr he hp
  have hV {f g : ℝ × ℝ → ℝ} (he : EqOn f g D) :
      EqOn (partialV D f) (partialV D g) D := fun p hp => Calc.partialV_congr he hp
  have hUV {f g : ℝ × ℝ → ℝ} (he : EqOn f g D) := hU (hV he)
  have hLog : EqOn (fun p => Real.log (Ω' p)) (fun p => Real.log (Ω p)) D :=
    fun p hp => congrArg Real.log (hΩ hp)
  have hFluxU : EqOn (fun p => (Ω' p)⁻¹*partialU D r' p)
      (fun p => (Ω p)⁻¹*partialU D r p) D := by
    intro p hp
    dsimp only
    rw [hΩ hp,hU hr hp]
  have hFluxV : EqOn (fun p => (Ω' p)⁻¹*partialV D r' p)
      (fun p => (Ω p)⁻¹*partialV D r p) D := by
    intro p hp
    dsimp only
    rw [hΩ hp,hV hr hp]
  refine ⟨hk,hD,hΩreg.congr hΩ,hrreg.congr hr,hφreg.congr hφ,
    fun p hp => (hΩ hp).symm ▸ hpos p hp,?_⟩
  intro p hp
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [hr hp,hUV hφ hp,hU hr hp,hV hφ hp,hV hr hp,hU hφ hp]
    exact (heq p hp).1
  · rw [hUV hr hp,hΩ hp,hr hp]
    exact (heq p hp).2.1
  · rw [hUV hLog hp,hU hφ hp,hV hφ hp,hΩ hp]
    exact (heq p hp).2.2.1
  · rw [hU hFluxU hp,hΩ hp,hr hp,hU hφ hp]
    exact (heq p hp).2.2.2.1
  · rw [hV hFluxV hp,hΩ hp,hr hp,hV hφ hp]
    exact (heq p hp).2.2.2.2

end CriticalCollapse.BnChainD

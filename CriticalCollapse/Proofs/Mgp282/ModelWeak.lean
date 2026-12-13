module

public import CriticalCollapse.Proofs.Mgp282.WeakTests

@[expose] public section
namespace CriticalCollapse.Mgp282
open Set BondiS210 MeasureTheory
open scoped Distributions

/-- Graph node MG-PSI-REG#stepE (MASS-GAP L630): the proved model
transport distribution supplies the formal-adjoint integral identity for
every smooth compactly supported test in the Bondi interior. -/
lemma mgPsiRegStepE_weak {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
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
    ∀ τ : TestFunction (⟨interior U, isOpen_interior⟩ : TopologicalSpace.Opens (ℝ × ℝ)) ℝ ⊤,
      (∫ q, g q * (-fderiv ℝ τ q (1,0) + gb q / 2 * fderiv ℝ τ q (0,1) +
        partialV U gb q / 2 * τ q)) = ∫ q, (sourceH Λ U gb gam X w q / 2) * τ q := by
  dsimp only
  let U := bondiImage D r (P \ centerLine)
  let w := bondiW D r φ (P \ centerLine)
  let X := bondiX D r φ (P \ centerLine)
  let gb := bondiGamBar D r (P \ centerLine)
  let gam := bondiGam D Ω2 r (P \ centerLine)
  let g := partialV U (psi U w)
  let H := sourceH Λ U gb gam X w
  have hA := mgPsiRegStepA hΛ h hf hP hpast hv hSU
  have hU := bondiImage_uniqueDiffOn hΛ h hSU hP hpast hv
  have hgbR : ContinuousOn (partialV U gb) U :=
    (DoubleNull.contDiffOn_partialV (n := 1) hA.2.2.2.1.1 hU).continuousOn
  have hD := (mgPsiRegStepCD hΛ h hf hP hpast hv hSU).2.1
  have he : Distribution.lineDerivCLM (n := ⊤) (k := ⊤) (1,0) (regularDist U g) -
      (1 / 2 : ℝ) • Distribution.lineDerivCLM (n := ⊤) (k := ⊤) (0,1)
        (regularDist U (fun q => gb q * g q)) +
      (1 / 2 : ℝ) • regularDist U (fun q => partialV U gb q * g q) =
      regularDist U (fun q => H q / 2) := by
    have hs := congrArg (fun T => (1 / 2 : ℝ) • T) hD
    have hr : regularDist U (fun q => H q / 2) = (1 / 2 : ℝ) • regularDist U H := by
      simpa [div_eq_mul_inv, mul_comm] using regularDist_const_mul (1 / 2 : ℝ)
        (U := U) (f := H)
    rw [hr]
    calc
      _ = (1 / 2 : ℝ) • (2 • Distribution.lineDerivCLM (n := ⊤) (k := ⊤) (1,0)
        (regularDist U g) - Distribution.lineDerivCLM (n := ⊤) (k := ⊤) (0,1)
        (regularDist U (fun q => gb q * g q)) + regularDist U (fun q => partialV U gb q * g q)) := by
          module
      _ = _ := hs
  exact transport_distribution_test hA.1.2.2 (hA.2.2.1.div_const 2)
    hA.2.2.2.1.1.continuousOn hgbR he

end CriticalCollapse.Mgp282

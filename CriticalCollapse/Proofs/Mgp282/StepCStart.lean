module

public import CriticalCollapse.Proofs.Mgp282.StepB
public import Mathlib.Analysis.Distribution.Distribution

@[expose] public section
namespace CriticalCollapse.Mgp282
open Set MeasureTheory BondiS210

/-- Graph node MG-PSI-REG#stepCD, first sentence of Step C (MASS-GAP L601):
the radial distributional derivative of the actual classical expression E
vanishes on the interior of the Bondi image. No fourth scalar derivative
is used or assumed. -/
theorem mgPsiRegStepC_derivative_zero {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D P : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ)
    (hf : ContDiffOn ℝ 3 φd (Icc 0 R)) (hP : P ⊆ D)
    (hpast : ∀ p ∈ P, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ P)
    (hv : ∀ q ∈ P, 0 < partialV D r q) (hSU : UniqueDiffOn ℝ (P \ centerLine)) :
    let U := bondiImage D r (P \ centerLine)
    let w := bondiW D r φ (P \ centerLine)
    let X := bondiX D r φ (P \ centerLine)
    let gb := bondiGamBar D r (P \ centerLine)
    let V : TopologicalSpace.Opens (ℝ × ℝ) := ⟨interior U, isOpen_interior⟩
    Distribution.lineDerivCLM (0, 1)
      (Distribution.ofFun V (fun q =>
        2 * q.2 * partialU U (partialV U w) q + partialU U w q -
        partialV U (fun p => p.2 * gb p * partialV U w p) q -
        partialV U (fun p => sourceB U gb p * X p) q) volume ⊤) =
      (0 : Distribution V ℝ ⊤) := by
  dsimp only
  let U := bondiImage D r (P \ centerLine)
  let V : TopologicalSpace.Opens (ℝ × ℝ) := ⟨interior U, isOpen_interior⟩
  have he := (mgPsiRegStepB hΛ h hf hP hpast hv hSU).2.1
  have hae : (fun q =>
        2 * q.2 * partialU U (partialV U (bondiW D r φ (P \ centerLine))) q +
        partialU U (bondiW D r φ (P \ centerLine)) q -
        partialV U (fun p => p.2 * bondiGamBar D r (P \ centerLine) p *
          partialV U (bondiW D r φ (P \ centerLine)) p) q -
        partialV U (fun p => sourceB U (bondiGamBar D r (P \ centerLine)) p *
          bondiX D r φ (P \ centerLine) p) q) =ᵐ[volume.restrict V] 0 := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := interior U) isOpen_interior.measurableSet]
      with q hq
    exact he q (interior_subset hq)
  rw [Distribution.ofFun_congr_ae hae, Distribution.ofFun_zero, map_zero]

/-- Graph node MG-PSI-REG#stepCD, Step C(iv) (MASS-GAP L605):
the classical second radial derivative of B X is exactly r^(-1/2) G. -/
lemma sourceG_unweighted {U : Set (ℝ × ℝ)} {gb X : ℝ × ℝ → ℝ}
    {q : ℝ × ℝ} (hr : 0 < q.2) :
    partialV U (partialV U (fun p => sourceB U gb p * X p)) q =
      q.2 ^ (-1 / 2 : ℝ) * sourceG U gb X q := by
  have he : q.2 ^ (-1 / 2 : ℝ) * Real.sqrt q.2 = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hr]
    norm_num
  unfold sourceG
  rw [← mul_assoc, he, one_mul]

end CriticalCollapse.Mgp282

module

public import CriticalCollapse.Proofs.Mgp282.ScalarIdentity
public import CriticalCollapse.Proofs.Mgp282.GeneratorCalculus

@[expose] public section
namespace CriticalCollapse.Mgp282
open Set BondiS210

/-- Graph node MG-H1#transport, Step 1 (MASS-GAP L379): the exact
source ψ energy/Jacobian derivative along every incoming generator. The
classical jet regularity and energy identity are discharged in the model;
the curve and Jacobian equations are precisely the source generator equations.
Integration over the label family, including centre arrivals, is separate. -/
theorem mgH1Transport_modelProduct {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D P : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ)
    (hf : ContDiffOn ℝ 3 φd (Icc 0 R)) (hP : P ⊆ D)
    (hpast : ∀ p ∈ P, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ P)
    (hv : ∀ q ∈ P, 0 < partialV D r q) (hSU : UniqueDiffOn ℝ (P \ centerLine)) :
    let U := bondiImage D r (P \ centerLine)
    let X := bondiX D r φ (P \ centerLine)
    let gb := bondiGamBar D r (P \ centerLine)
    let ps := scalarPsi X
    ∀ {I : Set ℝ} {χ : ℝ → ℝ × ℝ} {v : ℝ → ℝ} {s : ℝ}, s ∈ I →
      MapsTo χ I U →
      HasDerivWithinAt χ (1, -(gb (χ s)) / 2) I s →
      HasDerivWithinAt v (-(1 / 2) * partialV U gb (χ s) * v s) I s →
      HasDerivWithinAt (fun t => partialV U ps (χ t) ^ 2 * v t)
        (v s * (-gb (χ s) / (χ s).2 * partialV U ps (χ s) ^ 2 +
          3 * gb (χ s) / (8 * (χ s).2 ^ 2) * partialV U (fun q => ps q ^ 2) (χ s) +
          3 / 2 * partialV U gb (χ s) * partialV U ps (χ s) ^ 2 +
          ps (χ s) * partialV U ps (χ s) *
            (partialV U (partialV U gb) (χ s) - partialV U gb (χ s) / (χ s).2))) I s := by
  dsimp only
  let U := bondiImage D r (P \ centerLine)
  let X := bondiX D r φ (P \ centerLine)
  let gb := bondiGamBar D r (P \ centerLine)
  let ps := scalarPsi X
  have hu := bondiImage_uniqueDiffOn hΛ h hSU hP hpast hv
  have hjet := (mgS7Reg_scalarJet hΛ h hf hP hpast hv hSU).1
  intro I χ v s hs hmap hχ hvd
  have hq := hmap hs
  have hg := hjet.differentiableOn (by norm_num) (χ s) hq
  have hd := generator_energy_product hg hχ hmap hvd
  have he := (w2IdentityForPsi hΛ h hf hP hpast hv hSU (χ s) hq).1
  rw [DoubleNull.partialU_sq (hu (χ s) hq) hg,
    DoubleNull.partialV_sq (hu (χ s) hq) hg] at he
  convert hd using 1
  have hmul := congrArg (fun x : ℝ => v s * x) he
  linear_combination -hmul

end CriticalCollapse.Mgp282

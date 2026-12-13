module

public import CriticalCollapse.Proofs.Mgp282.Calculus

@[expose] public section
namespace CriticalCollapse.Mgp282
open Set Cont180

/-- Graph node MG-PSI-REG#stepCD (MASS-GAP L609): the two source radial
weights satisfy r^(3/2) = r sqrt(r) on positive radii. -/
lemma power_threeHalves {x : ℝ} (hx : 0 < x) :
    x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  calc
    x ^ (3 / 2 : ℝ) = x ^ (1 + 1 / 2 : ℝ) := by norm_num
    _ = x ^ (1 : ℝ) * x ^ (1 / 2 : ℝ) := Real.rpow_add hx _ _
    _ = x * Real.sqrt x := by rw [Real.rpow_one, Real.sqrt_eq_rpow]

/-- Graph node MG-PSI-REG#stepCD (MASS-GAP L609): radial derivative of
the square-root weight within the source domain. -/
lemma sqrt_partialV {U : Set (ℝ × ℝ)} {q : ℝ × ℝ}
    (hu : UniqueDiffWithinAt ℝ U q) (hr : 0 < q.2) :
    partialV U (fun p => Real.sqrt p.2) q = 1 / (2 * Real.sqrt q.2) := by
  rw [partialV_comp_real hu (Real.hasDerivAt_sqrt hr.ne') differentiableWithinAt_snd,
    radial_partialV hu, mul_one]

/-- Graph node MG-PSI-REG#stepCD (MASS-GAP L609): the square-root
weight is independent of Bondi time within the source domain. -/
lemma sqrt_partialU {U : Set (ℝ × ℝ)} {q : ℝ × ℝ}
    (hu : UniqueDiffWithinAt ℝ U q) (hr : 0 < q.2) :
    partialU U (fun p => Real.sqrt p.2) q = 0 := by
  rw [partialU_comp_real hu (Real.hasDerivAt_sqrt hr.ne') differentiableWithinAt_snd,
    radial_partialU hu, mul_zero]

/-- Graph node MG-PSI-REG#stepCD (MASS-GAP L609): the explicit weighted
jet agrees with the classical radial derivative of Ψ. -/
lemma psi_partialV_sqrt {U : Set (ℝ × ℝ)} {w : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hu : UniqueDiffWithinAt ℝ U q) (hr : 0 < q.2)
    (hw : DifferentiableWithinAt ℝ (partialV U w) U q) :
    partialV U (psi U w) q = 3 / 2 * (Real.sqrt q.2 * partialV U w q) +
      q.2 * Real.sqrt q.2 * partialV U (partialV U w) q := by
  rw [psi_partialV hu hw, ← Real.sqrt_eq_rpow, power_threeHalves hr]
  ring

end CriticalCollapse.Mgp282

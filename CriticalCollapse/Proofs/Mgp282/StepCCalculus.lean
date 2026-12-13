module

public import CriticalCollapse.Proofs.Mgp282.DistributionCalculus

@[expose] public section
namespace CriticalCollapse.Mgp282
open Set MeasureTheory

/-- Graph node MG-PSI-REG#stepCD, Step C (MASS-GAP L601–607):
differentiate the classical E identity in distributions. The mixed
derivatives commute there, and the factor r obeys Leibniz. This calculus
intermediate is instantiated with the actual two source fluxes. -/
lemma wave_derivative_distribution {U : Set (ℝ × ℝ)} {w F K : ℝ × ℝ → ℝ}
    (hw : DifferentiableOn ℝ w U) (hwu : ContinuousOn (partialU U w) U)
    (hwr : DifferentiableOn ℝ (partialV U w) U)
    (hwru : ContinuousOn (partialU U (partialV U w)) U)
    (hwrr : ContinuousOn (partialV U (partialV U w)) U)
    (hF : DifferentiableOn ℝ F U) (hFr : ContinuousOn (partialV U F) U)
    (hK : DifferentiableOn ℝ K U) (hKr : DifferentiableOn ℝ (partialV U K) U)
    (hKrr : ContinuousOn (partialV U (partialV U K)) U)
    (hE : ∀ q ∈ U, 2 * q.2 * partialU U (partialV U w) q + partialU U w q -
      partialV U F q - partialV U K q = 0) :
    3 • regularDist U (partialU U (partialV U w)) +
      2 • distMulRadius (Distribution.lineDerivCLM (n := ⊤) (k := ⊤) (1, 0)
        (regularDist U (partialV U (partialV U w)))) -
      Distribution.lineDerivCLM (n := ⊤) (k := ⊤) (0, 1)
        (Distribution.lineDerivCLM (n := ⊤) (k := ⊤) (0, 1) (regularDist U F)) =
      regularDist U (partialV U (partialV U K)) := by
  let V : TopologicalSpace.Opens (ℝ × ℝ) := ⟨interior U, isOpen_interior⟩
  let Du : Distribution V ℝ ⊤ →L[ℝ] Distribution V ℝ ⊤ := Distribution.lineDerivCLM (1, 0)
  let Dr : Distribution V ℝ ⊤ →L[ℝ] Distribution V ℝ ⊤ := Distribution.lineDerivCLM (0, 1)
  have hrad : ContinuousOn (fun q => q.2 * partialU U (partialV U w) q) U :=
    continuous_snd.continuousOn.mul hwru
  have hzero : regularDist U (fun q =>
      2 * (q.2 * partialU U (partialV U w) q) + partialU U w q -
        partialV U F q - partialV U K q) = 0 := by
    rw [regularDist_congr (g := fun _ => 0) (fun q hq => by
      have he := hE q hq
      nlinarith only [he])]
    exact Distribution.ofFun_zero
  rw [regularDist_sub (f := fun q => 2 * (q.2 * partialU U (partialV U w) q) + partialU U w q - partialV U F q)
      (((continuousOn_const.mul hrad).add hwu).sub hFr) hKr.continuousOn,
    regularDist_sub (f := fun q => 2 * (q.2 * partialU U (partialV U w) q) + partialU U w q)
      ((continuousOn_const.mul hrad).add hwu) hFr,
    regularDist_add (f := fun q => 2 * (q.2 * partialU U (partialV U w) q))
      (continuousOn_const.mul hrad) hwu,
    regularDist_const_mul, regularDist_radius_mul hwru,
    ← regularDist_partialU hw hwu, ← regularDist_partialU hwr hwru,
    ← regularDist_partialV hF hFr, ← regularDist_partialV hK hKr.continuousOn] at hzero
  have hz := congrArg Dr hzero
  change Dr (2 • distMulRadius (Du (regularDist U (partialV U w))) +
    Du (regularDist U w) - Dr (regularDist U F) - Dr (regularDist U K)) = Dr 0 at hz
  simp only [map_sub, map_add, map_smul, map_zero] at hz
  have hR := distribution_radius_derivative (Du (regularDist U (partialV U w))) (0, 1)
  change Dr (distMulRadius (Du (regularDist U (partialV U w)))) =
    1 • Du (regularDist U (partialV U w)) +
      distMulRadius (Dr (Du (regularDist U (partialV U w)))) at hR
  rw [hR, one_smul,
    distribution_partials_commute (regularDist U (partialV U w)),
    distribution_partials_commute (regularDist U w),
    regularDist_partialV hwr hwrr, regularDist_partialV hw hwr.continuousOn,
    regularDist_partialV hK hKr.continuousOn, regularDist_partialV hKr hKrr,
    regularDist_partialU hwr hwru] at hz
  change 2 • (regularDist U (partialU U (partialV U w)) +
      distMulRadius (Du (regularDist U (partialV U (partialV U w))))) +
    regularDist U (partialU U (partialV U w)) - Dr (Dr (regularDist U F)) -
      regularDist U (partialV U (partialV U K)) = 0 at hz
  change 3 • regularDist U (partialU U (partialV U w)) +
    2 • distMulRadius (Du (regularDist U (partialV U (partialV U w)))) -
    Dr (Dr (regularDist U F)) = regularDist U (partialV U (partialV U K))
  apply sub_eq_zero.mp
  calc
    _ = 2 • (regularDist U (partialU U (partialV U w)) +
        distMulRadius (Du (regularDist U (partialV U (partialV U w))))) +
      regularDist U (partialU U (partialV U w)) - Dr (Dr (regularDist U F)) -
        regularDist U (partialV U (partialV U K)) := by module
    _ = 0 := hz

end CriticalCollapse.Mgp282

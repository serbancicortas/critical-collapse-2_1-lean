module

public import CriticalCollapse.Proofs.B0x287.GlueComposition
public import CriticalCollapse.Proofs.B0x287.S1Identities

@[expose] public section

namespace CriticalCollapse.B0x287

open Set B0

/-- Graph node B0-SOL#glue-across-C: equality
of jets through m+1 implies equality through m of the within-domain derivatives.
The identity is purely the right-currying identity for iterated Frechet derivatives. -/
theorem glue_fderivJets {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D1 D2 : Set E} {x : E} {f1 f2 : E → F} {m : ℕ}
    (hD1 : UniqueDiffOn ℝ D1) (hD2 : UniqueDiffOn ℝ D2)
    (hx1 : x ∈ D1) (hx2 : x ∈ D2)
    (hjets : ∀ j ≤ m+1, iteratedFDerivWithin ℝ j f1 D1 x =
      iteratedFDerivWithin ℝ j f2 D2 x) :
    ∀ j ≤ m, iteratedFDerivWithin ℝ j (fderivWithin ℝ f1 D1) D1 x =
      iteratedFDerivWithin ℝ j (fderivWithin ℝ f2 D2) D2 x := by
  intro j hj
  have he := hjets (j+1) (by omega)
  rw [iteratedFDerivWithin_succ_eq_comp_right hD1 hx1,
    iteratedFDerivWithin_succ_eq_comp_right hD2 hx2] at he
  exact (continuousMultilinearCurryRightEquiv' ℝ j E F).symm.injective he

/-- Graph node B0-SOL#glue-across-C: the jet
of a pair is determined by the two component jets, on each closed source side. -/
theorem glue_prodJets {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {D1 D2 : Set E} {x : E} {f1 f2 : E → F} {g1 g2 : E → G} {m : ℕ}
    (hD1 : UniqueDiffOn ℝ D1) (hD2 : UniqueDiffOn ℝ D2)
    (hx1 : x ∈ D1) (hx2 : x ∈ D2)
    (hf1 : ContDiffWithinAt ℝ m f1 D1 x) (hf2 : ContDiffWithinAt ℝ m f2 D2 x)
    (hg1 : ContDiffWithinAt ℝ m g1 D1 x) (hg2 : ContDiffWithinAt ℝ m g2 D2 x)
    (hf : ∀ j ≤ m, iteratedFDerivWithin ℝ j f1 D1 x = iteratedFDerivWithin ℝ j f2 D2 x)
    (hg : ∀ j ≤ m, iteratedFDerivWithin ℝ j g1 D1 x = iteratedFDerivWithin ℝ j g2 D2 x) :
    ∀ j ≤ m, iteratedFDerivWithin ℝ j (fun p => (f1 p,g1 p)) D1 x =
      iteratedFDerivWithin ℝ j (fun p => (f2 p,g2 p)) D2 x := by
  intro j hj
  rw [iteratedFDerivWithin_prodMk hf1 hg1 hD1 hx1 (by exact_mod_cast hj),
    iteratedFDerivWithin_prodMk hf2 hg2 hD2 hx2 (by exact_mod_cast hj),hf j hj,hg j hj]

end CriticalCollapse.B0x287
